#!/usr/bin/env python3
"""Build and independently replay closed DAGs for the two Prop. 4.18 inputs."""

import argparse
from collections import Counter
from functools import cache
import gzip
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
FORMAT = "hurwitz-path-dag-v1"
BITS = 64
CASE_INPUTS = {
    "32": ((5, 2, 1, 4, 3, 0, 9, 8, 7, 6), 9, 6, "(3, 2)"),
    "42": ((7, 2, 1, 4, 3, 6, 5, 0, 11, 10, 9, 8), 10, 8, "(4, 2)"),
}


def encode_matching(matching):
    return sum(x << (4 * i) for i, x in enumerate(matching))


def decode_matching(size, code):
    return tuple((code >> (4 * i)) & 15 for i in range(size))


def generator_edges(state, cutoff):
    matching, remaining, used, crossed = state
    if remaining == 0 or len(matching) <= 2:
        return
    top = len(matching) - 2
    if matching[top] == top + 1:
        yield -1, (matching[:-2], remaining, False, crossed), 0, 0

    def peak(x):
        higher = x
        for _ in range(len(matching) - 1):
            x = matching[x ^ 1]
            higher = max(x, higher)
        return higher

    def charge(x):
        return peak(x) > peak(x ^ 1)

    top_charge = charge(top)
    for i in range(top):
        def swap(x):
            return top if x == i else i if x == top else x

        target = tuple(swap(matching[swap(x)]) for x in range(len(matching)))
        changed_side = i < cutoff <= top
        child = (target, remaining - 1, True, crossed or changed_side)
        yield i, child, int(charge(i) != top_charge), int(not used)


def build_case(start, length, cutoff):
    stride = length + 1
    rows = []

    @cache
    def visit(state):
        matching, remaining, used, crossed = state
        result = 0
        count = 0
        edges = []
        if remaining == 0:
            count = result = int(crossed and all(p == i ^ 1 for i, p in enumerate(matching)))
        else:
            for label, child, flip, hive in generator_edges(state, cutoff):
                cid = visit(child)
                count += rows[cid][5]
                result += rows[cid][6] << (BITS * (flip + stride * hive))
                edges.append([label, cid, flip, hive])
        index = len(rows)
        rows.append([len(matching), encode_matching(matching), remaining,
                     int(used), int(crossed), count, result, edges])
        return index

    root = visit((start, length, False, False))
    return {"cutoff": cutoff, "length": length, "root": root, "rows": rows}


def replay_successors(state, cutoff):
    """Recover the whole labelled edge set, using overlay coloring and local updates."""
    matching, remaining, used, crossed = state
    n = len(matching)
    if remaining == 0 or n <= 2:
        return []
    top = n - 2
    edges = []
    if matching[top] == top + 1:
        edges.append((-1, (matching[:top], remaining, 0, crossed), 0, 0))
    colors = [None] * n
    for high in range(n - 1, -1, -1):
        if colors[high] is not None:
            continue
        colors[high] = 1
        queue = [high]
        for x in queue:
            for y in (x ^ 1, matching[x]):
                if colors[y] is None:
                    colors[y] = 1 - colors[x]
                    queue.append(y)
                else:
                    assert colors[y] != colors[x], (matching, x, y)
    assert colors[top] == 0
    for label in range(top):
        a = matching[label]
        b = matching[top]
        changed = list(matching)
        if a != top:
            changed[label], changed[b] = b, label
            changed[top], changed[a] = a, top
        cross = int((label < cutoff) != (top < cutoff))
        nxt = (tuple(changed), remaining - 1, 1, int(crossed or cross))
        edges.append((label, nxt, colors[label], 1 - used))
    return edges


def dependencies(rows, root, limit=None):
    reachable = set()
    stack = [root]
    while stack:
        i = stack.pop()
        if i not in reachable:
            reachable.add(i)
            if limit is not None and len(reachable) > limit:
                break
            stack.extend(child for _, child, _, _ in rows[i][7])
    return reachable


def replay_case(case, standard, bits=BITS):
    expected_start, length, cutoff, _ = standard
    assert case["length"] == length and case["cutoff"] == cutoff
    assert bits == BITS
    base = 1 << bits
    stride = length + 1
    rows = case["rows"]
    assert case["root"] == len(rows) - 1
    states = []
    seen = set()
    stats = Counter()
    for index, row in enumerate(rows):
        size, code, remaining, used, crossed, count, packed, edges = row
        assert 2 <= size <= len(expected_start) and size % 2 == 0
        assert 0 <= code < 1 << (4 * size) and 0 <= remaining <= length
        assert used in (0, 1) and crossed in (0, 1) and 0 <= count < base and packed >= 0
        matching = decode_matching(size, code)
        assert all(p < size and p != i and matching[p] == i for i, p in enumerate(matching))
        state = (matching, remaining, used, crossed)
        assert state not in seen, (index, state)
        states.append(state)
        seen.add(state)
        expected = replay_successors(state, cutoff)
        assert len(expected) == len(edges), (index, "edge count")
        terminal = int(remaining == 0 and crossed and
                       all(p == (i ^ 1) for i, p in enumerate(matching)))
        rebuilt_count = terminal
        rebuilt_packed = terminal
        if terminal:
            stats["accepting_terminal"] += 1
        if remaining == 0 and not terminal:
            stats["rejecting_terminal"] += 1
        for edge, target in zip(edges, expected, strict=True):
            label, child, flip, hive = edge
            assert 0 <= child < index
            assert (label, states[child], flip, hive) == target, (index, edge, target)
            rebuilt_count += rows[child][5]
            rebuilt_packed += rows[child][6] << (bits * (flip + stride * hive))
            if label < 0:
                stats["delete"] += 1
                assert len(edges) == size - 1   # Deletion does not remove any A alternatives.
            else:
                stats["swap"] += 1
                stats["hive_first" if hive else "hive_repeat"] += 1
                stats["cross_set"] += int(not crossed and states[child][3])
                stats["self_loop_matching"] += int(states[child][0] == matching)
        assert (count, packed) == (rebuilt_count, rebuilt_packed), (index, "path sums")
    assert states[case["root"]] == (expected_start, length, 0, 0)
    assert len(dependencies(rows, case["root"])) == len(rows), "unreachable rows"
    packed = rows[case["root"]][6]
    output = []
    for _ in range(len(expected_start) // 2):
        row = []
        for _ in range(stride):
            packed, digit = divmod(packed, base)
            row.append(digit)
        output.append(row)
    assert packed == 0 and sum(map(sum, output)) == rows[case["root"]][5]
    stats["states"] = len(states)
    stats["packed_paths"] = rows[case["root"]][5]
    stats["max_path_count_bits"] = max(row[5].bit_length() for row in rows)
    return output, dict(sorted(stats.items()))


def write_package(path, data):
    with path.open("wb") as f, gzip.GzipFile(filename="", mode="wb", fileobj=f, mtime=0) as z:
        z.write(json.dumps(data, separators=(",", ":")).encode("ascii"))


def read_package(path):
    with gzip.open(path, "rt", encoding="ascii") as z:
        return json.load(z)


def lean_array(items):
    return "#[" + ", ".join(map(str, items)) + "]"


def write_pilot(case_id, case, limit, min_active, max_active, path):
    rows = case["rows"]
    best = None
    for i, row in enumerate(rows):
        if not min_active <= row[0] <= max_active or not row[5]:
            continue
        closure = dependencies(rows, i, limit)
        if len(closure) <= limit and (best is None or len(closure) > len(best[1])):
            best = (i, closure)
    assert best is not None
    root, closure = best
    indices = sorted(closure)
    sub_ids = {old: new for new, old in enumerate(indices)}
    namespace = path.stem
    lines = ["import Hurwitz.Dag", "", "namespace Hurwitz.Dag", "", f"namespace {namespace}", "",
             f"-- Generated by dag/certificate.py from reachable input {case_id}, row {root}.",
             f"def cutoff : Nat := {case['cutoff']}", f"def stride : Nat := {case['length'] + 1}",
             "", "def table : Array Row := #["]
    for i in indices:
        n, code, remaining, used, crossed, count, packed, edges = rows[i]
        matching = lean_array(decode_matching(n, code))
        links = lean_array(f"⟨{label+1}, {sub_ids[child]}, {flip}, {hive}⟩"
                           for label, child, flip, hive in edges)
        lines.extend([f"  ⟨⟨{matching}, {remaining}, {str(bool(used)).lower()}, {str(bool(crossed)).lower()}⟩,",
                      f"    {count}, {packed}, {links}⟩" + ("," if i != indices[-1] else "")])
    lines.extend([
        "]", "", "set_option maxRecDepth 8192 in", "set_option maxHeartbeats 1500000 in",
        "theorem table_checked : tableOK cutoff stride table = true := by decide +kernel", "",
    ])
    n, code, remaining, used, crossed, count, _, _ = rows[root]
    lines.extend([
        f"def rootIndex : Nat := {sub_ids[root]}", "", "set_option maxRecDepth 8192 in",
        "theorem root_count (f g : State → Nat)",
        "    (hf : ∀ s, f s = countStep cutoff f s)",
        "    (hg : ∀ s, g s = packedStep cutoff stride g s) :",
        f"    f (getRow table rootIndex).state = {count} :=",
        "  (values_agree table_checked f g hf hg rootIndex (by decide +kernel)).1.symm", "",
        f"#print axioms {namespace}.table_checked", f"#print axioms {namespace}.root_count", "",
        f"end {namespace}", "end Hurwitz.Dag", "",
    ])
    path.write_text("\n".join(lines), encoding="utf-8")
    print(f"{namespace}: case {case_id}, root row {root}, {len(indices)} rows, "
          f"{path.stat().st_size} source bytes; root state "
          f"{(decode_matching(n, code), remaining, used, crossed)}, {count} accepted paths")


def write_shards(data, size, path):
    assert size > 0
    plan = {"format": "hurwitz-path-shard-plan-v1", "source_format": FORMAT,
            "max_rows": size, "inputs": {}}
    for key, case in data["inputs"].items():
        rows = case["rows"]
        blocks = []
        for start in range(0, len(rows), size):
            stop = min(start + size, len(rows))
            boundary = sorted({child for row in rows[start:stop] for _, child, _, _ in row[7]
                               if child < start})
            blocks.append([start, stop, boundary])
        plan["inputs"][key] = blocks
        print(f"{key}: {len(blocks)} shards, most external predecessors in one shard "
              f"{max(len(block[2]) for block in blocks)}")
    write_package(path, plan)


def main():
    if not __debug__:
        raise RuntimeError("The certificate checker requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--file", type=Path, default=HERE / "certificates.json.gz")
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--pilot", nargs=2, action="append", metavar=("MAX_ROWS", "LEAN_FILE"), default=[])
    parser.add_argument("--pilot-min-active", type=int, default=2)
    parser.add_argument("--pilot-max-active", type=int, default=8)
    parser.add_argument("--shards", nargs=2, metavar=("MAX_ROWS", "PLAN_FILE"))
    args = parser.parse_args()
    if args.build:
        data = {"format": FORMAT, "bits": BITS,
                "inputs": {key: build_case(*params[:3]) for key, params in CASE_INPUTS.items()}}
        write_package(args.file, data)
    data = read_package(args.file)
    assert data["format"] == FORMAT and set(data["inputs"]) == set(CASE_INPUTS)
    frozen = json.loads((HERE.parent / "pair-counts.json").read_text())
    for key, standard in CASE_INPUTS.items():
        result, summary = replay_case(data["inputs"][key], standard, data["bits"])
        assert result == frozen[standard[-1]], (key, "coefficient mismatch")
        print(key, json.dumps(summary, sort_keys=True))
    print(f"{args.file.name}: {args.file.stat().st_size} bytes, all 116 coefficients agree")
    for limit, path in args.pilot:
        write_pilot("42", data["inputs"]["42"], int(limit), args.pilot_min_active,
                    args.pilot_max_active, Path(path))
    if args.shards:
        size, path = args.shards
        write_shards(data, int(size), Path(path))


if __name__ == "__main__":
    main()
