#!/usr/bin/env python3
"""Build generated shared Hurwitz certificate modules with bounded concurrency."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import time

from certificate import CASE_INPUTS, HERE

FORMAL = HERE.parent / "formal"
SOURCE = FORMAL / "Hurwitz" / "FullTable"
LEAN_BUILD = FORMAL / ".lake" / "build" / "lib" / "lean"


def build(module, force=False):
    relative = Path(*module.split("."))
    source = FORMAL / relative.with_suffix(".lean")
    target = LEAN_BUILD / relative.with_suffix(".olean")
    pending = target.with_suffix(".tmp.olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    # Check both the source and directly imported modules, including the
    # hand-written verified checker. The generated dependency phases are ordered.
    imports = next_imports(source)
    inputs = [source, *(LEAN_BUILD / Path(*name.split(".")).with_suffix(".olean") for name in imports)]
    if not force and target.exists() and all(p.stat().st_mtime_ns < target.stat().st_mtime_ns for p in inputs):
        return module, 0.0, 0, "cached"
    started = time.monotonic()
    result = subprocess.run(
        ["lake", "env", "lean", "--threads=1", "-DwarningAsError=true",
         "--root=.", "-o", str(pending), str(source)],
        cwd=FORMAL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    elapsed = time.monotonic() - started
    if result.returncode == 0:
        pending.replace(target)
        # Lean's .olean format can use split artifacts. Move all of them.
        for extension in (".private", ".server"):
            extra = pending.with_name(pending.name + extension)
            if extra.exists():
                extra.replace(target.with_name(target.name + extension))
    else:
        pending.unlink(missing_ok=True)
    return module, elapsed, result.returncode, result.stdout


def next_imports(source):
    with source.open(encoding="utf-8") as stream:
        for line in stream:
            if not line.startswith("import "):
                break
            yield line.removeprefix("import ").strip()


def run_group(modules, jobs, force=False):
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        failures = 0
        for module, elapsed, status, output in pool.map(lambda module: build(module, force), modules):
            print(f"{module}: {elapsed:.2f}s, exit {status}", flush=True)
            if output:
                print(output.rstrip(), flush=True)
            failures += status != 0
        if failures:
            raise SystemExit(f"{failures} modules failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=CASE_INPUTS, action="append")
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1,
                        help="concurrent lightweight checks; semantic assembly stays serial")
    parser.add_argument("--force", action="store_true", help="rebuild every generated module")
    parser.add_argument("--replay", action="store_true", help="replay each generated module serially")
    args = parser.parse_args()
    started = time.monotonic()
    subprocess.run(["lake", "--no-ansi", "--wfail", "build", "+Hurwitz.DagCoreSound", "+Hurwitz.DagArithmeticCore", "+Hurwitz.DagCoefficientBridge"],
                   cwd=FORMAL, check=True)
    cases = args.case or CASE_INPUTS
    plans = [json.loads((SOURCE / f"Kernel{key}" / "build.json").read_text()) for key in cases]
    for phase in ("phase1", "phase2", "phase3"):
        modules = [module for plan in plans for module in plan[phase]]
        print(f"{phase}: {len(modules)} modules, at most {args.jobs} jobs", flush=True)
        run_group(modules, args.jobs, args.force)
    for plan in plans:
        print(f"phase4: {len(plan['phase4'])} modules in topological order", flush=True)
        run_group(plan["phase4"], 1, args.force)
    if args.replay:
        for plan in plans:
            for phase in ("phase1", "phase2", "phase3", "phase4"):
                for module in plan[phase]:
                    replay_started = time.monotonic()
                    subprocess.run(["lake", "env", "leanchecker", "--verbose", module],
                                   cwd=FORMAL, check=True)
                    print(f"{module}: replay {time.monotonic()-replay_started:.2f}s, exit 0", flush=True)
    print(f"Finished in {time.monotonic() - started:.2f}s", flush=True)


if __name__ == "__main__":
    main()
