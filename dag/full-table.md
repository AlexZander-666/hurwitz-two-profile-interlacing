# Hurwitz path table verification in Lean

The generated proof uses the two fixed compressed DAGs and the existing 128-row shard plan. The generator checks the SHA-256 of both inputs before emitting any Lean source.

`DagCore` performs the closed numerical checks with only Lean's core library loaded. `DagCoreSound` proves that these checks transfer to the weighted matching DAG. Geometry modules check the complete ordered list of transitions and flip charges once per active matching. Arithmetic modules check the child states, the total count, and the packed value for every row. Semantic modules use previously proved child declarations in topological order. The complete successor list retains separate transitions to the same state.

`DagDigits` proves recovery of each coefficient from the packed integer. The exact total path count bounds each coefficient below the base (2^{64}), and the word length bounds the flip exponent below the stride. `DagCoefficientBridge` transfers the decoded sums to the real polynomials and applies the published normalization factors (1/6) and (1/8).

## Build from the fixed inputs

Use the pinned Lean and Mathlib versions in `formal/`. From `research/hurwitz/`, run the generator with its default eight 128-row blocks per arithmetic module. Generated files belong under `formal/Hurwitz/FullTable/Kernel32/` and `Kernel42/`.

```bash
python3 -B dag/lean_table.py
python3 -B dag/build_lean_table.py --force
cd formal
lake env lean --threads=1 -DwarningAsError=true -o .lake/build/lib/lean/Hurwitz/FullTableResult32.olean Hurwitz/FullTableResult32.lean
lake env lean --threads=1 -DwarningAsError=true -o .lake/build/lib/lean/Hurwitz/FullTableResult42.olean Hurwitz/FullTableResult42.lean
lake env lean --threads=1 -DwarningAsError=true -o .lake/build/lib/lean/Hurwitz/FullTableResult.olean Hurwitz/FullTableResult.lean
lake env leanchecker --verbose Hurwitz.FullTableResult32
lake env leanchecker --verbose Hurwitz.FullTableResult42
lake env leanchecker --verbose Hurwitz.FullTableResult
```

The build driver uses one process by default. `--jobs 2`, `3` or `4` enables bounded parallelism for lightweight generated modules. Semantic assembly stays serial. Omit `--force` to resume from current compiled modules. Add `--replay` for a second, serial pass over every generated module with `leanchecker`. Use `--case 32` or `--case 42` to generate or compile one input. The numbered result source for a case imports only that case's root. The final source imports both results.

## Accepted results

Lean 4.33.1 on aarch64 checked every row and its semantic composition. The published-profile path counts are 1,200,336 for ((3,2)) and 15,826,400 for ((4,2)). The 116 supplied coefficient slots and all zero padding agree with the original weighted word sums. The named results `wordDigit32` and `wordDigit42` give individual coefficients. `coefficients32` and `coefficients42` give identities over any commutative ring. The final result `Hurwitz.Dag.FullTable.original_interlaces` covers every real (b\ne -1). At (b=-1), `original_at_neg_one` gives two zero rows.

The current reproduction script rebuilds both generated source trees, compiles the matching, geometry, arithmetic and semantic certificates, and replays every generated module and the hand-written result modules with independent LeanChecker processes. See [the current receipt](../verification/kernel-audit.txt) and [the source lock](full-table-source.sha256).
