#!/usr/bin/env bash
set -euo pipefail
jobs="${1:-1}"
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
if [[ "$jobs" != [1-4] || $# -gt 1 ]]; then
  printf 'Usage: bash verify.sh [1-4]\n' >&2
  exit 2
fi

check_sources() {
  sha256sum -c dag/full-table-source.sha256 >/dev/null
}
check_sources
python3 - <<'PY'
import json
import subprocess
from pathlib import Path

for package in json.loads(Path("formal/lake-manifest.json").read_text())["packages"]:
    name, revision = package["name"], package["rev"]
    directory = Path("formal", ".lake", "packages", name)
    head = subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(
        ["git", "-C", str(directory), "status", "--porcelain", "--untracked-files=no"], text=True)
    if head != revision or dirty:
        raise SystemExit(f"{name}: expected clean checkout at {revision}, got {head}")
    print(name, head, "tracked tree clean")
PY
python3 -B dag/lean_table.py
check_sources
python3 -B dag/certificate.py

handwritten=(Connectivity Charge MatchingWords WordWeights Paths Reduction ReductionPrefix
  Dag DagCharge DagEval ReductionDag DagRowProof DagTemplates DagCore DagArithmeticCore DagCoreSound
  Signs Quadratics Roots Rows Recurrence Bridge DagDigits DagCoefficientBridge DagPilot DagPilotWide)
results=(FullTableResult32 FullTableResult42 FullTableResult)
(
  cd formal
  lean --version
  lake --version
  for module in "${handwritten[@]}"; do
    lake --no-ansi --wfail build "+Hurwitz.$module"
  done
  lake --no-ansi --wfail build +Hurwitz
)
python3 -B dag/build_lean_table.py --jobs "$jobs" --force --replay
(
  cd formal
  for module in "${handwritten[@]}"; do
    lake env leanchecker --verbose "Hurwitz.$module"
  done
  for module in "${results[@]}"; do
    lake env lean --threads=1 -DwarningAsError=true \
      -o ".lake/build/lib/lean/Hurwitz/$module.olean" "Hurwitz/$module.lean"
    lake env leanchecker --verbose "Hurwitz.$module"
  done
  audit="$(mktemp)"
  trap 'rm -f -- "$audit"' EXIT
  lake env lean --threads=1 -DwarningAsError=true FinalAudit.lean | tee "$audit"
  python3 - "$audit" <<'PY'
import re
import sys
from pathlib import Path

statements = Path("FinalAudit.lean").read_text()
log = Path(sys.argv[1]).read_text()
expected = set(re.findall(r"^#print axioms (\S+)$", statements, re.M))
found = dict(re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", log))
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert expected == found.keys(), (expected - found.keys(), found.keys() - expected)
for name, axioms in found.items():
    assert set(filter(None, axioms.split(", "))) <= allowed, (name, axioms)
print(f"{len(found)} audit declarations use only the standard Lean axioms.")
PY
)
check_sources
printf 'Both original results verified.\n'
