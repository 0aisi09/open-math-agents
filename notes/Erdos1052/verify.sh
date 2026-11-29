#!/usr/bin/env bash
# Replay the two standalone Lean files and audit the public theorems.
# Usage: ./verify.sh /path/to/formal-conjectures
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
fc="$(cd "${1:?pass the formal-conjectures checkout}" && pwd)"
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
[ "$(git -C "$fc" rev-parse HEAD)" = "$pin" ] || { echo 'Unexpected formal-conjectures commit.' >&2; exit 2; }
cd "$fc"
lake env lean --version
python3 -I - <<'PY'
import json, subprocess
from pathlib import Path
m=next(p for p in json.loads(Path('lake-manifest.json').read_text())['packages'] if p['name']=='mathlib')
expected='0df444a360eaa60ab8c11dca51a86af692955474'
assert m['rev']==expected
actual=subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip()
assert actual==expected, 'Unexpected mathlib commit'
print('Mathlib',actual)
PY
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
check() {
  local file=$1; shift
  local copy="$scratch/${file%.lean}Audit.lean" output="$scratch/report.txt"
  cp "$here/$file" "$copy"
  printf '\n' >> "$copy"
  local thm; for thm in "$@"; do printf '#print axioms %s\n' "$thm" >> "$copy"; done
  if ! lake env lean "$copy" > "$output" 2>&1; then cat "$output"; return 1; fi
  cat "$output"
  python3 -I - "$output" "$@" <<'PY'
import re,sys
from pathlib import Path
text=Path(sys.argv[1]).read_text(); allowed={'propext','Classical.choice','Quot.sound'}
for thm in sys.argv[2:]:
    if f"'{thm}' does not depend on any axioms" in text: continue
    m=re.search(r"'"+re.escape(thm)+r"' depends on axioms: \[([^\]]*)\]",text)
    if not m: raise SystemExit('Missing audit for '+thm)
    axioms={x.strip() for x in m.group(1).split(',') if x.strip()}
    if axioms-allowed: raise SystemExit('Unexpected axioms: '+repr(axioms-allowed))
PY
}
check SeedValuation.lean Seed1052.seed_val Seed1052.square_dvd_seed_iff Seed1052.powerful_part_sandwich
check PairedRootBounds.lean Paired1052.root_has_order_prime Paired1052.prime_index_root Paired1052.prime_square_index_root Paired1052.minFac_index_root Paired1052.prime_power_index_root
printf '%s\n' 'PASS: 8 public lemmas. These are partial results, not completed desk targets.'
