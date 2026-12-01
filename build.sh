#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
case "${1:-}" in
  --setup)
    if ! command -v elan >/dev/null 2>&1; then
      curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
    fi
    elan toolchain install "$(cat lean-toolchain)"
    if [[ ! -f lake-manifest.json ]]; then lake update; fi
    lake exe cache get
    ;;
  "") ;;
  *) echo 'Usage: bash build.sh [--setup]' >&2; exit 2 ;;
esac
if ! command -v lake >/dev/null 2>&1; then
  echo 'Lean/Lake unavailable. Run bash build.sh --setup.' >&2
  exit 2
fi
# Reject explicit proof bypasses in project Lean sources.
if grep -REn '\b(sorry|admit|sorryAx|axiom|unsafe)\b' ReverseYoung.lean ReverseYoung --include='*.lean'; then
  echo 'Forbidden source token detected.' >&2; exit 1
fi
lake build
# Audit transitive axiom dependencies, not merely successful elaboration.
audit_log=$(mktemp)
trap 'rm -f "$audit_log"' EXIT
lake env lean Tests/AxiomAudit.lean | tee "$audit_log"
python3 - "$audit_log" <<'PY_AUDIT'
import re, sys
from pathlib import Path
output = Path(sys.argv[1]).read_text()
source = Path('Tests/AxiomAudit.lean').read_text()
expected = set(re.findall(r'^#print axioms (\S+)', source, re.M))
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", output)
none = re.findall(r"'([^']+)' does not depend on any axioms", output)
seen = {n for n, _ in reports} | set(none)
if seen != expected or len(expected) != 215:
    raise SystemExit(f'Audit incomplete: missing={expected-seen}, unexpected={seen-expected}')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for n, deps in reports:
    bad = {d.strip() for d in deps.split(',') if d.strip()} - allowed
    if bad:
        raise SystemExit(f'{n}: unexpected axiom dependencies: {bad}')
print(f'Build and dependency audit passed for {len(expected)} named declarations.')
print('The 36 tracked statement checks are included in the root build.')
PY_AUDIT
