#!/usr/bin/env bash
# On `main`: the library, the statements, the accepted proofs and the judge itself.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
for f in problems/*/Challenge.lean; do m=${f%.lean}; echo "${m//\//.}"; done | xargs lake build
(cd tools && python3 compare_lean.py < <(cd .. && lake env lean tools/Dump.lean))
(cd tools && python3 compare_polylayers.py < <(cd .. && lake env lean --run tools/DumpPolyLayers.lean))
for f in problems/*/problem.json; do
  if grep -q '"status": "\(proof-accepted\|settled\)"' "$f"; then
    slug=$(basename "$(dirname "$f")"); echo "== $slug"
    python3 tools/judge.py check "$slug"
  fi
done
python3 tools/test_judge.py
