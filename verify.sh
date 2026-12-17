#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/check_layout.py
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build LocalPerfectoid
lake env lean Audit.lean
lake lean NonVacuity.lean -- -DwarningAsError=true
