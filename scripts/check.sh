#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/ComplexSpectrumTest.lean
python3 scripts/coverage.py --check
lake exe delsarte-book
python3 scripts/check_html.py
