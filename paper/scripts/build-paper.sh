#!/usr/bin/env bash
set -euo pipefail
paper_root="$(cd "$(dirname "$0")/.." && pwd)"
export PATH="$paper_root/.paperforge-venv/bin:$PATH"
if [[ ! -x "$paper_root/.paperforge-venv/bin/paperforge" ]]; then
  echo 'Run scripts/setup-paperforge.sh first.' >&2
  exit 1
fi
cd "$paper_root"
python3 scripts/build-lean-knowls.py .
python3 scripts/build-pdf.py inputs/draft/main.tex --out-dir output/pdf \
  --name nonarchimedean_scottish_book.pdf
paperforge doctor
python3 - <<'PY'
from pathlib import Path
for path in Path('source').glob('sec-*.ptx'):
    path.unlink()
for path in Path('output/web/knowl/xref').glob('*.html'):
    path.unlink()
PY
paperforge build web
python3 scripts/finish-web.py
paperforge check
paperforge build arxiv
python3 scripts/build-pdf.py output/arxiv/main.tex --out-dir output/arxiv
python3 scripts/verify-numbering.py
python3 scripts/record-build.py
python3 scripts/package-web.py
echo "Primary PDF: $paper_root/output/pdf/nonarchimedean_scottish_book.pdf"
echo "Paper Forge PDF: $paper_root/output/arxiv/main.pdf"
echo "Web edition: $paper_root/output/web/paper.html"
