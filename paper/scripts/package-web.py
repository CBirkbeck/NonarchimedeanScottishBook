#!/usr/bin/env python3
"""Bundle the built edition, including local runtime assets and provenance."""
from pathlib import Path
import re
from zipfile import ZipFile, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
web = root / "output/web"
archive = root / "output/nonarchimedean_scottish_book_web.zip"
readme = """# Nonarchimedean Scottish Book: web edition

Unzip this archive into a directory, open a terminal there, and run:

    python3 -m http.server 8000

Visit http://localhost:8000/paper.html in your browser.

All required mathematical fonts, JavaScript and search assets are included.
The PDF is paper.pdf. External bibliography and GitHub links require internet.
A local HTTP server avoids browser restrictions on JavaScript file: URLs.

The Lean labels link theorems of the paper to formal statements. Notes record
differences between the two. Each formal statement is copied from a fixed commit,
which is shown with it.

The included reproducibility.json records the toolchain pins and build hashes.
This is an unpublished research draft; its author field is intentionally unset.
"""
with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as z:
    for path in sorted(web.rglob("*")):
        if path.is_file():
            name = path.relative_to(web).as_posix()
            if path.suffix == ".map":
                # Source maps record absolute build paths; keep only the part inside the package.
                z.writestr(name, re.sub(r'(?:file://)?(?:\.\./)*/?home/[^"]*?/(?=core/|css/|node_modules/|\.ptx/)',
                                        "", path.read_text()))
            else:
                z.write(path, name)
    z.writestr("README.md", readme)
    z.write(root / "output/reproducibility.json", "reproducibility.json")
print(f"Portable web edition: {archive}")
