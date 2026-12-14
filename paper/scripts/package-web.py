#!/usr/bin/env python3
"""Bundle the built edition, including local runtime assets and provenance."""
from pathlib import Path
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

Lean badges identify associated formal source declarations, with explicit
scope notes. They do not certify all prose formulations or prove that the
manuscript's arguments were newly run through Lean. Formal sources are pinned
to a2363fa4ef848f9783896321d1ec950e2fd9a00f; reorganized challenge/solution links
are pinned to 397acc017e55134df088f780b0c4aa0ce9730026.

The included reproducibility.json records the toolchain pins and build hashes.
This is an unpublished research draft; its author field is intentionally unset.
"""
with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as z:
    for path in sorted(web.rglob("*")):
        if path.is_file():
            z.write(path, path.relative_to(web).as_posix())
    z.writestr("README.md", readme)
    z.write(root / "output/reproducibility.json", "reproducibility.json")
print(f"Portable web edition: {archive}")
