#!/usr/bin/env python3
"""Compile a LaTeX entry point; repair only missing local TeX cache files.

Normal TeX Live installations are used unchanged. A minimal installation
may have the distribution files but lack its format and font-map databases;
in that case these are generated inside this instance's ignored cache.
"""
from __future__ import annotations
import argparse
import os
import shutil
import subprocess
from pathlib import Path

def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--name")
    args = parser.parse_args()
    source = args.source.resolve()
    out = args.out_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)
    root = Path(__file__).resolve().parents[1]
    cache = root / ".cache/tex"
    cache.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    def kpse(name: str) -> str:
        r = subprocess.run(["kpsewhich", name], env=env, text=True,
                           capture_output=True, check=False)
        return r.stdout.strip() if r.returncode == 0 else ""
    if not kpse("latex.ltx"):
        distribution = Path("/usr/share/texlive/texmf-dist")
        if not distribution.is_dir():
            raise SystemExit("TeX Live cannot locate latex.ltx; install a complete TeX distribution.")
        extra = Path("/usr/share/texmf")
        env["TEXMF"] = ("{" + str(distribution) + "," + str(extra) + "}"
                        if extra.is_dir() else str(distribution))
    pdflatex = ["pdflatex"]
    if not kpse("pdflatex.fmt"):
        fmt = cache / "pdflatex.fmt"
        if not fmt.exists():
            subprocess.run(["pdftex", "-ini", "-etex", "-jobname=pdflatex",
                            "-progname=pdflatex", "\\input latex.ltx"],
                           cwd=cache, env=env, stdout=subprocess.DEVNULL, check=True)
        pdflatex += [f"-fmt={fmt}", "-output-format=pdf"]
    if not kpse("pdftex.map"):
        maps = Path(kpse("cm.map")).parent
        distribution_maps = maps.parent
        chosen = [maps / f for f in ("cm.map", "cmextra.map", "symbols.map", "latxfont.map")]
        chosen.append(distribution_maps / "rsfs/rsfs.map")
        for package_map in ("lm.map", "zi4.map", "inconsolata.map"):
            located = kpse(package_map)
            if located:
                chosen.append(Path(located))
        mapping = cache / "pdftex.map"
        mapping.write_text("\n".join(f.read_text() for f in chosen if f.is_file()))
        env["TEXFONTMAPS"] = str(cache) + os.pathsep + env.get("TEXFONTMAPS", "")
    command = pdflatex + ["-interaction=nonstopmode", "-halt-on-error",
                          f"-output-directory={out}", source.name]
    for pass_number in range(1, 6):
        result = subprocess.run(command, cwd=source.parent, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out / f"compile-pass-{pass_number}.txt").write_text(result.stdout)
        if result.returncode:
            print(result.stdout[-9000:])
            raise SystemExit(result.returncode)
        if pass_number >= 2 and not any(message in result.stdout for message in (
            "Label(s) may have changed", "Rerun to get cross-references right",
            "Rerun to get /PageLabels entry", "rerunfilecheck Warning",
        )):
            break
    else:
        raise SystemExit("LaTeX cross-references did not stabilize after five passes.")
    pdf = out / (source.stem + ".pdf")
    if args.name:
        target = out / args.name
        if target != pdf:
            shutil.copy2(pdf, target)
        pdf = target
    print(f"PDF: {pdf}")

if __name__ == "__main__":
    main()
