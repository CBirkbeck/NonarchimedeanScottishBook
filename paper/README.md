# Research paper: a Paper Forge instance

**Uniformity, perfectoidness, and questions from the Nonarchimedean Scottish Book**

The editable mathematical source is [`inputs/draft/main.tex`](inputs/draft/main.tex).
It introduces shared methods, then gives separate sections for Questions 1, 2,
5, 7, 9, 11, 22, 23, 26, 28, 32, 34, 35, 36, 37 and 40. Each section states
its scope, recalls relevant earlier work and gives a concise proof or an
explicitly labelled proof sketch. Longer arguments are cited at a fixed revision
of the companion notes. Question 7 is credited to the earlier joint paper of
Christopher Birkbeck and Alex Torzewski. Authorship of this combined research
draft has been left unset.

## Toolchain

This [Paper Forge](https://github.com/roed-math/paperforge) project uses the same
upstream revision and compatibility patch as the
[Question 7 paper](https://github.com/CBirkbeck/uniform-sheafy-tate-domains/tree/052607b2a781bfd005427fc8f7e9c38202090af9):

- Paper Forge: `e6affebffbcc5eb05f17cc3ba57cdf3ff5c618ad`.
- Question 7 compatibility patch: [`patches/paperforge-compatibility.patch`](patches/paperforge-compatibility.patch).
- PreTeXt: `2.45.0`.
- Exact web dependency versions: [`scripts/web-vendor/package-lock.json`](scripts/web-vendor/package-lock.json).

[`toolchain-lock.json`](toolchain-lock.json) records the pins and the patch hash.
`paper.toml` is the Paper Forge configuration; `project.ptx` defines its PreTeXt
targets. The `source/` files are generated from the canonical LaTeX source.
The declaration map and bibliography/notation sidecars are reviewed inputs.

## Build

Requirements: Python 3.11 or later, Git, Node.js/npm, and a TeX Live installation
with standard AMS, Latin Modern, geometry, microtype, hyperref, bookmark, xcolor,
mathrsfs, booktabs and xurl packages. Initial setup requires network access.

From this directory:

```sh
./scripts/setup-paperforge.sh
./build.sh
```

Setup checks out the pinned upstream revision, applies the Question 7 patch,
installs Paper Forge and its validators in `.paperforge-venv`, and installs the
locked web assets. The build extracts pinned Lean statements, compiles the
canonical PDF, runs Paper Forge's normal conversion, web build and validators,
and builds the PreTeXt-generated AMS LaTeX/PDF. The generated output directory
is ignored by Git.

| Output | Path |
| --- | --- |
| Canonical manuscript PDF | `output/pdf/nonarchimedean_scottish_book.pdf` |
| Paper Forge / PreTeXt AMS PDF | `output/arxiv/main.pdf` |
| Generated AMS LaTeX | `output/arxiv/main.tex` |
| Web edition | `output/web/paper.html` |
| Portable web archive | `output/nonarchimedean_scottish_book_web.zip` |
| Build provenance and input/output hashes | `output/build-provenance.json`, `output/reproducibility.json` |

The canonical PDF can also be compiled without installing Paper Forge:

```sh
python3 scripts/build-pdf.py inputs/draft/main.tex --out-dir output/pdf \
  --name nonarchimedean_scottish_book.pdf
```

The PDF helper repeats LaTeX until cross-references stabilize. On a minimal
TeX installation with missing format/font-map caches, it creates those caches
locally; a normal TeX installation is used unchanged.

## Read the web edition

The online edition is served at
<https://cbirkbeck.github.io/NonarchimedeanScottishBook/> by the
`Publish Paper Forge edition` workflow. Its deployment archive and checksum
are documented in [`deploy/README.md`](deploy/README.md).

The web build includes its JavaScript, mathematical fonts and search assets.
Serve it locally, because browser restrictions on `file:` URLs can block
JavaScript modules:

```sh
cd output/web
python3 -m http.server 8000
```

Then visit <http://localhost:8000/paper.html>. The portable archive includes the
same files and instructions. It does not require a public web deployment.
Links to bibliography sources and GitHub naturally require internet access.

## Lean source links and scope

The web edition has 18 associated Lean declaration links for the 15 new
question sections; Question 7 is attributed to its earlier paper. Clicking a
badge opens an excerpt of the theorem statement, a scope note where needed,
and the pinned source link. These are **source correspondences**, not a claim
that every prose formulation or proof sketch was newly checked by Lean.

- Formal theorem excerpts are extracted from Git objects at
  `a2363fa4ef848f9783896321d1ec950e2fd9a00f`.
- Challenge and solution navigation points to the reorganized layout at
  `397acc017e55134df088f780b0c4aa0ce9730026`.
- [`crosswalk/lean-decl-map.json`](crosswalk/lean-decl-map.json) records exact
  declaration names, source files, source commits and relevant scope notes.

In particular, Question 2's sheafification discussion and Question 11's
classical rigid interpretation are prose comparisons; the short model in
Question 28 is distinguished from the larger formal existence proof; and the
formal endpoint for Question 34 is existential. The manuscript's introduction
also records these distinctions. The web build does not run `lake build`.

## Build checks and limitations

See [`PAPERFORGE_CHECK.md`](PAPERFORGE_CHECK.md) for the check results and the
remaining reference-validation limitations. No reference PDF or plagiarism
check is reported as successful when its source corpus is absent. The small
instance adjustments to the Question 7 setup are recorded in
`toolchain-lock.json`: question-environment rewrites, portable fonts/assets,
AMS title/abstract formatting, and omission of unused Runestone classroom
services. The Paper Forge validators remain enabled.
