# Research paper: a Paper Forge instance

**Uniformity, perfectoidness, and questions from the Nonarchimedean Scottish Book**

The source of the paper is [`inputs/draft/main.tex`](inputs/draft/main.tex).
Its main result is the answer to Question 2 of Kedlaya's list: for every prime
$p$ there is a stably uniform Tate domain over $\mathbf C_p$ which is not
perfectoid, although its adic spectrum is a perfectoid space. The sections are:

1. Introduction
2. Preliminaries
3. Question 2: is perfectoidness local?
4. Stable uniformity and sheafiness (Questions 7, 5, 9, 35, 32, 33)
5. Perfectoid rings (Questions 22, 20, 24, 28)
6. Morphisms with perfectoid fibres (Questions 34, 40)
7. Perfectoid limits of towers (Questions 21, 25, 18)
8. Affinoid spaces, rigid spaces and diamonds (Questions 26, 11, 16)
9. Torsion in integral cohomology (Questions 27, 39)
10. Fields (Questions 1, 23, 36)
11. Coherence, stalks and excellence (Questions 15, 30, 37)

Each question is followed by what was known, the result, and a proof or a sketch
of one. Section 3 contains a complete proof of the main result. The original form of
Question 7 is due to Christopher Birkbeck and Alex Torzewski; the paper adds a
strongly noetherian example. The author field of the draft is empty.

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

## Links to the formalization

Theorems in the web edition have a "Lean source" label, which shows the formal
statement and links to its source. [`crosswalk/lean-decl-map.json`](crosswalk/lean-decl-map.json)
lists these statements, with the commit from which each is copied and a note where
the formal statement differs from the one in the paper. The differences are also
explained in Section 1.4 of the paper. In particular, the proof of the main
theorem given in Section 3 uses tilting, while the formal proof does not.

Building the paper does not check the Lean proofs; that is done by the main project.

## Build checks and limitations

See [`PAPERFORGE_CHECK.md`](PAPERFORGE_CHECK.md) for the check results and the
remaining reference-validation limitations. No reference PDF or plagiarism
check is reported as successful when its source corpus is absent. The small
instance adjustments to the Question 7 setup are recorded in
`toolchain-lock.json`: question-environment rewrites, portable fonts/assets,
AMS title/abstract formatting, and omission of unused Runestone classroom
services. The Paper Forge validators remain enabled.
