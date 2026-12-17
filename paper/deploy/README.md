# Online Paper Forge edition

The publication URL is <https://cbirkbeck.github.io/NonarchimedeanScottishBook/>.
Publication is performed by the `Publish Paper Forge edition` workflow.

`site.zip` is an unchanged copy of the validated portable edition. It is
8,806,954 bytes and has SHA-256:

```text
05b82fd3a3c2bc7d4a728374c3dd4a4dfd208e0c89a902ef48f696612dc831a4
```

`SHA256SUMS` records the same checksum. The workflow checks both the checksum
and exact byte count before extracting the archive. It rejects path traversal,
links, special files, duplicate members and encrypted entries, and requires
`index.html`, `paper.html` and `paper.pdf`. Only the extracted paper site is
uploaded to GitHub Pages; the repository checkout is never a publication input.

Automatic deployment is restricted to pushes on `main` that change the archive,
its checksum manifest or the deployment workflow. A manual run is permitted on
`main` only, following the existing GitHub Pages environment protection rule. Preparation has read-only repository/Pages access;
only the deployment job receives Pages write and OIDC permissions, in the
`github-pages` environment. Repository visibility is unaffected.

The archive contains 515 entries: the paper, bundled web/font assets, source
statement pages, the PDF, local viewing instructions and build provenance.
Its `.mapping.json` is only `{"source/main.ptx": ["paper"]}`. The provenance
contains toolchain versions, repository URLs/commit hashes and
artifact checksums; it contains no credentials, local absolute paths or
unrelated repository files. Lean source excerpts and links are intentional
parts of the published paper.

The edition was checked offline in a browser, including all formulas. Each formal
statement is copied from a fixed commit, which is shown with it: `a2363fa4`,
`d8d1e18b` or `68b2b223`. Links to the `Challenge.lean` and
`Solution.lean` files lead to the current version on `main`. Deployment uses this
validated static archive without compiling the mathematics. For a future edition, regenerate and validate the site,
replace the archive and checksum, and update the workflow's explicit expected
hash and byte count in the same change.
