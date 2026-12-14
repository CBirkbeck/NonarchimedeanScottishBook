# Online Paper Forge edition

The publication URL is <https://cbirkbeck.github.io/NonarchimedeanScottishBook/>.
The first deployment is performed by the `Publish Paper Forge edition` workflow.

`site.zip` is an unchanged copy of the validated portable edition. It is
8,494,715 bytes and has SHA-256:

```text
20ebd5929604f1e260b9d23d94a897637369b05d63c9604fbdc3270a9734e74d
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

The archive contains 433 entries: the paper, bundled web/font assets, source
statement pages, the PDF, local viewing instructions and build provenance.
Its `.mapping.json` is only `{"source/main.ptx": ["paper"]}`. The provenance
contains toolchain versions, repository URLs/commit hashes and
artifact checksums; it contains no credentials, local absolute paths or
unrelated repository files. Lean source excerpts and links are intentional
parts of the published paper. GitHub links into the private repository still
require repository access.

The existing edition was validated offline, including all mathematical
rendering and Lean badges. Deployment uses its existing files without a
mathematical rebuild. For a future edition, regenerate and validate the site,
replace the archive and checksum, and update the workflow's explicit expected
hash and byte count in the same change.
