"""Emit LaTeX for the linked contribution index and research notes. Requires Pandoc 3.

From the repository root:
    python3 scripts/build_extensions.py > extensions.tex
    pdflatex extensions.tex
    pdflatex extensions.tex
    pdflatex extensions.tex
    mv extensions.pdf notes/Extensions.pdf
To build the standalone Problem 2 paper, use --question2 and redirect to
Problem2Sheafy.tex, run pdflatex twice and move Problem2Sheafy.pdf into notes/.
The .tex and auxiliary files are temporary.
"""
from pathlib import Path
import argparse
import re
import subprocess
from urllib.parse import urljoin

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--question2", action="store_true")
standalone = parser.parse_args().question2

base = "https://github.com/CBirkbeck/NonarchimedeanScottishBook/blob/research/scottish-book-extensions/notes/"
notes = Path(__file__).resolve().parents[1] / "notes"
items = [
    ("2Sheafy", "Perfectoid descent", "A stably uniform counterexample in mixed characteristic"),
    ("7-37", "Noetherian rings of definition", "A nonreduced chart, finite Frobenius and a Jacobian criterion"),
    ("9Tate", r"Finite \'etale maps", "Ascent and descent of stable uniformity on the analytic locus"),
    ("11Lean", "Classical rigid spaces", "A comparison with the strong G-topology"),
    ("16Sites", "Diamond atlases", r"Comparing the pro-\'{e}tale and v-sites"),
    ("18Beyond", "Local systems", r"Frame towers on the finite \'{e}tale site without a uniformity hypothesis"),
    ("20Adic", "Swan seminormalization", "Integral perfectoid completion in the presence of $p$-torsion"),
    ("22Integral", "Tilting", "The same generator bounds on the integral rings, tilts and Witt vectors"),
    ("30Stalk", "A nonnoetherian stalk", "The one-dimensional example and a uniform domain in characteristic two"),
    ("32Radii", "Arbitrary polyradii", "Sheafiness by scalar extension and descent"),
    ("36Parameters", "Endomorphisms", "A distance formula using additive polynomials"),
    ("40GoodReduction", "Relative perfectoid towers", "Mixed Raynaud extensions and elliptic schemes with changing reduction"),
]

print(r"""
\documentclass[11pt,a4paper]{article}
\usepackage[left=25mm,right=25mm,top=24mm,bottom=24mm,headheight=15pt]{geometry}
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath,amssymb,fancyhdr,titlesec,xcolor,hyperref}
\definecolor{ink}{HTML}{16344A}
\definecolor{sea}{HTML}{086966}
\hypersetup{colorlinks=true,urlcolor=sea,linkcolor=ink,
pdftitle={Nonarchimedean Scottish Book - Contributions and research notes}}
\setlength{\parindent}{0pt}
\setlength{\parskip}{4.5pt plus 1pt minus 1pt}
\setlength{\emergencystretch}{3em}
\newcommand{\tightlist}{\setlength{\itemsep}{1pt}\setlength{\parskip}{1pt}}
\newcommand{\passthrough}[1]{#1}
\titleformat{\section}{\LARGE\bfseries\color{ink}}{}{0pt}{}
\titleformat{\subsection}{\large\bfseries\color{sea}}{}{0pt}{}
\titlespacing*{\section}{0pt}{0pt}{9pt}
\titlespacing*{\subsection}{0pt}{11pt}{4pt}
\pagestyle{fancy}\fancyhf{}
\fancyhead[L]{\small\sffamily\color{ink}NONARCHIMEDEAN SCOTTISH BOOK}
\fancyfoot[L]{\small\sffamily\color{sea}Research notes for review}
\fancyfoot[R]{\small\sffamily\thepage}
\widowpenalty=10000\clubpenalty=10000
\raggedbottom
""")
if standalone:
    print(r"\hypersetup{pdftitle={A stably uniform counterexample to perfectoid descent}}")
    items = items[:1]
print(r"\begin{document}")
if not standalone:
    print(r"""
\titleformat{\subsubsection}{\bfseries\color{ink}}{}{0pt}{}
""")
    # Reuse the public table so the PDF and the repository give the same answers.
    repo = urljoin(base, "../")
    rows = []
    index = (notes.parent / "README.md").read_text().split("## Reading the proofs")[0]
    for line in index.splitlines():
        if not re.match(r"^\| \[\d+\]\(", line):
            continue
        _, ident, problem, result, refs, _ = (cell.strip() for cell in line.split("|"))
        number, guide = re.fullmatch(r"\[(\d+)\]\(([^)]+)\)", ident).groups()
        links = re.findall(r"\[([^\]]+)\]\(([^)]+)\)", refs)
        assert links and all(url.endswith(".lean") for _, url in links)
        assert 1 <= int(number) <= 40 and (not rows or int(rows[-1][0]) < int(number))
        rows.append((number, guide, problem, result, links))
    assert rows and f"**{len(rows)} questions**" in index
    pages = [rows[i:i+9] for i in range(0, len(rows), 9)]
    print(r"""
\hypertarget{guide}{}\pdfbookmark[0]{Guide to the research notes}{guide}
{\color{sea}\bfseries\sffamily RESEARCH NOTES \quad / \quad 17 DECEMBER 2026}\par
\vspace{4mm}
{\fontsize{25}{30}\selectfont\bfseries\color{ink}The Nonarchimedean Scottish Book\par}
\vspace{2mm}
{\large\sffamily\color{sea}Contributions and Lean proofs\par}
\vspace{4mm}
\hyperlink{index1}{\textbf{Our contributions to %d questions}}\hfill pp.\,\pageref{index1}--\pageref{index%d}\par
The index covers problems and follow-ups left open in the Scottish Book.
Each entry links to the proof guide and Lean code. The chapters below
distinguish checked results from mathematical arguments for review.\par
\setlength{\parskip}{1pt}\vspace{1mm}
""" % (len(rows), len(pages)))
    for key, title, subtitle in items:
        number = re.match(r"\d+", key)[0]
        label = "7, 37" if key == "7-37" else number
        print(r"\noindent\textcolor{sea}{\rule{\linewidth}{0.4pt}}\\[1pt]")
        print(r"\hyperlink{q%s}{\makebox[17mm][l]{\bfseries\sffamily\color{sea}%s}"
              r"\bfseries %s}\hfill \pageref{q%s}\par" % (number, label, title, number))
        print(r"\vspace{-3pt}\hspace*{17mm}{\small " + subtitle + r"}\par")

    print(r"\clearpage\setlength{\parskip}{3pt}")
    for page, group in enumerate(pages, start=1):
        heading = "Contributions %s--%s" % (group[0][0], group[-1][0])
        print(r"\clearpage\fancyhead[R]{\small\sffamily\color{sea}CONTRIBUTIONS}")
        print(r"\hypertarget{index%d}{}\phantomsection\label{index%d}" % (page, page))
        print(r"\pdfbookmark[0]{%s}{list%d}" % (heading, page))
        print(r"{\LARGE\bfseries\color{ink}%s}\hfill\hyperlink{guide}{\small Research notes}\par" % heading)
        print(r"\small Select a number for its proof guide or a link below the question for Lean code.\par")
        for number, guide, problem, result, links in group:
            print(r"\noindent\textcolor{sea}{\rule{\linewidth}{0.4pt}}\par")
            print(r"\noindent\parbox[t][16.5mm][t]{10mm}{\vspace{0pt}\large\bfseries\sffamily\href{%s}{%s}}%%" %
                  (urljoin(repo, guide), number))
            print(r"\parbox[t]{66mm}{\vspace{0pt}\raggedright\small\bfseries\color{ink}" + problem +
                  r"\\[1.5pt]{\normalfont\footnotesize\sffamily " +
                  r" \enspace ".join(r"\href{%s}{%s}" % (urljoin(repo, url), name)
                                   for name, url in links) + r"}}\hfill%")
            print(r"\parbox[t]{79mm}{\vspace{0pt}\raggedright\small " + result + r"}\par")
    print(r"\clearpage\normalsize\setlength{\parskip}{4.5pt plus 1pt minus 1pt}")
for key, title, _ in items:
    number = re.match(r"\d+", key)[0]
    print(r"\clearpage\fancyhead[R]{\small\sffamily\color{sea}PROBLEM %s}" % number)
    print(r"\hypertarget{q%s}{}\phantomsection\label{q%s}" % (number, number))
    if key == "7-37":
        print(r"\fancyhead[R]{\small\sffamily\color{sea}PROBLEMS 7 AND 37}")
    filename = "NoetherianVariants.md" if key == "7-37" else f"Problem{key}.md"
    body = (notes / filename).read_text()
    if key == "30Stalk":
        body += "\n\n" + (notes / "Problem30Uniform.md").read_text()
    body = re.sub(r"\]\(([^)]+)\)", lambda m: "](" + urljoin(base + filename, m[1]) + ")", body)
    latex = subprocess.check_output(
        ["pandoc", "--from=markdown-auto_identifiers", "--to=latex", "--wrap=none"],
        text=True, input=body)
    if key == "30Stalk":
        latex = latex.replace(r"\section{A uniform domain", r"\clearpage\section{A uniform domain")
        latex = latex.replace(r"\subsection{9. Structure", r"\clearpage\subsection{9. Structure")
    if key == "40GoodReduction":
        latex = latex.replace(r"\subsection{A family where", r"\clearpage\subsection{A family where")
        latex = latex.replace(r"\subsection{The multiplication tower of an elliptic scheme}",
                              r"\clearpage\subsection{The multiplication tower of an elliptic scheme}")
    if key == "2Sheafy":
        latex = latex.replace("counterexample to perfectoid descent",
                              r"counterexample to\texorpdfstring{\\}{ }perfectoid descent")
    if key == "11Lean":
        latex = latex.replace(r"\subsection{6.", r"\clearpage\subsection{6.")
    # Permit line breaks inside qualified Lean declarations.
    latex = re.sub(r"\\texttt\{[^{}]+\}", lambda m: m[0].replace(".", r".\allowbreak{}")
                   .replace(r"\_", r"\_\allowbreak{}"), latex)
    if key == "7-37":
        latex = r"\begingroup\setlength{\parskip}{2pt}" + latex + r"\par\endgroup"
    if key == "16Sites":
        latex = r"\begingroup\small " + latex + r"\par\endgroup"
    print(latex)
print(r"\end{document}")
