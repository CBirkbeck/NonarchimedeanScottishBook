"""Emit LaTeX for the six research notes. Requires Pandoc 3.

From the repository root:
    python3 scripts/build_extensions.py > extensions.tex
    pdflatex extensions.tex
    pdflatex extensions.tex
    mv extensions.pdf notes/Extensions.pdf
The .tex and auxiliary files are temporary.
"""
from pathlib import Path
import re
import subprocess
from urllib.parse import urljoin

base = "https://github.com/CBirkbeck/NonarchimedeanScottishBook/blob/research/scottish-book-extensions/notes/"
notes = Path(__file__).resolve().parents[1] / "notes"
items = [
    ("2Gap", "Perfectoid descent", "A splitting estimate and a closed-image criterion on the tilt"),
    ("9Tate", r"Finite \'etale maps", "Ascent and descent of stable uniformity on the analytic locus"),
    ("11Lean", "Classical rigid spaces", "A comparison with the strong G-topology"),
    ("30Stalk", "A nonnoetherian stalk", "A one-dimensional Tate domain in each positive characteristic"),
    ("32Radii", "Arbitrary polyradii", "Sheafiness by scalar extension and descent"),
    ("36Parameters", "Endomorphisms", "A distance formula using additive polynomials"),
]

print(r"""
\documentclass[11pt,a4paper]{article}
\usepackage[left=25mm,right=25mm,top=24mm,bottom=24mm,headheight=15pt]{geometry}
\usepackage{lmodern,amsmath,amssymb,fancyhdr,titlesec,xcolor,hyperref}
\definecolor{ink}{HTML}{16344A}
\definecolor{sea}{HTML}{086966}
\hypersetup{colorlinks=true,urlcolor=sea,linkcolor=ink,
pdftitle={Nonarchimedean Scottish Book - Six research notes}}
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
\begin{document}
\vspace*{12mm}
{\color{sea}\bfseries\sffamily RESEARCH NOTES \quad / \quad 14 DECEMBER 2026}\par
\vspace{5mm}
{\fontsize{26}{31}\selectfont\bfseries\color{ink}Six questions from the\\Nonarchimedean Scottish Book\par}
\vspace{6mm}
The notes below separate mathematical arguments from their Lean
counterparts. Problem 2 reduces in mixed characteristic to closedness
of a tilted difference image, which remains open. Problems 9, 30 and 32 include
proofs for review beyond the formal results. Problem 11 compares the
site predicates, and Problem 36 gives a more explicit criterion.\par
\vspace{6mm}
""")
for key, title, subtitle in items:
    number = re.match(r"\d+", key)[0]
    print(r"\noindent\textcolor{sea}{\rule{\linewidth}{0.4pt}}\\[2pt]")
    print(r"\hyperlink{q%s}{\large\bfseries %s\quad %s}\hfill \pageref{q%s}\par" %
          (number, number, title, number))
    print(subtitle + r"\par\vspace{2mm}")
for key, title, _ in items:
    number = re.match(r"\d+", key)[0]
    print(r"\clearpage\fancyhead[R]{\small\sffamily\color{sea}PROBLEM %s}" % number)
    print(r"\hypertarget{q%s}{}\phantomsection\label{q%s}" % (number, number))
    body = (notes / f"Problem{key}.md").read_text()
    body = re.sub(r"\]\(([^)]+)\)", lambda m: "](" + urljoin(base, m[1]) + ")", body)
    latex = subprocess.check_output(
        ["pandoc", "--from=markdown-auto_identifiers", "--to=latex", "--wrap=none"],
        text=True, input=body)
    if key == "11Lean":
        latex = latex.replace(r"\subsection{6.", r"\clearpage\subsection{6.")
    print(latex)
print(r"\end{document}")
