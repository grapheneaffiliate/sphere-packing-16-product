"""Generate a preprint from the checked proof text. No paths are written to the source tree."""
from pathlib import Path
import argparse, datetime, hashlib, json, os, re, subprocess, tempfile
HERE = Path(__file__).resolve().parent
SHORT = "Product packings in dimension 16"
HEADER = r"""
\documentclass[11pt,a4paper]{article}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage[left=23mm,right=23mm,top=23mm,bottom=24mm,headheight=15pt,headsep=8mm,footskip=15mm]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools,lmodern}
\usepackage{microtype,xcolor,booktabs,array,longtable,calc,graphicx,adjustbox,fancyhdr,enumitem}
\usepackage[unicode=true,breaklinks=true]{hyperref}
\usepackage{bookmark,etoolbox}
\AtBeginEnvironment{longtable}{\small}
\let\basecode\texttt
\renewcommand{\texttt}[1]{{\small\basecode{#1}}}
\definecolor{ink}{HTML}{1A3245}
\definecolor{accent}{HTML}{006C71}
\definecolor{quiet}{HTML}{4A5D6B}
\hypersetup{pdftitle={@@TITLE@@},pdfauthor={Timothy McGirl},colorlinks=true,urlcolor=accent,linkcolor=accent}
\pagestyle{fancy}\fancyhf{}
\fancyhead[L]{\sffamily\small\color{quiet}Timothy McGirl}
\fancyhead[R]{\sffamily\small\color{quiet}Product packings in dimension 16}
\fancyfoot[L]{\sffamily\footnotesize\color{quiet}Preprint \enspace / \enspace Formal proof in Lean 4}
\fancyfoot[R]{\sffamily\small\thepage}
\renewcommand{\headrulewidth}{0.3pt}
\setlength{\parindent}{0pt}
\setlength{\parskip}{3.4pt plus 1pt minus 1pt}
\setlength{\emergencystretch}{3.5em}
\setlist{leftmargin=1.65em,topsep=.3em,itemsep=.3em}
\setcounter{secnumdepth}{2}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\providecommand{\passthrough}[1]{#1}
\providecommand{\pandocbounded}[1]{#1}
\providecommand{\real}[1]{#1}
\providecommand{\strutboxpad}{}
\DeclareUnicodeCharacter{2212}{\ensuremath{-}}
\DeclareUnicodeCharacter{00D7}{\ensuremath{\times}}
\DeclareUnicodeCharacter{2264}{\ensuremath{\leq}}
\DeclareUnicodeCharacter{2265}{\ensuremath{\geq}}
\DeclareUnicodeCharacter{03C0}{\ensuremath{\pi}}
\DeclareUnicodeCharacter{221A}{\ensuremath{\sqrt{}}}
\pdfinfoomitdate=1
\pdftrailerid{}
\pdfsuppressptexinfo=15
\clubpenalty=9000 \widowpenalty=9000
\setlength{\abovedisplayskip}{6pt}
\setlength{\belowdisplayskip}{6pt}
\raggedbottom
\begin{document}
\thispagestyle{plain}
{\sffamily\bfseries\small\color{accent}DISCRETE GEOMETRY \hfill @@DATE@@\par}
\vspace{2mm}
{\color{accent}\hrule height 1pt}
\vspace{4mm}
{\raggedright\sffamily\bfseries\LARGE\color{ink}@@DISPLAY@@\par}
\vspace{1mm}
{\sffamily\large Timothy McGirl\hfill\small\href{https://doi.org/10.5281/zenodo.25693065}{doi.org/10.5281/zenodo.25693065}\par}
\vspace{2mm}
\begin{minipage}{\linewidth}
{\small\textbf{Abstract.} @@ABSTRACT@@\par}
\end{minipage}
\vspace{1.5mm}
"""
def execute(command, wd, env, body=None):
    q = subprocess.run(command, cwd=wd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       input=body, text=True, env=env, timeout=180)
    if q.returncode:
        raise RuntimeError(q.stdout[-2600:])
    return q.stdout

def build():
    env = dict(os.environ, SOURCE_DATE_EPOCH="1798329600", FORCE_SOURCE_DATE="1", TZ="UTC")
    with tempfile.TemporaryDirectory() as td:
        root=Path(td)
        m=json.loads((HERE/".zenodo.json").read_text())
        head=HEADER.replace("Product packings in dimension 16",SHORT).replace("@@TITLE@@",m["title"])
        displayed=m["title"].replace(" with a 6-frame",r"\\with a 6-frame")
        displayed=displayed.replace(" on the period-six",r"\\on the period-six")
        head=head.replace("@@DISPLAY@@",displayed)
        day=datetime.date.fromisoformat(m["publication_date"]).strftime("%d %B %Y")
        head=head.replace("@@DATE@@",day).replace("@@ABSTRACT@@",m["description"])
        txt=(HERE/"PROOF.md").read_text().strip()
        if not txt.startswith("# "+m["title"]+"\n"):
            raise ValueError("Proof title mismatch")
        txt=txt.split("\n",1)[1].strip()
        tenv=dict(env,LC_ALL="C.UTF-8")
        tex=execute(["pandoc","--from=markdown+tex_math_dollars-raw_tex-raw_html","--to=latex",
                     "--wrap=none","--shift-heading-level-by=-1"],root,tenv,txt)
        tex=re.sub(r"\\\[(.*?)\\\]",lambda m:r"\[\begin{adjustbox}{max width=.985\linewidth}$\displaystyle "+m[1].strip()+r"$\end{adjustbox}\]",tex,flags=re.S)
        (root/"paper.tex").write_text(head+tex+"\n\\end{document}\n")
        args=["pdflatex","-no-shell-escape","-halt-on-error","-interaction=nonstopmode","paper.tex"]
        for i in range(2):
            log=execute(args,root,tenv)
        if re.search(r"undefined references|Reference [^\n]*undefined|Overfull \\[hv]box|Missing character|Citation [^\n]*undefined|^!",log,re.M):
            raise ValueError("\n".join(t for t in log.splitlines() if re.search(r"undefined|Overfull|Missing character|^!",t))[:1200])
        text=execute(["pdftotext","paper.pdf","-"],root,tenv)
        if "??" in text or "Timothy McGirl" not in text or len(text)<3000:
            raise ValueError("Invalid output text")
        return (root/"paper.pdf").read_bytes()
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    out=p.parse_args().output.resolve()
    if out.exists() or out.is_relative_to(HERE) or out.suffix!=".pdf":
        raise ValueError("Choose an unused PDF path outside the project")
    first=build()
    if first!=build():
        raise ValueError("PDF rebuild changed")
    out.write_bytes(first)
    print("PASS identical PDF builds",len(first),hashlib.sha256(first).hexdigest())
