#!/bin/sh
# Renders the figures of the paper (figure environments of ../../paper/detcofpos.tex) as
# ../figures/<label>.png, the images that build.py places at the markers of these figures.
set -e
cd "$(dirname "$0")"
mkdir -p tmp/figures ../figures
python3 -I - <<'PY'
import re
t = open("../../paper/detcofpos.tex", encoding="utf-8").read()
pre = t[t.index("\\newcommand{\\RR}"):t.index("\\makeatletter")]
for m in re.finditer(r"\\begin\{figure\}.*?\\end\{figure\}", t, re.S):
    pic = re.search(r"\\begin\{pgfpicture\}.*?\\end\{pgfpicture\}", m.group(0), re.S).group(0)
    lab = re.search(r"\\label\{([^}]*)\}", m.group(0)).group(1)
    name = re.sub(r"[^A-Za-z0-9]+", "-", lab)
    open("tmp/figures/%s.tex" % name, "w", encoding="utf-8").write(
        "\\documentclass[border=4pt]{standalone}\n\\usepackage{amsmath,amssymb,mathtools,mathrsfs,dsfont,tikz,enumitem}\n"
        + pre + "\\begin{document}\n" + pic + "\n\\end{document}\n")
PY
for f in tmp/figures/*.tex; do
  n=$(basename "$f" .tex)
  (cd tmp/figures && pdflatex -interaction=nonstopmode "$n.tex" >/dev/null)
  gs -q -dSAFER -dNOPAUSE -dBATCH -sDEVICE=png16m -dTextAlphaBits=4 -dGraphicsAlphaBits=4 -r220 -sOutputFile="../figures/$n.png" "tmp/figures/$n.pdf"
  echo "figures/$n.png"
done
