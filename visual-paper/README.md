# Visual Paper

An interactive reading of “Lower semicontinuity and relaxation under the positive determinant constraint in dimension three”
(the article: [`../paper/detcofpos.pdf`](../paper/detcofpos.pdf)). It is generated from the
LaTeX source of the article and from the registry of the Lean formalization
([`../lean/REGISTRY.md`](../lean/REGISTRY.md)).

Open `index.html` in a browser. No server and no network are needed.
`index.html` contains everything it needs (styles, fonts, scripts, data, images), so that it
also works in a browser which has no access to the other files of the folder.

## What it offers

* **The article as one continuous text**, in the order of the source, set in the face of its
  formulas (Computer Modern, through the KaTeX fonts), at three depths: *Statements*, *Proof
  outline* (adds the steps of each proof, each with the results it cites) and *Full text*.
* **Previews of every cross-reference**, and citation in the margin, with “Go to” and a
  return button.
* **A margin for each result**: its editorial name, its Lean status (with the declarations and the
  files), what it uses and what uses it.
* **Three interactive figures**, placed in the text next to the results they illustrate: the range of
  exponents (after Theorem 1), the architecture of the proofs with the Lean declarations of each
  result (end of the introduction) and the contraction of the shell (after the proposition on nested
  spheres). They are not part of the article. They are shown at the depths *Proof outline* and
  *Full text*. The eight figures of the article are shown as images.
* **Atlas**: the dependency graph read from the references of the text.
* **Lean**: the declarations attached to each numbered statement, with their status, a note when the
  formal statement differs from the text, and their files.
* Search, keys (`?` lists them), light and dark themes, text size, phone layout.

The links to the Lean files (`../lean/`) are relative: keep the folders of the repository side by
side.

## Rebuilding

The LaTeX source of the article is not distributed in this repository. The commands below need it, and they are given for
the record. The page `index.html` is complete and does not need to be rebuilt.

    cd build && ./figures.sh && python3 -I build.py && python3 -I standalone.py && rm -rf tmp

`build/figures.sh` renders the figures of the article as images (it needs LaTeX and Ghostscript).
`build/build.py` reads `../paper/detcofpos.tex` and `../paper/detcofpos.aux` (compile the article
first: run `pdflatex detcofpos` three times in `../paper`), and `../lean/REGISTRY.md`, and writes `data.js`.
The placement, titles and captions of the interactive figures are the list `FIGURES` of
`build/build.py`; their drawing is `js/figures.js`. Formulas are rendered with KaTeX through Node, or
through macOS JavaScriptCore when Node is absent; the script prints the number of KaTeX errors,
which should be 0.

## Checks

`tests/check.js` runs inside the page (paste it in the browser console). It checks that every
cross-reference and citation has a target, that every result, prose piece and proof step of the
source is in the text, that the statements match the source, that no formula failed, that the three interactive figures are drawn, and that the Lean marks
agree with the registry.

## Files

| File | Content |
|---|---|
| `index.html` | the page, in a single file, written by `build/standalone.py` |
| `build/index.src.html`, `css/vp.css` | source of the page, typography and themes (shared with the other visual papers) |
| `css/figures.css`, `js/figures.js` | the interactive figures |
| `js/core.js` | indexes of the data: order, references, Lean status |
| `js/text.js` | the continuous text, margin notes, contents |
| `js/peek.js` | previews of references and citations |
| `js/atlas.js` | the layered dependency drawing (SVG, no library) |
| `js/ledgers.js` | the Lean ledger: one table for the results of the article, one for the auxiliary statements of the appendices |
| `js/app.js` | routes, depth, reading position, search, keys |
| `data.js` | generated content |
| `build/` | generator |
| `tests/check.js` | checks run in the page |
| `vendor/` | KaTeX 0.16.11 (MIT license, see `vendor/THIRD_PARTY_LICENSES`) |

This folder is under CC BY 4.0 (`LICENSE`).
