# Build the research note

Run from the repository root with Tectonic 0.17 or with a recent TeX Live distribution containing the LaTeX packages used in the source.

```sh
cd paper
tectonic five-point-covering.tex
```

With TeX Live, run `pdflatex -interaction=nonstopmode -halt-on-error five-point-covering.tex` twice in `paper/`. The first run resolves the labels and the second inserts citations and cross-references. The bibliography is in [references.tex](references.tex). See [References and editions](REFERENCES.md) for the links and numbering conventions.
