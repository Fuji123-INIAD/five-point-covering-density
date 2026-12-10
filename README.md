# The worst covering density of a five-point subset of the integers

[![Zenodo version DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25030967.svg)](https://doi.org/10.5281/zenodo.25030967)

**Yuki Fujita** · Independent Researcher · Preprint, version 1.0.0. [ORCID](https://orcid.org/0009-0006-0581-6828)

Every five-element set $S\subset\mathbb Z$ has a periodic translational cover of $\mathbb Z$ with center density at most $3/11$. For $S=\{0,1,3,4,8\}$, that density is optimal over all covers with a defined density. In Bollobás, Janson and Riordan's notation this gives a maximum covering density of $3/11$ and a minimum covering efficiency of $11/15$. Their Table 3 gives the example and hence the lower bound. The new universal upper bound settles the five-point case of Question 5.7. A complete classification of extremizers remains open. [Original paper](https://arxiv.org/abs/0910.3815v2)

The C++ proof checks normalized diameters $4$ through $2661$ and uses the Minkowski cutoff from $2662$ onward. The Lean proof of the same theorem checks $4$ through $2650$ and uses an integer-refined cutoff from $2651$ onward. The higher-dimensional corollary is outside the Lean development. The known projection principle transfers the worst efficiency to every dimension, and a periodic construction bounds the optimal density of each noncollinear five-point set by $1/4$.

**Human-supervised AI-driven research.** AI systems carried out the overwhelming majority of the substantive research, including identifying the problem, surveying related work, designing the methods, developing and testing the proofs, running independent adversarial reviews, formalizing the main theorem in Lean, and preparing the manuscript. The human project owner set the objectives, chose a direction from AI proposals, allocated resources, supervised the work, and is responsible for approval and publication. The owner makes no claim of independently deriving the proofs or personally performing the mathematical verification. The note has not undergone human expert peer review.

[Research note (PDF)](paper/five-point-covering.pdf) · [Complete computer-assisted proof](PROOF.md) · [Lean statements](STATEMENTS.md) · [Verification evidence](evidence/README.md) · [AI disclosure](AI-DISCLOSURE.md)

## Reproduce

Run these commands from the repository root. Python 3.12+ is sufficient for the first command. The second also uses Bash and a GCC-compatible C++20 compiler such as GCC or Clang.

```sh
python3 verification/check_package.py
bash verification/smoke.sh
```

The first command checks the release checksums, the compressed witness parts and the 496 Bellman inequalities. The second compiles the author-side generator and the separately implemented verifier, checks small positive cases and runs malformed-input regression tests. These are the checks in the lightweight GitHub Actions workflow.

```sh
python3 verification/replay.py
python3 verification/replay.py --stream --regression
```

The first of these two commands exhausts the finite author-side proof with the compact catalogue. The extended replay also reconstructs and checks all 6,051,776 long-form witness records. Plan for about 1 GiB of RAM and 150 MB of temporary disk space. See the [certificate formats](certificates/README.md).

The [Lean instructions](lean/README.md) describe a separate long-running build from source using Lean 4.19.0 and a pinned Mathlib revision, plus fresh replay with the upstream lean4checker. The historical full-range Lean campaign and the subsequent exact-target axiom audit passed. The independent fresh kernel replay of `CoverFive.R2Main` and its transitive imports completed with exit code 0 at 06:54 JST on 10 December 2026, following the post-replay type and axiom audit. It started from saved `.olean` proof objects. The full project rebuild from source is a separate procedure. [Independent replay record](evidence/lean-replay/README.md)

Cite the preprint as Yuki Fujita, *The worst covering density of a five-point subset of the integers*, version 1.0.0. Cite a Git commit when referring to a specific snapshot of the reproducibility package. The code and Lean sources use MIT. The preprint, documentation, certificates, and computation data use CC BY 4.0 to the extent of the rights the author can license. [Version DOI 10.5281/zenodo.25030967](https://doi.org/10.5281/zenodo.25030967) · [Concept DOI 10.5281/zenodo.25030965 (all versions)](https://doi.org/10.5281/zenodo.25030965) · [Citation metadata](CITATION.cff) · [License scope](LICENSING.md) · [Release and archival checklist](RELEASE.md)
