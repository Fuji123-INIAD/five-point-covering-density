# Lean reconstruction

This project pins `leanprover/lean4:v4.19.0` and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. [lake-manifest.json](lake-manifest.json) pins the other dependencies. The package ships project sources and witness inputs. Lake fetches the upstream dependencies and the build script downloads the Mathlib cache. Use a 64-bit Linux host with Elan, Git, Bash, GNU time, Python 3.12+, and enough RAM and disk for the generated sources, objects and joins. A 32 GiB machine was used for the recorded campaign. A source-only run can be long.

```sh
cd lean
lean --version
bash r2/rebuild.sh
```

The build runs the fixed source-only route from the audited proof source. The 372 prime proofs are emitted by `r2/prime_suite.py` and `r2/prime_mixed_suite.py`. The signed-residue and physical-coordinate leaves are emitted by `r2/signed_suite.py` and `r2/composite_grid.py`. The latter consumes the unpacked packed archive. The generators write generated Lean source and compiled proof objects inside the checkout/build tree. The joins provide definitions and proof-bearing diameter lists to `CoverFive.R2Main`. Keep the source tree and the generated objects together for replay. The original CI used some verified existing proof objects. This source-only recipe rebuilds the project proofs.

The build's final step checks the three exact theorem types and axiom whitelist. To repeat only that audit after a successful build:

```sh
lake env lean -j1 -s 65536 R2Audit.lean > .lake/main-axioms.txt
python3 r2/audit_result.py .lake/main-axioms.txt
```

The diameter-33 completeness control can be run once its foundation module is built.

```sh
lake build CoverFive.R2SeedGrid
lake env lean -j1 r2/CoverageControl.lean
```

## Fresh upstream replay

Given proof objects from a source build or the corresponding saved snapshot, the following uses pinned lean4checker revision `e11f65c651edd58d68ba260015d2bfde5102cd7f`. It re-adds the declarations in the import closure to a fresh environment using the Lean kernel. It treats axioms as axioms and skips unsafe and partial declarations. Run the exact-type and transitive axiom audit above alongside this check.

```sh
checker="$PWD/.lake/review-tools/lean4checker-4.19"
python3 r2/review.py prepare --checker "$checker"
python3 r2/review.py fresh --checker "$checker" \
  --root CoverFive.R2Main --theorem CoverFive.fivePointMaximum \
  --maximum --out "$PWD/.lake/review-fresh"
```

The recorded independent replay completed on 10 December 2026. It used copies of saved proof objects in a fresh kernel. The source build above regenerates inputs and recompiles the Lean project. [Independent replay record](../evidence/lean-replay/README.md) The lightweight package check in the root README is suitable for routine CI.
