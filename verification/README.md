# Executable verification

- `certify.cpp` generates witnesses by traversing failed-pair triangles and searching for a periodic cover for each residual case.
- `verify.cpp` implements a separate traversal, rederives failed pairs using slope masks and validates accepted covers by scalar residue addition. It shares the strict decimal parser with the generator.
- `check_lower.py` checks the lower-bound potential and the sharp example. `regression.py` covers malformed input, missing and surplus records, overflow, invalid masks and Linux output errors.
- `smoke.sh` runs only small compiler and regression cases. `replay.py` runs the finite computation through the full diameter cutoff. The [Lean rebuild and fresh replay](../lean/README.md) have their own trust boundary.
