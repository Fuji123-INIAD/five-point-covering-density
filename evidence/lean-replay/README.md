# Independent Lean kernel replay

The independent run ended successfully on **2026-12-10 at 06:54 JST** (2026-12-09 at 21:54 UTC). The final receipt records exit code 0 after the fresh replay and the post-replay exact-type and axiom checks. The replay phase took 21 h 23 min 03.495 s on x86-64 Linux with Lean 4.19.0. [Execution record](execution.txt) · [Run metadata and input fingerprints](run.json)

The pinned [lean4checker revision](https://github.com/leanprover/lean4checker/tree/e11f65c651edd58d68ba260015d2bfde5102cd7f) ran with `--fresh` on a temporary wrapper that imports `CoverFive.R2Main`. It re-added eligible declarations in the transitive import closure from copies of saved `.olean` files to a fresh Lean kernel environment. The checker treats axioms as axioms and skips unsafe and partial declarations. The input snapshot contained 13,811 project objects. This is a snapshot count. The record gives the manifest fingerprint and the hashes of four principal proof objects matched against the original CI records.

After replay, the exact-type audit covered `CoverFive.universalPeriodicUpper`, `CoverFive.fivePointMaximum`, and `CoverFive.bjrFivePointMaximum`. The transitive axiom dependencies of all eleven audited declarations were `propext`, `Classical.choice`, and `Quot.sound`. The output is byte-for-byte identical to the original CI axiom audit. [Post-replay audit](axioms-rechecked.txt) · [Statement and audit scope](../../STATEMENTS.md)

An earlier launcher check exited 1 after building the checker because it requested an unavailable default module. The final run used the explicit import wrapper and completed with exit code 0. The [source reconstruction procedure](../../lean/README.md) regenerates inputs and recompiles project proofs in a separate build. The completed replay began with saved proof objects and compiled the temporary wrapper and audit commands.

The execution record contains the fresh checker output and the final run driver log. The metadata records the checked input fingerprints and completion receipt. The public record uses only paths relative to this repository.
