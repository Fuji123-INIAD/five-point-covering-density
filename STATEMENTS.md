# Mathematical statements and Lean declarations

The three main declarations are in [R2Main.lean](lean/CoverFive/R2Main.lean). [R2Audit.lean](lean/R2Audit.lean) checks the following unconditional types against the actual compiled declarations.

```lean
∀ S : Finset ℤ, S.card = 5 →
  ∃ q : ℕ, 0 < q ∧ ∃ C : Finset ℕ, C ⊆ Finset.range q ∧
    11 * C.card ≤ 3 * q ∧ CoverFive.Covers S (CoverFive.periodSet q C)
-- CoverFive.universalPeriodicUpper

IsGreatest {δ : ℝ | ∃ S : Finset ℤ, S.card = 5 ∧ CoverFive.coveringDensity S = δ} (3 / 11)
-- CoverFive.fivePointMaximum

IsGreatest {δ : ℝ | ∃ S : Finset ℤ, S.card = 5 ∧ CoverFive.BJR.finiteDensity S = δ} (3 / 11)
-- CoverFive.bjrFivePointMaximum
```

| Claim or definition | Lean declaration and scope |
| --- | --- |
| $S+T=\mathbb Z$ and canonical residues | `CoverFive.Covers` and `CoverFive.periodSet` in [Basic](lean/CoverFive/Basic.lean). |
| Symmetric density of the centers and infimum over covers | `HasDensity` and `coveringDensity` in [Density](lean/CoverFive/Density.lean). |
| Minimum centers covering $[1,n]$ as in BJR §5 | `BJR.CoversInterval`, `BJR.tau` in [BJR](lean/CoverFive/BJR.lean). Centers range over all integers. |
| Normalized finite-interval limit and equality with covering density | `BJR.finiteDensity`, `BJR.tau_tendsto_coveringDensity`, `BJR.coveringDensity_eq_finiteDensity` in [BJRBridge](lean/CoverFive/BJRBridge.lean). |
| Infimum over lower frequencies along arbitrary growing intervals | `BJR.coveringDensity_eq_inf_liminf` in [ArbitraryDensity](lean/CoverFive/ArbitraryDensity.lean). |
| Sharp example and uniform interval inequality | `s0_density_eq` in [Density](lean/CoverFive/Density.lean) and `lower_interval` in [Lower](lean/CoverFive/Lower.lean). |
| All finite proof branches | The classification in [R2Partition](lean/CoverFive/R2Partition.lean) and proof-bearing join in [R2Link](lean/CoverFive/R2Link.lean). |
| Minimum efficiency $11/15$ | Reciprocal conversion from the audited BJR statement, shown in [the proof](PROOF.md). |
| Higher dimensions, Minkowski variant, and the T22 residual row count | The manuscript gives the higher-dimensional and Minkowski arguments in prose. The C++ replay checks the historical row count. |

The recorded eleven-declaration audit contains exactly `propext`, `Classical.choice` and `Quot.sound` for each declaration. [Axiom audit](evidence/axioms.txt)
