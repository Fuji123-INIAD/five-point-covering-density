# Verification evidence

## Fixed source verification

The main Lean source is extracted from proof source commit `6e1298bab8607a8f67a3e04d85191d9470904325`. The English proof and the C++ certificate replay start from manuscript source commit `d12ed7ebdb558732f54898c0788af68eb42dad95`. The package contains its inputs and does not require access to either original repository snapshot.

| Check | Recorded result |
| --- | --- |
| Full-range Lean campaign | Run 48038507653, attempt 1, job 147381375982, completed successfully on 2026-12-09 JST. Common modules, two source pilots, 372 prime declarations, eight composite slices, join and exact theorem and axiom checks passed. Of the 2,238 composite diameters, 1,217 were compiled from source during the run and 1,021 used verified existing proof objects. |
| Separate exact-target and axiom audit | Eleven declarations passed in a separate checkout. The recorded axiom output matched the CI output. [Lean audit output](axioms.txt) |
| Fresh independent kernel replay of the final target | The independent run completed with exit code 0 at 06:54 JST on 2026-12-10 after rechecking `CoverFive.R2Main` and its eligible transitive imports from saved `.olean` objects. The post-replay audit checked the three exact theorem types and eleven axiom sets. [Independent replay record](lean-replay/README.md) |
| Earlier independent finite computations | The T22 record reports successful Astra and Gemini Neon verifier reruns on the fixed catalogue. The author-side replay is included. |
| Lightweight verification in a clean Linux copy | Both commands in the [README](../README.md) passed. The compiler, the generator and the checker exercised valid inputs, malformed inputs, and Linux output failures. The archived input and all checksums in the tested tree passed. [Package smoke output](smoke.txt) |
| T28-R2 release-preparation checks | The byline and ORCID link match the approved metadata. CITATION.cff passed the official CFF 1.2.0 schema. A new clean Linux export passed package checksums, the lower-bound check, the C++ regression suite, and Linux output-failure controls. [R2 smoke output](smoke-r2.txt) |
| T28-R3 manuscript and package | All eight regenerated PDF pages were rendered and inspected. The density-limit condition in Section 1 and the full repository URL in Section 8 are visible. The URL annotation has the same destination. All 256 Appendix A entries extracted from the PDF match the Bellman certificate in state order. The two lightweight checks passed in a clean Linux export. |
| Section 4 notation correction | The manuscript and proof now use the same third coordinate in both lattice definitions. The extracted PDF text differs from the approved R3 PDF only at that coordinate. All eight pages were compared after rendering; the only visual change is in the corrected paragraph on page 4. The package and C++ smoke checks passed in a clean Linux export. |
| Hosted GitHub Actions | During the private-candidate stage, a hosted run returned failure without step results or a retrievable job log. The same lightweight commands passed in the clean Linux export. [Package workflow](../.github/workflows/check.yml) |

## C++ residual rows and reflection

The canonical witness stream (SHA-256 `76881319c5c6b8de9d9c61db7ea8d447c1c7e4b37b02ae9e583fa071a60ce19c`) uses columns `d a b c q mask`. Counting its 6,051,776 rows independently of the generator confirmed that all satisfy $a\le d-c$. On the boundary $a=d-c$ there are 20,521 rows. All reflected partners $(d,a,d-b,c)$ occur, including 31 fixed rows with $2b=d$. Keeping one orientation in each of the 10,245 distinct pairs gives 6,041,531 orbits. The counts refer to the C++ finite range $4\le d\le2661$. Lean's finite range ends at 2650.

[Literature comparison](literature.md)

The [SHA-256 list](SHA256SUMS) identifies the distributed package files. The [witness manifest](../lean/certificates/archive-manifest.json) also records the uncompressed canonical stream and per-part checks. Host inventories, raw runner logs and private reviews are retained in the research records.
