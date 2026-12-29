# Kernel axiom audit

Lean reported dependencies for 4 distinct declarations in 4 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CubeSectionIllumination.Paper.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CubeSectionIllumination.Paper.theorem_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CubeSectionIllumination.Paper.theorem_1_3_det` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CubeSectionIllumination.Paper.theorem_1_3_general` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
