# Kernel axiom audit

Lean reported dependencies for 9 distinct declarations in 9 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CubeSectionIllumination.Paper.proposition_1_4` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `CubeSectionIllumination.Paper.proposition_1_4_sufficient` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CubeSectionIllumination.Paper.proposition_1_5_equality` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `CubeSectionIllumination.Paper.proposition_1_5_lower` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CubeSectionIllumination.Paper.proposition_6_1` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CubeSectionIllumination.Paper.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CubeSectionIllumination.Paper.theorem_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CubeSectionIllumination.Paper.theorem_1_3_det` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CubeSectionIllumination.Paper.theorem_1_3_general` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
