# All Cube Sections Within 15 Degrees of Every Coordinate Axis Satisfy Hadwiger's (1957) Illumination Conjecture (Theorems 1.1–1.3)

What is in this repository:

- `lean/`: the Lean 4 formalization, Palomar metadata (`formalization.yaml`), claim map, comparator configuration, and verification commands for the four compared main theorem statements (see [`lean/README.md`](lean/README.md)).
- `LICENSE`: Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`) license text.
- `NOTICE`: third-party attribution notices.

This package compares all three main theorems of *All Cube Sections Within 15 Degrees of Every Coordinate Axis Satisfy Hadwiger's (1957) Illumination Conjecture* (version 1, December 29, 2026; Zenodo DOI `10.5281/zenodo.25739973`, concept DOI `10.5281/zenodo.25739972`) in four comparison statements (`theorem_1_1`, `theorem_1_2`, `theorem_1_3_general`, `theorem_1_3_det`), proved unconditionally from Mathlib using only Lean's three standard axioms. Propositions 1.4, 1.5, and 6.1 are also proved unconditionally in the accompanying library (`lean/CubeSectionIllumination/Paper/Statements.lean`) outside the four-statement registry comparison set.

Copyright (C) Dave Goel 2026–now. Available under [CC BY-NC-SA 4.0](LICENSE); see [`NOTICE`](NOTICE) for third-party attribution.
