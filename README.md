# All Cube Sections Within 15 Degrees of Every Coordinate Axis Satisfy Hadwiger's (1957) Illumination Conjecture (Theorems 1.1–1.3 and Proposition 1.4)

What is in this repository:

- `lean/`: the Lean 4 formalization, Palomar metadata (`formalization.yaml`), claim map, comparator configuration, and verification commands for the five compared statements (see [`lean/README.md`](lean/README.md)).
- `LICENSE`: Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`) license text.
- `NOTICE`: third-party attribution notices.

This package compares five statements of *All Cube Sections Within 15 Degrees of Every Coordinate Axis Satisfy Hadwiger's (1957) Illumination Conjecture* (version 1, December 29, 2026; Zenodo DOI `10.5281/zenodo.25739973`, concept DOI `10.5281/zenodo.25739972`): Theorems 1.1, 1.2, and 1.3 (equations (1.4) and (1.5)), together with Proposition 1.4's main inner-ball uniform sharpening (`proposition_1_4`, grouped with Theorem 1.1, improving `13/50` to `3/10` under the extra inner-ball condition `euclidClosedBall c (sqrt(r) * delta) subset interior (zonotope W)`), all proved unconditionally from Mathlib using only Lean's three standard axioms. Four companion results—the elementary sufficient-condition helper (`proposition_1_4_sufficient`), the parallelotope sharpness estimates (`proposition_1_5_lower`, `proposition_1_5_equality`), and the codimension-two separation example (`proposition_6_1`)—are also proved unconditionally in the accompanying library (`lean/CubeSectionIllumination/Paper/Statements.lean`) outside this five-statement registry comparison set.

Copyright (C) Dave Goel 2026–now. Available under [CC BY-NC-SA 4.0](LICENSE); see [`NOTICE`](NOTICE) for third-party attribution.
