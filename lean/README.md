# All Cube Sections Within 15 Degrees of Every Coordinate Axis Satisfy Hadwiger's (1957) Illumination Conjecture (Theorems 1.1–1.3)

Theorem numbers as in version 1 of the paper.

The paper is dated December 29, 2026 (Zenodo DOI `10.5281/zenodo.25739973`; concept DOI `10.5281/zenodo.25739972`). The [front page](../README.md) identifies the paper and licensing terms.

This registry submission compares all three main theorems of the paper—Theorems 1.1, 1.2, and 1.3 (equations (1.4) and (1.5))—in four comparison statements, proved unconditionally from Mathlib using only Lean's three standard axioms. Propositions 1.4, 1.5, and 6.1 (as well as supporting Lemmas 2.1, 3.1, 3.2, and 4.1) are also proved unconditionally in the accompanying library (`CubeSectionIllumination/`) and left outside this four-statement registry comparison set. No step of the paper's own argument is assumed, no external literature result is assumed, no custom Lean axiom is declared, and no external computer check is used.

| Statement | Conclusion in Lean | Assumptions |
| --- | --- | --- |
| Theorem 1.1 (`theorem_1_1`) | `I(K) < 2^(n - r)`. | `1 <= r < n`, `W in R^(r x n)` with `W W^T = I_r`, `K = {x in [-1, 1]^n : W x = c}` meeting `(-1, 1)^n`, and maximum Euclidean column norm `max_j norm(w_j) <= 13/50`. |
| Theorem 1.2 (`theorem_1_2`) | `I(K) < 2^(n - r)`. | `1 <= r < n`, `W in R^(r x n)` with `W W^T = I_r`, `K = {x in [-1, 1]^n : W x = c}` meeting `(-1, 1)^n` (the `13/50` bound is not assumed), orthogonal projection `P in R^(r x r)` of rank `r - t` (`0 <= t < r`), and Euclidean `delta = max_j norm(P w_j)` satisfying `(t <= r/9, delta <= 1/6)`, `(t <= r/5, delta <= 1/8)`, or `(t <= r/3, delta <= 1/17)`. |
| Theorem 1.3, equation (1.4) (`theorem_1_3_general`) | Anisotropic spectral counting bound (1.4) on `I(K) / 2^n`. | `1 <= r < n`, `W in R^(r x n)` with `W W^T = I_r`, `K` meeting `(-1, 1)^n` (with no size limit on `t` or the columns), `0 <= t < r`, `l = r - t >= 1`, `U in R^(l x r)` with `U U^T = I_l` and `U^T U = P`, positive weights `theta_j, gamma_j > 0`, `0 < z <= 1/3`, probability distribution `mu` supported on `l`-subsets `F` with `rank W_F = l`, squared Euclidean norms `a_j = norm(P w_j)^2`, and upper bounds `B_j >= E[abs(cos(sqrt(a_j/theta_j) G))^(1/a_j)]` when `a_j > 0` (`B_j = 1` when `a_j = 0`). |
| Theorem 1.3, equation (1.5) (`theorem_1_3_det`) | `I(K) / 2^n <= masterDetBound V theta B t z (nestedRoundingCost R gamma)`. | Same hypotheses as equation (1.4) without an external distribution `mu` (discharged via projected determinantal basis sampling with `b_j = a_j`). |

- [Core definitions](CubeSectionIllumination/Defs.lean)
- [Top-level theorem statements (all 9 declarations)](CubeSectionIllumination/Paper/Statements.lean)
- [Comparison statements (4 main theorem declarations)](RegistryChallenge.lean)
- [Proof guide](WHAT_TO_READ.md)
- [Claim map](CLAIM_MAP.tsv)

## How to verify

Install Lean with [elan](https://github.com/leanprover/elan), Python 3, and Bash. The toolchain and manifest pin Lean and Mathlib to `v4.37.1`. From this folder run

```sh
bash scripts/check.sh
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

The first command checks the frozen statement checksums, scans all Lean files for prohibited constructs, builds the library, and confirms that the verified axiom report matches `CLAIM_MAP.tsv`, ending with `PASS Build, source scan and mapped declaration audit.` The second prints the theorem types and kernel axiom dependencies for the four compared main theorem declarations. The third compares the four main theorem proofs in [RegistrySolution.lean](RegistrySolution.lean) against the four intentionally open statements in [RegistryChallenge.lean](RegistryChallenge.lean) via [comparator.json](comparator.json), ending with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. Available under [CC BY-NC-SA 4.0](../LICENSE); see [NOTICE](../NOTICE).
