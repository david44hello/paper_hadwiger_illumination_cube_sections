<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs build with Lean's own kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the nine compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_cube_sections/
<!-- LIVE-LINKS-END -->

# All Cube Sections Within 15 Degrees of Every Coordinate Axis Satisfy Hadwiger's (1957) Illumination Conjecture

Theorem numbers as in version 1 of the paper.

The paper is dated December 29, 2026 (Zenodo DOI `10.5281/zenodo.25739973`; concept DOI `10.5281/zenodo.25739972`). The [front page](../README.md) identifies the paper and licensing terms.

All three main theorems and all three propositions of the paper—Theorems 1.1, 1.2, and 1.3 (equations (1.4) and (1.5)), and Propositions 1.4 (main claim and sufficient ball condition), 1.5 (lower bound and equality family), and 6.1—are proved unconditionally in nine comparison statements using only Lean's three standard axioms. (Lean states the Theorem 1.1 condition as `max_j norm(w_j) <= 13/50`; the translation to 15 degrees is in the paper only.) No step of the paper's own argument is assumed, no external literature result is assumed, no custom Lean axiom is declared, and no external computer check is used.

| Statement | Conclusion in Lean | Assumptions |
| --- | --- | --- |
| Theorem 1.1 (`theorem_1_1`) | `I(K) < 2^(n - r)`. | `1 <= r < n`, `W in R^(r x n)` with `W W^T = I_r`, `K = {x in [-1, 1]^n : W x = c}` meeting `(-1, 1)^n`, and maximum Euclidean column norm `max_j norm(w_j) <= 13/50`. |
| Theorem 1.2 (`theorem_1_2`) | `I(K) < 2^(n - r)`. | `1 <= r < n`, `W in R^(r x n)` with `W W^T = I_r`, `K = {x in [-1, 1]^n : W x = c}` meeting `(-1, 1)^n` (the `13/50` bound is not assumed), orthogonal projection `P in R^(r x r)` of rank `r - t` (`0 <= t < r`), and Euclidean `delta = max_j norm(P w_j)` satisfying `(t <= r/9, delta <= 1/6)`, `(t <= r/5, delta <= 1/8)`, or `(t <= r/3, delta <= 1/17)`. |
| Theorem 1.3, equation (1.4) (`theorem_1_3_general`) | Anisotropic spectral counting bound (1.4) on `I(K) / 2^n`. | `1 <= r < n`, `W in R^(r x n)` with `W W^T = I_r`, `K` meeting `(-1, 1)^n` (with no additional regime restriction on `t` or the column lengths; retaining `0 <= t < r`), `l = r - t >= 1`, `U in R^(l x r)` with `U U^T = I_l` and `U^T U = P`, positive weights `theta_j, gamma_j > 0`, `0 < z <= 1/3`, probability distribution `mu` supported on `l`-subsets `F` with `rank W_F = l`, squared Euclidean norms `a_j = norm(P w_j)^2`, and upper bounds `B_j >= E[abs(cos(sqrt(a_j/theta_j) G))^(1/a_j)]` when `a_j > 0` (`B_j = 1` when `a_j = 0`). |
| Theorem 1.3, equation (1.5) (`theorem_1_3_det`) | `I(K) / 2^n <= masterDetBound V theta B t z (nestedRoundingCost R gamma)`. | Same hypotheses as equation (1.4) without an external distribution `mu` (discharged via projected determinantal basis sampling with `b_j = a_j`). |
| Proposition 1.4, main claim (`proposition_1_4`) | `I(K) < 2^(n - r)`. | `1 <= r < n`, `W in R^(r x n)` with `W W^T = I_r`, `K` meeting `(-1, 1)^n`, Euclidean `delta = max_j norm(w_j) <= 3/10`, and `euclidClosedBall c (sqrt(r) * delta) subset interior (zonotope W)`. |
| Proposition 1.4, sufficient condition (`proposition_1_4_sufficient`) | `euclidClosedBall c (sqrt(r) * delta) subset interior (zonotope W)`. | `1 <= r < n`, `W W^T = I_r`, and Euclidean `norm(c) + sqrt(r) * delta < 1 / delta` (where `delta = max_j norm(w_j)`). |
| Proposition 1.5, lower bound (`proposition_1_5_lower`) | `1 / sqrt(2) <= maxColNorm W` (Euclidean norm). | `1 <= r < n`, `W W^T = I_r`, `K` meeting `(-1, 1)^n`, and `IsParallelotope (cubeSection W c)`. |
| Proposition 1.5, equality family (`proposition_1_5_equality`) | Existence of orthonormal-row `W` for `x_{2i-1} + x_{2i} = 0` (`1 <= i <= r`, `n = 2r + m`) whose zero section meets `(-1, 1)^n`, has Euclidean `maxColNorm W = 1 / sqrt(2)`, is a parallelotope of affine dimension `r + m`, and satisfies `I(K) = 2^(r + m)`. | `r >= 1`, `m >= 0`. |
| Proposition 6.1 (`proposition_6_1`) | Arbitrarily small orthonormal-row perturbations `W` of `exampleW0` (`r = 2, n = 213`) with linearly independent first two columns exist; for all sufficiently small such `W` and admissible shifts `c`, `B_j = 3/10` is valid, equation (1.5) with `M` is `< 1/4` (proving `I(K) < 2^211`), and equation (1.5) with `M_ind` is `> 1/4`. | Fixed parameters `r = 2`, `n = 213`, `gamma_j = 1`, `theta_j = (3/10)^2`, `z = 1/15`, `B_j = 3/10`. |

- [Core definitions](CubeSectionIllumination/Defs.lean)
- [Top-level theorem statements](CubeSectionIllumination/Paper/Statements.lean)
- [Comparison statements](RegistryChallenge.lean)
- [Proof guide](WHAT_TO_READ.md)
- [Claim map](CLAIM_MAP.tsv)

## How to verify

Install Lean with [elan](https://github.com/leanprover/elan), Python 3, and Bash. The toolchain and manifest pin Lean and Mathlib to `v4.37.1`. From this folder run

```sh
bash scripts/check.sh
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

The first command checks the frozen statement checksums, scans all Lean files for prohibited constructs, builds the library, and confirms that the verified axiom report matches `CLAIM_MAP.tsv`, ending with `PASS Build, source scan and mapped declaration audit.` The second prints the theorem types and kernel axiom dependencies for all nine declarations. The third compares the nine proved theorems in [RegistrySolution.lean](RegistrySolution.lean) against the nine intentionally open statements in [RegistryChallenge.lean](RegistryChallenge.lean) via [comparator.json](comparator.json), ending with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
