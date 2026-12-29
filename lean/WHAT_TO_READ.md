# Reading the formalization

Theorem numbers refer to version 1 of *All Cube Sections Within 15 Degrees of Every Coordinate Axis Satisfy Hadwiger's (1957) Illumination Conjecture*, dated December 29, 2026 (Zenodo DOI `10.5281/zenodo.25739973`).

Start with [the top-level statements](CubeSectionIllumination/Paper/Statements.lean) and [the core definitions](CubeSectionIllumination/Defs.lean). The file [RegistryChallenge.lean](RegistryChallenge.lean) restates the definitions used by the nine comparison statements and leaves their proof bodies open (`sorry`) for verification with `lake comparator`. The file [RegistrySolution.lean](RegistrySolution.lean) imports the complete proofs.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Scope and axioms

All nine comparison statements—covering Theorems 1.1, 1.2, and 1.3 (equations (1.4) and (1.5)), and Propositions 1.4 (both the inner-ball illumination claim and its sufficient condition), 1.5 (both the `1 / sqrt(2)` lower bound and the equality family), and 6.1—are proved unconditionally from Mathlib using only Lean's three standard axioms. There are no custom Lean axioms, no assumed external literature results, and no external computer checks.

## Definitions and absence of silent defaults

All definitions used by the nine comparison statements live in [CubeSectionIllumination/Defs.lean](CubeSectionIllumination/Defs.lean), in the same order as in [RegistryChallenge.lean](RegistryChallenge.lean):

- **Affine dimension and illumination (`affineDim`, `IlluminatesBy`, `Illuminates`, `illuminationNumber`):** Every compared statement invoking `illuminationNumber` works in `Fin n -> ℝ` (finite-dimensional) using Mathlib's `intrinsicInterior ℝ K` and `intrinsicFrontier ℝ K`. Every theorem invoking `illuminationNumber (cubeSection W c)` assumes or establishes `1 <= r < n` (or `r = 2, n = 213`, or `1 <= r` with `n = 2r + m`), `W * W^T = 1`, and `(cubeSection W c ∩ openSignedCube n).Nonempty`. As proved in `Basic.lean`, this forces `K = cubeSection W c` to be a compact convex polytope of affine dimension `n - r >= 1` with nonempty relative interior and nonempty relative boundary, illuminated by finitely many directions, so `illuminationNumber` never hits its empty-frontier branch or `sInf ∅ = 0`.
- **Euclidean norms and `maxColNorm`:** `Basic.lean` proves `euclidNorm_eq_toLp_norm` (agreement with Mathlib's `EuclideanSpace` norm) and two compiled matrix witnesses (`witness_parallelotope_r1_n2` and `witness_theorem_1_1_regime`). Under `1 <= r < n` and `W * W^T = 1`, `sum_j norm(w_j)^2 = r >= 1`, so `maxColNorm W > 0` and `1 / maxColNorm W` in `proposition_1_4_sufficient` never divides by zero.
- **Weighted covariance, inverse square root, and spectral rounding costs (`weightedCovMatrix`, `posDefInvSqrt`, `lambdaF`, `embPrefix`, `orderedBasisCost`, `nestedRoundingCost`, `indepRoundingCost`):** In `theorem_1_3_general`, `theorem_1_3_det`, and `proposition_6_1`, `l = r - t >= 1` (or `l = 2`), `V * V^T = I_l`, and `theta_j > 0` for all `j`, so `Q = weightedCovMatrix V theta` is strictly positive definite (`Q.PosDef` holds, avoiding the `else 0` branch of `posDefInvSqrt`, with `Q.det > 0`). Thus `R = Q^(-1/2) V` has full rank `l`, the index sets in `nestedRoundingCost` and `indepRoundingCost` are nonempty and finite, every `embPrefix j i` is nonempty (avoiding `lambdaF`'s `else 0` branch), and `gamma_j > 0` makes the Rayleigh denominator strictly positive.
- **Gaussian expectations and real powers (`stdGaussExpect`, `czConst`, `masterDetBound`):** `Basic.lean` proves `stdGaussExpect_eq_gaussianReal` (agreement with Mathlib's `gaussianReal 0 1` probability measure for any `f : ℝ → ℝ`). `stdGaussExpect` itself accepts general functions `f : ℝ → ℝ`; in the compared cosine-moment hypotheses (`theorem_1_3_general`, `theorem_1_3_det`, and `proposition_6_1`), `0 < a_j` and `0 < theta_j` guard the integrand `|cos(sqrt(a_j / theta_j) * g)|^(1 / a_j)`, which is continuous and takes values in `[0, 1]` (since `1 / a_j > 0`) against the standard Gaussian density. With `0 < z <= 1/3`, `q = z^2` lies in `(0, 1/9]` and `czConst z = (1 + z)/(2(1 - z))` lies in `(1/2, 1]`, and products filtered by `0 < a_j` and `0 < b_j` guard all denominators and exponents.
- **Natural subtraction and index casts:** `n - r` and `r - t` are guarded by `r < n` and `t < r`; all index bounds in `proposition_1_5_equality` and `proposition_6_1` use explicit `Nat` proof terms rather than tactics.

## Proof architecture

| Module | Role |
| --- | --- |
| `CubeSectionIllumination/Defs.lean` | All core definitions referenced by the compared theorems. |
| `CubeSectionIllumination/Basic.lean` | Relative interior/frontier, affine invariance, cube-section polytope geometry, vertex sufficiency, `I(cube) = 2^d`, agreement theorems (`euclidNorm`, `stdGaussExpect`), and two compiled matrix witnesses (`witness_parallelotope_r1_n2`, `witness_theorem_1_1_regime`). |
| `CubeSectionIllumination/CauchyBinet.lean` | Cauchy–Binet formula (portions adapted from `physlib`, Apache-2.0, via `AmoebaRonkin`), rank-one determinant identity `det(I - v v^T) = 1 - norm(v)^2`, and projected determinantal basis sampling weights (`detSamplingPMF`, summing to `1` under `V * V^T = 1` with marginals `b_j = a_j`). |
| `CubeSectionIllumination/Parallelotope.lean` | Proof of Proposition 1.5 (`proposition_1_5_lower_proof`, `proposition_1_5_equality_proof`). |
| `CubeSectionIllumination/MartingaleRounding.lean` | Deterministic affine-potential proof of the weighted rounding bound (Lemma 2.1), `M <= M_ind`, and continuity of the permutation-maximum rounding cost (equal to `M` when `R` has rank `l`) in full-row-rank `R` for fixed positive weights. |
| `CubeSectionIllumination/ZonotopeRepair.lean` | `k`-flip zonotope-face repair using the predicate `IsExposedOnFlat W L b` in place of the minimal zonotope face (Lemma 3.1), bound of at most `ν(m, k)` exposed sign patterns for each fixed flat `L`, and vertex illumination from repaired sign words. |
| `CubeSectionIllumination/GaussianProduct.lean` | Monotone-transport proof of the geometric Gaussian product inequality (Lemma 3.2; the manuscript proves it via heat flow). |
| `CubeSectionIllumination/CosineMoments.lean` | Gaussian cosine moment bounds via Jacobi theta series (Lemma 4.1, equations (4.3) and (4.4)) and Proposition 1.4's sufficient ball condition (`proposition_1_4_sufficient_proof`). |
| `CubeSectionIllumination/CountingBound.lean` | Fourier counting per flat, disjoint basis/complement flat reconstruction, and proofs of Theorem 1.3 equations (1.4) and (1.5) (`theorem_1_3_general_proof`, `theorem_1_3_det_proof`). |
| `CubeSectionIllumination/RegimesAndExample.lean` | Explicit parameter substitutions and numerical certificates for Theorems 1.1 and 1.2, Proposition 1.4 (`proposition_1_4_proof`), and Proposition 6.1 (`proposition_6_1_proof`). |
| `CubeSectionIllumination/Paper/Statements.lean` | Top-level module exposing all nine compared theorems unconditionally. |

## Third-party attribution

Portions of `CubeSectionIllumination/CauchyBinet.lean` (`cauchyBinet`) are adapted from `physlib` (`QuantumInfo/ForMathlib/Majorization.lean`, Apache-2.0) via `AmoebaRonkin`; see `../NOTICE` and `../LICENSE`.

## Verification

From the `lean/` directory:

- `bash scripts/check.sh` verifies frozen statement checksums, scans all Lean files for prohibited constructs (allowing `sorry` only in `RegistryChallenge.lean`), builds the library, and checks `AUDIT.md` against Lean's `#print axioms` output for all nine declarations in `CLAIM_MAP.tsv`.
- `lake env lean PrintAxioms.lean` prints the types and kernel axiom dependencies of all nine declarations.
- `lake --no-cache comparator` verifies that the nine proved theorems in `RegistrySolution` match the nine open statements in `RegistryChallenge` (via `comparator.json`) using only Lean's three standard axioms.
- Independent proof-term checking can additionally be run with `nanoda` via `lake --no-cache comparator`.
