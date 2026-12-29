# Reading the formalization

Theorem numbers refer to version 1 of *All Cube Sections Within 15 Degrees of Every Coordinate Axis Satisfy Hadwiger's (1957) Illumination Conjecture*, dated December 29, 2026 (Zenodo DOI `10.5281/zenodo.25739973`).

Start with [the top-level statements](CubeSectionIllumination/Paper/Statements.lean) and [the core definitions](CubeSectionIllumination/Defs.lean). In this registry package, [RegistryChallenge.lean](RegistryChallenge.lean) restates the core definitions and leaves the proof bodies of five compared statements (`theorem_1_1`, `proposition_1_4` grouped with `theorem_1_1`, `theorem_1_2`, `theorem_1_3_general`, and `theorem_1_3_det`) open (`sorry`) for verification with `lake comparator`. The file [RegistrySolution.lean](RegistrySolution.lean) imports the complete proofs. Four companion results—the short sufficient-condition helper (`proposition_1_4_sufficient`), the parallelotope sharpness estimates (`proposition_1_5_lower`, `proposition_1_5_equality`), and the codimension-two separation example (`proposition_6_1`)—remain proved unconditionally in the accompanying library (`CubeSectionIllumination/Paper/Statements.lean`) outside this five-statement registry comparison set.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Scope and axioms

All five compared statements—Theorems 1.1, 1.2, and 1.3 (equations (1.4) and (1.5)), together with Proposition 1.4's main inner-ball sharpening (`proposition_1_4`, improving `13/50` to `3/10` under the explicit inner-ball condition `euclidClosedBall c (sqrt(r) * delta) subset interior (zonotope W)`)—as well as the four companion declarations (`proposition_1_4_sufficient`, `proposition_1_5_lower`, `proposition_1_5_equality`, `proposition_6_1`) in the library are proved unconditionally from Mathlib using only Lean's three standard axioms. There are no custom Lean axioms, no assumed external literature results, and no external computer checks.

## Definitions and absence of silent defaults

All definitions used by the compared statements live in [CubeSectionIllumination/Defs.lean](CubeSectionIllumination/Defs.lean), in the same order as in [RegistryChallenge.lean](RegistryChallenge.lean):

- **Affine dimension and illumination (`affineDim`, `IlluminatesBy`, `Illuminates`, `illuminationNumber`):** Every compared statement invoking `illuminationNumber` operates in `Fin n -> ℝ` (finite-dimensional) using Mathlib's `intrinsicInterior ℝ K` and `intrinsicFrontier ℝ K`. Under `1 <= r < n`, `W * W^T = 1`, and `(cubeSection W c ∩ openSignedCube n).Nonempty`, `Basic.lean` proves that `K = cubeSection W c` is a compact convex polytope of affine dimension `n - r >= 1` with nonempty relative interior and relative frontier, illuminated by finitely many directions.
- **Euclidean norms, closed balls, zonotopes, and `maxColNorm` (`euclidNorm`, `euclidClosedBall`, `zonotope`, `maxColNorm`):** `Basic.lean` proves `euclidNorm_eq_toLp_norm` (agreement with Mathlib's `EuclideanSpace` norm) and two compiled matrix witnesses (`witness_parallelotope_r1_n2` and `witness_theorem_1_1_regime`). In `proposition_1_4`, `euclidClosedBall c (sqrt(r) * maxColNorm W)` is the closed Euclidean ball of radius `sqrt(r) * delta` around `c`, and `zonotope W` is the image of `[-1, 1]^n` under `W`, with interior in `Fin r -> ℝ`.
- **Weighted covariance, inverse square root, and spectral rounding costs (`weightedCovMatrix`, `posDefInvSqrt`, `lambdaF`, `embPrefix`, `orderedBasisCost`, `nestedRoundingCost`):** In `theorem_1_3_general` and `theorem_1_3_det`, `l = r - t >= 1`, `V * V^T = I_l`, and `theta_j > 0` for all `j`, so `Q = weightedCovMatrix V theta` is strictly positive definite (`Q.PosDef` holds, avoiding the `else 0` branch of `posDefInvSqrt`, with `Q.det > 0`). Thus `R = Q^(-1/2) V` has full rank `l`, the index set of ordered bases in `nestedRoundingCost` is nonempty and finite, every `embPrefix j i` is nonempty (avoiding `lambdaF`'s `else 0` branch), and `gamma_j > 0` makes the Rayleigh denominator strictly positive.
- **Gaussian expectations and real powers (`stdGaussExpect`, `czConst`, `masterDetBound`):** `Basic.lean` proves `stdGaussExpect_eq_gaussianReal` (agreement with Mathlib's `gaussianReal 0 1` measure for any `f : ℝ → ℝ`). `stdGaussExpect` itself accepts general functions `f : ℝ → ℝ`; in the compared cosine-moment hypotheses (`theorem_1_3_general` and `theorem_1_3_det`), `0 < a_j` and `0 < theta_j` guard the integrand `|cos(sqrt(a_j / theta_j) * g)|^(1 / a_j)`, which is continuous and takes values in `[0, 1]` (since `1 / a_j > 0`) against the standard Gaussian density. With `0 < z <= 1/3`, `q = z^2` lies in `(0, 1/9]` and `czConst z` lies in `(1/2, 1]`, and products filtered by `0 < a_j` and `0 < b_j` guard all denominators and exponents.
- **Natural subtraction:** `n - r` and `r - t` are guarded by `r < n` and `t < r`.

## Proof architecture

| Module | Role |
| --- | --- |
| `CubeSectionIllumination/Defs.lean` | Core definitions referenced by the compared statements. |
| `CubeSectionIllumination/Basic.lean` | Relative interior/frontier, affine invariance, cube-section polytope geometry, vertex sufficiency, `I(cube) = 2^d`, agreement theorems (`euclidNorm`, `stdGaussExpect`), and two compiled matrix witnesses (`witness_parallelotope_r1_n2`, `witness_theorem_1_1_regime`). |
| `CubeSectionIllumination/CauchyBinet.lean` | Cauchy–Binet formula (portions adapted from `physlib`, Apache-2.0, via `AmoebaRonkin`), rank-one determinant identity `det(I - v v^T) = 1 - norm(v)^2`, and projected determinantal basis sampling weights (`detSamplingPMF`, summing to `1` under `V * V^T = 1` with marginals `b_j = a_j`). |
| `CubeSectionIllumination/Parallelotope.lean` | Proof of Proposition 1.5 (companion library results). |
| `CubeSectionIllumination/MartingaleRounding.lean` | Deterministic affine-potential proof of the weighted rounding bound (Lemma 2.1), `M <= M_ind`, and continuity of the permutation-maximum rounding cost (equal to `M` when `R` has rank `l`) in full-row-rank `R` for fixed positive weights. |
| `CubeSectionIllumination/ZonotopeRepair.lean` | `k`-flip zonotope-face repair using the predicate `IsExposedOnFlat W L b` in place of the minimal zonotope face (Lemma 3.1), bound of at most `ν(m, k)` exposed sign patterns for each fixed flat `L`, and vertex illumination from repaired sign words. |
| `CubeSectionIllumination/GaussianProduct.lean` | Monotone-transport proof of the geometric Gaussian product inequality (Lemma 3.2; the manuscript proves it via heat flow). |
| `CubeSectionIllumination/CosineMoments.lean` | Gaussian cosine moment bounds via Jacobi theta series (Lemma 4.1, equations (4.3) and (4.4)) and Proposition 1.4's sufficient ball condition (companion library helper). |
| `CubeSectionIllumination/CountingBound.lean` | Fourier counting per flat, disjoint basis/complement flat reconstruction, and proofs of Theorem 1.3 equations (1.4) and (1.5). |
| `CubeSectionIllumination/RegimesAndExample.lean` | Parameter substitutions and proofs of Theorems 1.1 and 1.2 and Proposition 1.4's main claim (`proposition_1_4_proof`), plus companion library Proposition 6.1. |
| `CubeSectionIllumination/Paper/Statements.lean` | Top-level module exposing all nine theorems unconditionally. |

## Third-party attribution

Portions of `CubeSectionIllumination/CauchyBinet.lean` (`cauchyBinet`) are adapted from `physlib` (`QuantumInfo/ForMathlib/Majorization.lean`, Apache-2.0) via `AmoebaRonkin`; see `../NOTICE`.

## Verification

From the `lean/` directory:

- `bash scripts/check.sh` verifies frozen statement checksums, scans all Lean files for prohibited constructs (allowing `sorry` only in `RegistryChallenge.lean`), builds the library, and checks `AUDIT.md` against Lean's `#print axioms` output for all five declarations in `CLAIM_MAP.tsv`.
- `lake env lean PrintAxioms.lean` prints the types and kernel axiom dependencies of the five compared declarations.
- `lake --no-cache comparator` verifies that the five proved statements in `RegistrySolution` match the five open statements in `RegistryChallenge` (via `comparator.json`) using only Lean's three standard axioms.
- Independent proof-term checking can additionally be run with `nanoda` and `con-ron` via `lake --no-cache comparator`.
