# Reading the formalization

Theorem numbers refer to version 1 of *All Cube Sections Within 15 Degrees of Every Coordinate Axis Satisfy Hadwiger's (1957) Illumination Conjecture*, dated December 29, 2026 (Zenodo DOI `10.5281/zenodo.25739973`).

Start with [the top-level statements](CubeSectionIllumination/Paper/Statements.lean) and [the core definitions](CubeSectionIllumination/Defs.lean). In this registry package, [RegistryChallenge.lean](RegistryChallenge.lean) restates the core definitions and leaves the proof bodies of the four main theorem statements (`theorem_1_1`, `theorem_1_2`, `theorem_1_3_general`, `theorem_1_3_det`) open (`sorry`) for verification with `lake comparator`. The file [RegistrySolution.lean](RegistrySolution.lean) imports the complete proofs. Propositions 1.4, 1.5, and 6.1 remain proved unconditionally in the accompanying library (`CubeSectionIllumination/Paper/Statements.lean`) outside this four-statement registry comparison set.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Scope and axioms

All four compared main theorem statements—Theorems 1.1, 1.2, and 1.3 (equations (1.4) and (1.5))—as well as Propositions 1.4, 1.5, and 6.1 in the library are proved unconditionally from Mathlib using only Lean's three standard axioms. There are no custom Lean axioms, no assumed external literature results, and no external computer checks.

## Definitions and absence of silent defaults

All definitions used by the compared theorems live in [CubeSectionIllumination/Defs.lean](CubeSectionIllumination/Defs.lean), in the same order as in [RegistryChallenge.lean](RegistryChallenge.lean):

- **Affine dimension and illumination (`affineDim`, `IlluminatesBy`, `Illuminates`, `illuminationNumber`):** Every compared statement invoking `illuminationNumber` operates in `Fin n -> ℝ` (finite-dimensional) using Mathlib's `intrinsicInterior ℝ K` and `intrinsicFrontier ℝ K`. Under `1 <= r < n`, `W * W^T = 1`, and `(cubeSection W c ∩ openSignedCube n).Nonempty`, `Basic.lean` proves that `K = cubeSection W c` is a compact convex polytope of affine dimension `n - r >= 1` with nonempty relative interior and relative frontier, illuminated by finitely many directions.
- **Euclidean norms and `maxColNorm`:** `Basic.lean` proves `euclidNorm_eq_toLp_norm` (agreement with Mathlib's `EuclideanSpace` norm) and compiled non-vacuous witnesses.
- **Weighted covariance, inverse square root, and spectral rounding costs (`weightedCovMatrix`, `posDefInvSqrt`, `lambdaF`, `embPrefix`, `orderedBasisCost`, `nestedRoundingCost`):** In `theorem_1_3_general` and `theorem_1_3_det`, `l = r - t >= 1`, `V * V^T = I_l`, and `theta_j > 0` for all `j`, so `Q = weightedCovMatrix V theta` is strictly positive definite (`Q.PosDef` holds, avoiding the `else 0` branch of `posDefInvSqrt`, with `Q.det > 0`). Thus `R = Q^(-1/2) V` has full rank `l`, the index set of ordered bases in `nestedRoundingCost` is nonempty and finite, every `embPrefix j i` is nonempty (avoiding `lambdaF`'s `else 0` branch), and `gamma_j > 0` makes the Rayleigh denominator strictly positive.
- **Gaussian expectations and real powers (`stdGaussExpect`, `czConst`, `masterDetBound`):** `Basic.lean` proves `stdGaussExpect_eq_gaussianReal` (agreement with Mathlib's `gaussianReal 0 1` measure). Wherever `stdGaussExpect` appears, `0 < a_j` and `0 < theta_j` guard the integrand, which is continuous and bounded in `[0, 1]` against the standard Gaussian density. With `0 < z <= 1/3`, `q = z^2` lies in `(0, 1/9]` and `czConst z` lies in `(1/2, 1]`, and products filtered by `0 < a_j` and `0 < b_j` guard all denominators and exponents.
- **Natural subtraction:** `n - r` and `r - t` are guarded by `r < n` and `t < r`.

## Proof architecture

| Module | Role |
| --- | --- |
| `CubeSectionIllumination/Defs.lean` | Core definitions referenced by the compared theorems. |
| `CubeSectionIllumination/Basic.lean` | Relative interior/frontier, affine invariance, cube-section polytope geometry, vertex sufficiency, `I(cube) = 2^d`, agreement theorems, and compiled witnesses. |
| `CubeSectionIllumination/CauchyBinet.lean` | Cauchy–Binet formula (portions adapted from `physlib`, Apache-2.0, via `AmoebaRonkin`), rank-one determinant identity `det(I - v v^T) = 1 - norm(v)^2`, and projected determinantal basis sampling PMF (`b_j = a_j`). |
| `CubeSectionIllumination/Parallelotope.lean` | Proof of Proposition 1.5 (library theorem). |
| `CubeSectionIllumination/MartingaleRounding.lean` | Deterministic affine-potential proof of the weighted rounding bound (Lemma 2.1), `M <= M_ind`, and continuity of `M` in full-row-rank `R` for fixed positive weights. |
| `CubeSectionIllumination/ZonotopeRepair.lean` | `k`-flip zonotope-face repair (Lemma 3.1), bound of at most `ν(m, k)` exposed sign patterns for each fixed flat `L`, and vertex illumination from repaired sign words. |
| `CubeSectionIllumination/GaussianProduct.lean` | Monotone-transport proof of the geometric Gaussian product inequality (Lemma 3.2; the manuscript proves it via heat flow). |
| `CubeSectionIllumination/CosineMoments.lean` | Gaussian cosine moment bounds via Jacobi theta series (Lemma 4.1, equations (4.3) and (4.4)) and Proposition 1.4's sufficient ball condition. |
| `CubeSectionIllumination/CountingBound.lean` | Fourier counting per flat, disjoint basis/complement flat reconstruction, and proofs of Theorem 1.3 equations (1.4) and (1.5). |
| `CubeSectionIllumination/RegimesAndExample.lean` | Parameter substitutions and proofs of Theorems 1.1 and 1.2, plus library Propositions 1.4 and 6.1. |
| `CubeSectionIllumination/Paper/Statements.lean` | Top-level module exposing all nine theorems unconditionally. |

## Third-party attribution

Portions of `CubeSectionIllumination/CauchyBinet.lean` (`cauchyBinet`) are adapted from `physlib` (`QuantumInfo/ForMathlib/Majorization.lean`, Apache-2.0) via `AmoebaRonkin`; see `../NOTICE`.

## Verification

From the `lean/` directory:

- `bash scripts/check.sh` verifies frozen statement checksums, scans all Lean files for prohibited constructs (allowing `sorry` only in `RegistryChallenge.lean`), builds the library, and checks `AUDIT.md` against Lean's `#print axioms` output for all four declarations in `CLAIM_MAP.tsv`.
- `lake env lean PrintAxioms.lean` prints the types and kernel axiom dependencies of the four compared main theorem declarations.
- `lake --no-cache comparator` verifies that the four main theorem proofs in `RegistrySolution` match the four open statements in `RegistryChallenge` (via `comparator.json`) using only Lean's three standard axioms.
- Independent proof-term checking can additionally be run with `nanoda` and `con-ron` via `lake --no-cache comparator`.
