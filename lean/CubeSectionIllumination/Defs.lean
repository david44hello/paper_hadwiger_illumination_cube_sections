-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for Hadwiger Illumination of Cube Sections

All definitions referenced in the paper's main theorems and propositions live in this file:
- Affine dimension, relative-hull illumination (`IlluminatesBy`, `Illuminates`), and
  Hadwiger illumination number `illuminationNumber`,
- Signed cubes `signedCube`, open signed cubes `openSignedCube`, affine cube sections
  `cubeSection W c`, parallelotopes `IsParallelotope`, and zonotopes `zonotope W`,
- Euclidean norms `euclidNormSq`, `euclidNorm`, closed Euclidean balls `euclidClosedBall`,
  matrix columns `col`, maximum column norm `maxColNorm`, and orthogonal projections `IsOrthProj`,
- Anisotropic covariance matrix `weightedCovMatrix`, inverse square root `posDefInvSqrt`,
  Rayleigh quotient `lambdaF`, nested rounding cost `nestedRoundingCost`, and independent-set
  rounding bound `indepRoundingCost`,
- Standard Gaussian expectations `stdGaussExpect`, `stdGaussExpectVec`, theta series `thetaSum`,
  and the unified determinantal counting bound `masterDetBound`.
-/

open scoped BigOperators Matrix Classical

@[expose] public section

namespace CubeSectionIllumination

section Illumination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine dimension of a set `K ⊆ E`: the `ℝ`-dimension of its direction space
`vectorSpan ℝ K`. -/
noncomputable def affineDim (K : Set E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ K)

/-- A nonzero direction `v` parallel to the affine hull of `K` illuminates a point `x`
if `x + ε • v` lies in the relative interior `intrinsicInterior ℝ K` for some `ε > 0`.
Membership of `x` in `K` is a precondition on the caller (enforced by `Illuminates` on
closed sets via `intrinsicFrontier ℝ K`). -/
def IlluminatesBy (K : Set E) (v x : E) : Prop :=
  v ≠ 0 ∧ v ∈ vectorSpan ℝ K ∧ ∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ intrinsicInterior ℝ K

/-- A set of directions `V` illuminates `K` if every point of the relative boundary
`intrinsicFrontier ℝ K` is illuminated by some direction `v ∈ V`. -/
def Illuminates (K : Set E) (V : Set E) : Prop :=
  ∀ x ∈ intrinsicFrontier ℝ K, ∃ v ∈ V, IlluminatesBy K v x

/-- The Hadwiger illumination number `I(K)` of `K`: the least cardinality of a finite
set of directions illuminating every point of the relative boundary `intrinsicFrontier ℝ K`
(`1` when the relative boundary is empty; returns `0` if the relative boundary is nonempty
and no finite illuminating set exists). -/
noncomputable def illuminationNumber (K : Set E) : ℕ :=
  if (intrinsicFrontier ℝ K).Nonempty then
    sInf {m : ℕ | ∃ V : Finset E, V.card ≤ m ∧ Illuminates K (V : Set E)}
  else 1

/-- A convex body (in its affine hull): convex, compact, and nonempty. -/
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ K.Nonempty

/-- The signed `n`-cube `[-1, 1]^n` in `Fin n → ℝ`. -/
def signedCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1}

/-- The open signed `n`-cube `(-1, 1)^n` in `Fin n → ℝ`. -/
def openSignedCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1}

/-- A `d`-dimensional parallelotope is an injective affine image of `[-1, 1]^d` where
`d = affineDim K`. -/
def IsParallelotope (K : Set E) : Prop :=
  ∃ e : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E,
    Function.Injective e ∧ e '' signedCube (affineDim K) = K

end Illumination

section CubeSections

/-- Affine section `K = {x ∈ [-1, 1]^n : W x = c}` of the signed `n`-cube. -/
def cubeSection {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ signedCube n | W *ᵥ x = c}

/-- Squared Euclidean norm `∑_i v_i^2` of a vector `v : Fin m → ℝ`. -/
def euclidNormSq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (v i) ^ 2

/-- Euclidean norm `‖v‖ = √(∑_i v_i^2)` of a vector `v : Fin m → ℝ`. -/
noncomputable def euclidNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Real.sqrt (euclidNormSq v)

/-- Closed Euclidean ball `{y : ‖y - c‖ ≤ ρ}` in `Fin r → ℝ`. -/
def euclidClosedBall {r : ℕ} (c : Fin r → ℝ) (ρ : ℝ) : Set (Fin r → ℝ) :=
  {y : Fin r → ℝ | euclidNorm (y - c) ≤ ρ}

/-- The `j`-th column `w_j` of a matrix `W : Matrix (Fin r) (Fin n) ℝ`. -/
def col {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (j : Fin n) : Fin r → ℝ :=
  fun i => W i j

/-- Maximum Euclidean column norm `max_j ‖w_j‖` of `W` (and `0` if `n = 0`). -/
noncomputable def maxColNorm {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).fold max (0 : ℝ) (fun j => euclidNorm (col W j))

/-- An orthogonal projection matrix `P ∈ ℝ^{r × r}` (`Pᵀ = P` and `P^2 = P`). -/
def IsOrthProj {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P

/-- The zonotope `Z = W[-1, 1]^n ⊆ ℝ^r`. -/
def zonotope {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) : Set (Fin r → ℝ) :=
  (fun x : Fin n → ℝ => W *ᵥ x) '' signedCube n

end CubeSections

section AnisotropicSpectral

/-- Weighted covariance matrix `Q = ∑_{j=1}^n θ_j v_j v_jᵀ ∈ ℝ^{l × l}`. -/
def weightedCovMatrix {l n : ℕ} (V : Matrix (Fin l) (Fin n) ℝ) (θ : Fin n → ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i₁ i₂ => ∑ j : Fin n, θ j * V i₁ j * V i₂ j

/-- Symmetric positive definite inverse square root `Q^{-1/2}` defined via spectral
decomposition when `Q` is positive definite (and `0` otherwise). -/
noncomputable def posDefInvSqrt {l : ℕ} (Q : Matrix (Fin l) (Fin l) ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  if hQ : Q.PosDef then
    (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) *
      Matrix.diagonal (fun i => (Real.sqrt (hQ.isHermitian.eigenvalues i))⁻¹) *
      star (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  else 0

/-- Least generalized Rayleigh quotient
`λ(F) = inf { ‖R u‖^2 / ∑_{j ∈ F} γ_j u_j^2 : u ≠ 0, supp(u) ⊆ F }`
for a nonempty subset `F ⊆ Fin n` (and `0` for `F = ∅`); intended for positive weights
`γ_j > 0`, where the infimum is attained on the weighted unit sphere. -/
noncomputable def lambdaF {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ) (γ : Fin n → ℝ)
    (F : Finset (Fin n)) : ℝ :=
  if F.Nonempty then
    sInf {q : ℝ | ∃ u : Fin n → ℝ, u ≠ 0 ∧ (∀ j, j ∉ F → u j = 0) ∧
      q = euclidNormSq (R *ᵥ u) / ∑ j ∈ F, γ j * (u j) ^ 2}
  else 0

/-- Prefix `{j_0, ..., j_i}` of an ordered `l`-tuple `j : Fin l ↪ Fin n`. -/
def embPrefix {l n : ℕ} (j : Fin l ↪ Fin n) (i : Fin l) : Finset (Fin n) :=
  (Finset.univ.filter (fun k : Fin l => k ≤ i)).image j

/-- Ordered-basis rounding sum `∑_{i=0}^{l-1} γ_{j_i} λ({j_0, ..., j_i})`. -/
noncomputable def orderedBasisCost {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ) (γ : Fin n → ℝ)
    (j : Fin l ↪ Fin n) : ℝ :=
  ∑ i : Fin l, γ (j i) * lambdaF R γ (embPrefix j i)

/-- Nested rounding cost `M = sup_{(j_1, ..., j_l)} ∑_{i=1}^l γ_{j_i} λ({j_1, ..., j_i})`
over all ordered bases of column indices of `R` (distinct `l`-tuples with `rank R_J = l`);
intended for full-row-rank `R` (`rank R = l`) and positive weights `γ_j > 0`, where the
index set is nonempty and finite so `sSup` is a maximum. -/
noncomputable def nestedRoundingCost {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (γ : Fin n → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ j : Fin l ↪ Fin n,
    (R.submatrix id j).rank = l ∧ s = orderedBasisCost R γ j}

/-- Independent-set rounding bound `M_ind = max { ∑_{j ∈ F} ‖R_j‖^2 : rank R_F = |F| }`. -/
noncomputable def indepRoundingCost {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ) : ℝ :=
  sSup {s : ℝ | ∃ F : Finset (Fin n),
    (R.submatrix id (fun x : F => x.1)).rank = F.card ∧
    s = ∑ j ∈ F, euclidNormSq (col R j)}

/-- Standard 1D Gaussian expectation `E[f(G)]` for `G ~ N(0, 1)` (defined as the Bochner
integral against the standard Gaussian density; equals `0` if not integrable). -/
noncomputable def stdGaussExpect (f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2) * f x

/-- Standard `l`-dimensional Gaussian expectation `E[f(G_l)]` for `G_l ~ N(0, I_l)` (defined
as the Bochner integral against the `l`-dimensional standard Gaussian density; equals `0`
if not integrable). -/
noncomputable def stdGaussExpectVec (l : ℕ) (f : (Fin l → ℝ) → ℝ) : ℝ :=
  ∫ x : Fin l → ℝ,
    ((1 / Real.sqrt (2 * Real.pi)) ^ l * Real.exp (-(euclidNormSq x) / 2)) * f x

/-- Jacobi theta sum `Θ(u) = ∑_{k ∈ ℤ} exp(-u k^2)` (convergent for `u > 0`; `tsum` returns
`0` if not summable). -/
noncomputable def thetaSum (u : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-u * ((k : ℝ) ^ 2))

/-- Repair-tradeoff constant `C_z = (1 + z) / (2 * (1 - z))`. -/
noncomputable def czConst (z : ℝ) : ℝ :=
  (1 + z) / (2 * (1 - z))

/-- Right-hand side of Theorem 1.3 equation (1.5) (`master-det`) evaluated at a rounding cost
parameter `Mval` (used with `Mval = nestedRoundingCost R γ` in Theorem 1.3 and compared
against `Mval = indepRoundingCost R` in Proposition 6.1). -/
noncomputable def masterDetBound {l n : ℕ} (V : Matrix (Fin l) (Fin n) ℝ)
    (θ B : Fin n → ℝ) (t : ℕ) (z Mval : ℝ) : ℝ :=
  let q := z ^ 2
  let Cz := czConst z
  let Q := weightedCovMatrix V θ
  Real.exp (Mval / 2) * (q ^ t)⁻¹ * Real.sqrt Q.det *
    ∏ j ∈ Finset.univ.filter (fun j : Fin n => 0 < euclidNormSq (col V j)),
      let aj := euclidNormSq (col V j)
      let Dj := (1 - q) * Cz ^ (1 / aj) / q
      ((B j + Dj) / Real.sqrt (θ j)) ^ aj

/-- Unperturbed codimension-two matrix `W_0 ∈ ℝ^{2 × 213}` from Proposition 6.1:
its first 13 columns are `(1/√13, 0)ᵀ` and its remaining 200 columns are `(0, 1/√200)ᵀ`. -/
noncomputable def exampleW0 : Matrix (Fin 2) (Fin 213) ℝ :=
  Matrix.of fun i j =>
    if j.1 < 13 then
      if i = 0 then 1 / Real.sqrt 13 else 0
    else
      if i = 1 then 1 / Real.sqrt 200 else 0

end AnisotropicSpectral

end CubeSectionIllumination
