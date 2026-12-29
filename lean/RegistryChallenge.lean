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
# Comparison Statements for Hadwiger Illumination of Cube Sections

Self-contained definitions and intentionally open theorem statements
for Comparator verification of *All Cube Sections Within 15 Degrees of Every Coordinate Axis
Satisfy Hadwiger's (1957) Illumination Conjecture* (version 1, December 29, 2026).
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

namespace Paper

/-- **Theorem 1.1 (Uniform projection threshold).**
Let `K = {x ∈ [-1, 1]^n : W x = c}` be a `d = n - r` dimensional section of `[-1, 1]^n`
meeting `(-1, 1)^n`, where `W ∈ ℝ^{r × n}` has orthonormal rows (`1 ≤ r < n`).
If `max_j ‖w_j‖ ≤ 13/50`, then `I(K) < 2^(n - r)`. -/
theorem theorem_1_1 {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (hmax : maxColNorm W ≤ 13 / 50) :
    illuminationNumber (cubeSection W c) < 2 ^ (n - r) := by
  sorry

/-- **Theorem 1.2 (Exceptional normal subspaces).**
Let `K = {x ∈ [-1, 1]^n : W x = c}` be a `d = n - r` dimensional section of `[-1, 1]^n`
meeting `(-1, 1)^n`, where `W ∈ ℝ^{r × n}` has orthonormal rows (`1 ≤ r < n`, without any
uniform bound on `max_j ‖w_j‖`). Let `P ∈ ℝ^{r × r}` be an orthogonal projection of rank
`l = r - t` with `0 ≤ t < r`, and put `δ = max_j ‖P w_j‖` (Euclidean norm). Then
`I(K) < 2^(n - r)` in each of the three regimes `(t ≤ r/9, δ ≤ 1/6)`, `(t ≤ r/5, δ ≤ 1/8)`,
and `(t ≤ r/3, δ ≤ 1/17)`. -/
theorem theorem_1_2 {r n t : ℕ} (hr : 1 ≤ r) (hrn : r < n) (htr : t < r)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (P : Matrix (Fin r) (Fin r) ℝ)
    (hP : IsOrthProj P) (hPrank : P.rank = r - t)
    (hregime :
      ((t : ℝ) ≤ (r : ℝ) / 9 ∧ maxColNorm (P * W) ≤ 1 / 6) ∨
      ((t : ℝ) ≤ (r : ℝ) / 5 ∧ maxColNorm (P * W) ≤ 1 / 8) ∨
      ((t : ℝ) ≤ (r : ℝ) / 3 ∧ maxColNorm (P * W) ≤ 1 / 17)) :
    illuminationNumber (cubeSection W c) < 2 ^ (n - r) := by
  sorry

/-- **Theorem 1.3, equation (1.4) (Anisotropic spectral counting bound — general sampling).**
Let `W ∈ ℝ^{r × n}` have orthonormal rows (`1 ≤ r < n`), `K = cubeSection W c` meet `(-1, 1)^n`,
`P ∈ ℝ^{r × r}` be an orthogonal projection of rank `l = r - t ≥ 1` represented in orthonormal
coordinates by `U ∈ ℝ^{l × r}` (`U Uᵀ = I_l`, `Uᵀ U = P`), and `V = U W` with column squared
norms `a_j = ‖v_j‖^2 = ‖P w_j‖^2`. Given positive weights `θ_j, γ_j > 0`, `Q = ∑ θ_j v_j v_jᵀ`,
`R = Q^{-1/2} V`, `0 < z ≤ 1/3`, `q = z^2`, `C_z = (1 + z)/(2(1 - z))`, any probability
distribution `μ` on subsets `T ⊆ Fin n` of size `l` with `rank W_T = l` almost surely and
marginals `b_j = Pr(j ∈ T)`, and upper bounds `B_j ≥ E|cos(√(a_j/θ_j) G)|^{1/a_j}` for `a_j > 0`
(with `B_j = 1` when `a_j = 0`), equation (1.4) bounds `I(K) / 2^n`. -/
theorem theorem_1_3_general {r n t l : ℕ} (hr : 1 ≤ r) (hrn : r < n) (htr : t < r)
    (hl : l = r - t)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (P : Matrix (Fin r) (Fin r) ℝ) (U : Matrix (Fin l) (Fin r) ℝ)
    (hU : U * Uᵀ = 1) (hUP : Uᵀ * U = P)
    (θ γ : Fin n → ℝ) (hθ : ∀ j, 0 < θ j) (hγ : ∀ j, 0 < γ j)
    (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1 / 3)
    (μ : Finset (Fin n) → ℝ)
    (hμ_nonneg : ∀ F, 0 ≤ μ F)
    (hμ_sum : ∑ F : Finset (Fin n), μ F = 1)
    (hμ_supp : ∀ F, 0 < μ F →
      F.card = l ∧ (W.submatrix id (fun x : F => x.1)).rank = l)
    (B : Fin n → ℝ)
    (hB_pos : ∀ j, 0 < euclidNormSq (col (U * W) j) →
      stdGaussExpect (fun g =>
        |Real.cos (Real.sqrt (euclidNormSq (col (U * W) j) / θ j) * g)| ^
          (1 / euclidNormSq (col (U * W) j))) ≤ B j)
    (hB_zero : ∀ j, euclidNormSq (col (U * W) j) = 0 → B j = 1) :
    let V := U * W
    let Q := weightedCovMatrix V θ
    let R := posDefInvSqrt Q * V
    let q := z ^ 2
    let Cz := czConst z
    let a : Fin n → ℝ := fun j => euclidNormSq (col V j)
    let b : Fin n → ℝ := fun j =>
      ∑ F ∈ Finset.univ.filter (fun F : Finset (Fin n) => j ∈ F), μ F
    (illuminationNumber (cubeSection W c) : ℝ) / (2 : ℝ) ^ n ≤
      Real.exp (nestedRoundingCost R γ / 2) * (q ^ t)⁻¹ * Real.sqrt Q.det *
        (∏ j ∈ Finset.univ.filter (fun j => 0 < a j), (θ j) ^ (-(a j) / 2)) *
        (∏ j ∈ Finset.univ.filter (fun j => 0 < b j),
          ((B j) ^ (a j / b j) + (1 - q) * Cz ^ (1 / b j) / q) ^ (b j)) *
        (∏ j ∈ Finset.univ.filter (fun j => b j = 0), max ((B j) ^ (a j)) Cz) := by
  sorry

/-- **Theorem 1.3, equation (1.5) (Anisotropic spectral counting bound — determinantal sampling).**
Let `W ∈ ℝ^{r × n}` have orthonormal rows (`1 ≤ r < n`), `K = cubeSection W c` meet `(-1, 1)^n`,
`P ∈ ℝ^{r × r}` be an orthogonal projection of rank `l = r - t ≥ 1` (`0 ≤ t < r`) represented in
orthonormal coordinates by `U ∈ ℝ^{l × r}` (`U Uᵀ = I_l`, `Uᵀ U = P`), and `V = U W` with
squared Euclidean column norms `a_j = ‖v_j‖^2 = ‖P w_j‖^2`. Given positive weights `θ_j, γ_j > 0`,
`Q = ∑ θ_j v_j v_jᵀ`, `R = Q^{-1/2} V`, `0 < z ≤ 1/3`, and upper bounds
`B_j ≥ E|cos(√(a_j/θ_j) G)|^{1/a_j}` for `a_j > 0` (with `B_j = 1` when `a_j = 0`), specializing
equation (1.4) to the projected determinantal basis distribution (`b_j = a_j`) gives equation (1.5):
`I(K) / 2^n ≤ masterDetBound V θ B t z (nestedRoundingCost R γ)`. -/
theorem theorem_1_3_det {r n t l : ℕ} (hr : 1 ≤ r) (hrn : r < n) (htr : t < r)
    (hl : l = r - t)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (P : Matrix (Fin r) (Fin r) ℝ) (U : Matrix (Fin l) (Fin r) ℝ)
    (hU : U * Uᵀ = 1) (hUP : Uᵀ * U = P)
    (θ γ : Fin n → ℝ) (hθ : ∀ j, 0 < θ j) (hγ : ∀ j, 0 < γ j)
    (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1 / 3)
    (B : Fin n → ℝ)
    (hB_pos : ∀ j, 0 < euclidNormSq (col (U * W) j) →
      stdGaussExpect (fun g =>
        |Real.cos (Real.sqrt (euclidNormSq (col (U * W) j) / θ j) * g)| ^
          (1 / euclidNormSq (col (U * W) j))) ≤ B j)
    (hB_zero : ∀ j, euclidNormSq (col (U * W) j) = 0 → B j = 1) :
    let V := U * W
    let Q := weightedCovMatrix V θ
    let R := posDefInvSqrt Q * V
    (illuminationNumber (cubeSection W c) : ℝ) / (2 : ℝ) ^ n ≤
      masterDetBound V θ B t z (nestedRoundingCost R γ) := by
  sorry

/-- **Proposition 1.4 (Inner-ball sharpening, main claim).**
Let `W ∈ ℝ^{r × n}` have orthonormal rows (`1 ≤ r < n`), let `K = cubeSection W c` meet
`(-1, 1)^n`, and let `δ = max_j ‖w_j‖` (Euclidean norm). If `δ ≤ 3/10` and the closed
Euclidean ball of radius `√r · δ` around `c` lies in `interior (zonotope W)`, then
`I(K) < 2^(n - r)`. -/
theorem proposition_1_4 {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (hδ : maxColNorm W ≤ 3 / 10)
    (hball : euclidClosedBall c (Real.sqrt (r : ℝ) * maxColNorm W) ⊆ interior (zonotope W)) :
    illuminationNumber (cubeSection W c) < 2 ^ (n - r) := by
  sorry

/-- **Proposition 1.4 (Inner-ball sufficient condition).**
Whenever `W Wᵀ = I_r` (`1 ≤ r < n`) and `‖c‖ + √r · δ < 1 / δ` (for `δ = max_j ‖w_j‖`),
the closed Euclidean ball of radius `√r · δ` around `c` lies in `interior (zonotope W)`. -/
theorem proposition_1_4_sufficient {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hsuff : euclidNorm c + Real.sqrt (r : ℝ) * maxColNorm W < 1 / maxColNorm W) :
    euclidClosedBall c (Real.sqrt (r : ℝ) * maxColNorm W) ⊆ interior (zonotope W) := by
  sorry

/-- **Proposition 1.5 (Parallelotope sharpness — lower bound).**
If `K = {x ∈ [-1, 1]^n : W x = c}` (`W Wᵀ = I_r`, `1 ≤ r < n`, meeting `(-1, 1)^n`) is a
`d = n - r` dimensional parallelotope, then `max_j ‖w_j‖ ≥ 1 / √2`. -/
theorem proposition_1_5_lower {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (hpar : IsParallelotope (cubeSection W c)) :
    1 / Real.sqrt 2 ≤ maxColNorm W := by
  sorry

/-- **Proposition 1.5 (Parallelotope sharpness — equality family).**
For every `r ≥ 1` and `m ≥ 0` with `n = 2r + m`, the section
`K = {x ∈ [-1, 1]^n : x_{2i-1} + x_{2i} = 0 for 1 ≤ i ≤ r}` (represented by orthonormal rows
`(e_{2i-1} + e_{2i})/√2`) meets `(-1, 1)^n`, has `max_j ‖w_j‖ = 1 / √2`, is a parallelotope of
affine dimension `r + m`, and satisfies `I(K) = 2^(r + m)`. -/
theorem proposition_1_5_equality (r m : ℕ) (hr : 1 ≤ r) :
    ∃ W : Matrix (Fin r) (Fin (2 * r + m)) ℝ,
      W * Wᵀ = 1 ∧
      (∀ i : Fin r, ∀ x : Fin (2 * r + m) → ℝ,
        (W *ᵥ x) i =
          (x ⟨2 * i.1, Nat.lt_trans (Nat.lt_succ_self (2 * i.1))
            (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * i.1 + 1))
              (Nat.mul_le_mul_left 2 i.2)) (Nat.le_add_right (2 * r) m))⟩ +
           x ⟨2 * i.1 + 1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * i.1 + 1))
              (Nat.mul_le_mul_left 2 i.2)) (Nat.le_add_right (2 * r) m)⟩) / Real.sqrt 2) ∧
      (cubeSection W 0 ∩ openSignedCube (2 * r + m)).Nonempty ∧
      maxColNorm W = 1 / Real.sqrt 2 ∧
      IsParallelotope (cubeSection W 0) ∧
      affineDim (cubeSection W 0) = r + m ∧
      illuminationNumber (cubeSection W 0) = 2 ^ (r + m) := by
  sorry

/-- **Proposition 6.1 (Codimension-two perturbation family separating `M` from `M_ind`).**
At `r = 2`, `n = 213`, `P = I_2`, `W_0 = exampleW0`, `γ_j = 1`, `θ_j = (3/10)^2`, `z = 1/15`,
and `B_j = 3/10`:
(1) there exist arbitrarily small perturbations `W` of `W_0` with orthonormal rows whose first
two columns are linearly independent;
(2) for every sufficiently small such perturbation `W` and every shift `c` such that
`K = cubeSection W c` meets `(-1, 1)^213`, the uniform bound `B_j = 3/10` is valid, the nested
spectral bound (1.5) with `M` is strictly less than `2^(-2)` (proving `I(K) < 2^211`), while
replacing `M` by `M_ind` in (1.5) at the same parameters yields a bound strictly greater than `2^(-2)`. -/
theorem proposition_6_1 :
    let θ : Fin 213 → ℝ := fun _ => (3 / 10 : ℝ) ^ 2
    let γ : Fin 213 → ℝ := fun _ => 1
    let B : Fin 213 → ℝ := fun _ => 3 / 10
    let z : ℝ := 1 / 15
    (∀ ε : ℝ, 0 < ε →
      ∃ W : Matrix (Fin 2) (Fin 213) ℝ,
        W * Wᵀ = 1 ∧
        (∀ i j, |W i j - exampleW0 i j| < ε) ∧
        LinearIndependent ℝ (fun k : Fin 2 =>
          col W ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right 2 211)⟩)) ∧
    (∃ η : ℝ, 0 < η ∧
      ∀ (W : Matrix (Fin 2) (Fin 213) ℝ) (c : Fin 2 → ℝ),
        W * Wᵀ = 1 →
        (∀ i j, |W i j - exampleW0 i j| < η) →
        LinearIndependent ℝ (fun k : Fin 2 =>
          col W ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right 2 211)⟩) →
        (cubeSection W c ∩ openSignedCube 213).Nonempty →
        let Q := weightedCovMatrix W θ
        let R := posDefInvSqrt Q * W
        (∀ j, 0 < euclidNormSq (col W j) →
          stdGaussExpect (fun g =>
            |Real.cos (Real.sqrt (euclidNormSq (col W j) / θ j) * g)| ^
              (1 / euclidNormSq (col W j))) ≤ B j) ∧
        masterDetBound W θ B 0 z (nestedRoundingCost R γ) < (1 / 4 : ℝ) ∧
        illuminationNumber (cubeSection W c) < 2 ^ 211 ∧
        (1 / 4 : ℝ) < masterDetBound W θ B 0 z (indepRoundingCost R)) := by
  sorry

end Paper

end CubeSectionIllumination
