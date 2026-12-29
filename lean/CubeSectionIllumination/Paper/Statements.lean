-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSectionIllumination.Defs
import CubeSectionIllumination.Parallelotope
import CubeSectionIllumination.CosineMoments
import CubeSectionIllumination.CountingBound
import CubeSectionIllumination.RegimesAndExample

/-!
# Paper Statements

Exact formal statements of all three main theorems and three propositions of
*All Cube Sections Within 15 Degrees of Every Coordinate Axis Satisfy Hadwiger's (1957)
Illumination Conjecture* (version 1, December 29, 2026):
- Theorem 1.1 (`theorem_1_1`): Uniform projection threshold `max_j ‖w_j‖ ≤ 13/50 → I(K) < 2^d`.
- Theorem 1.2 (`theorem_1_2`): Exceptional normal subspaces `(r/9, 1/6)`, `(r/5, 1/8)`, `(r/3, 1/17)`.
- Theorem 1.3 (`theorem_1_3_general`, `theorem_1_3_det`): Anisotropic spectral counting bounds (1.4) and (1.5).
- Proposition 1.4 (`proposition_1_4`, `proposition_1_4_sufficient`): Inner-ball sharpening `δ ≤ 3/10`.
- Proposition 1.5 (`proposition_1_5_lower`, `proposition_1_5_equality`): Parallelotope sharpness at `1/√2`.
- Proposition 6.1 (`proposition_6_1`): Codimension-two perturbation family separating `M` from `M_ind`.
-/

open scoped BigOperators Matrix Classical

@[expose] public section

namespace CubeSectionIllumination.Paper

/-- **Theorem 1.1 (Uniform projection threshold).**
Let `K = {x ∈ [-1, 1]^n : W x = c}` be a `d = n - r` dimensional section of `[-1, 1]^n`
meeting `(-1, 1)^n`, where `W ∈ ℝ^{r × n}` has orthonormal rows (`1 ≤ r < n`).
If `max_j ‖w_j‖ ≤ 13/50`, then `I(K) < 2^(n - r)`. -/
theorem theorem_1_1 {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (hmax : maxColNorm W ≤ 13 / 50) :
    illuminationNumber (cubeSection W c) < 2 ^ (n - r) :=
  theorem_1_1_proof hr hrn W c hW hopen hmax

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
    illuminationNumber (cubeSection W c) < 2 ^ (n - r) :=
  theorem_1_2_proof hr hrn htr W c hW hopen P hP hPrank hregime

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
        (∏ j ∈ Finset.univ.filter (fun j => b j = 0), max ((B j) ^ (a j)) Cz) :=
  theorem_1_3_general_proof hr hrn htr hl W c hW hopen P U hU hUP θ γ hθ hγ z hz0 hz1
    μ hμ_nonneg hμ_sum hμ_supp B hB_pos hB_zero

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
      masterDetBound V θ B t z (nestedRoundingCost R γ) :=
  theorem_1_3_det_proof hr hrn htr hl W c hW hopen P U hU hUP θ γ hθ hγ z hz0 hz1
    B hB_pos hB_zero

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
    illuminationNumber (cubeSection W c) < 2 ^ (n - r) :=
  proposition_1_4_proof hr hrn W c hW hopen hδ hball

/-- **Proposition 1.4 (Inner-ball sufficient condition).**
Whenever `W Wᵀ = I_r` (`1 ≤ r < n`) and `‖c‖ + √r · δ < 1 / δ` (for `δ = max_j ‖w_j‖`),
the closed Euclidean ball of radius `√r · δ` around `c` lies in `interior (zonotope W)`. -/
theorem proposition_1_4_sufficient {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hsuff : euclidNorm c + Real.sqrt (r : ℝ) * maxColNorm W < 1 / maxColNorm W) :
    euclidClosedBall c (Real.sqrt (r : ℝ) * maxColNorm W) ⊆ interior (zonotope W) :=
  proposition_1_4_sufficient_proof hr hrn W c hW hsuff

/-- **Proposition 1.5 (Parallelotope sharpness — lower bound).**
If `K = {x ∈ [-1, 1]^n : W x = c}` (`W Wᵀ = I_r`, `1 ≤ r < n`, meeting `(-1, 1)^n`) is a
`d = n - r` dimensional parallelotope, then `max_j ‖w_j‖ ≥ 1 / √2`. -/
theorem proposition_1_5_lower {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (hpar : IsParallelotope (cubeSection W c)) :
    1 / Real.sqrt 2 ≤ maxColNorm W :=
  proposition_1_5_lower_proof hr hrn W c hW hopen hpar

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
      illuminationNumber (cubeSection W 0) = 2 ^ (r + m) :=
  proposition_1_5_equality_proof r m hr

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
        (1 / 4 : ℝ) < masterDetBound W θ B 0 z (indepRoundingCost R)) :=
  proposition_6_1_proof

end CubeSectionIllumination.Paper
