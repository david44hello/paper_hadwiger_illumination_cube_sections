-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSectionIllumination.Basic

open scoped BigOperators Matrix Classical

@[expose] public section

namespace CubeSectionIllumination

private lemma weightedCovMatrix_eq_mul {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (θ : Fin n → ℝ) :
    weightedCovMatrix V θ = V * Matrix.diagonal θ * Vᵀ := by
  ext i k
  simp [weightedCovMatrix, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_comm, mul_left_comm, mul_assoc]

private lemma weightedCovMatrix_quad {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (θ : Fin n → ℝ) (y : Fin l → ℝ) :
    y ⬝ᵥ (weightedCovMatrix V θ *ᵥ y) =
      ∑ j : Fin n, θ j * ((Vᵀ *ᵥ y) j) ^ 2 := by
  rw [weightedCovMatrix_eq_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have he : y ᵥ* V = Vᵀ *ᵥ y := by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [he]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j _
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, pow_two,
    mul_comm, mul_left_comm, mul_assoc]

/-- If `V Vᵀ = 1` and `∀ j, 0 < θ j`, then `Q = weightedCovMatrix V θ` is positive definite. -/
theorem weightedCovMatrix_posDef {l n : ℕ} (V : Matrix (Fin l) (Fin n) ℝ) (θ : Fin n → ℝ)
    (hV : V * Vᵀ = 1) (hθ : ∀ j, 0 < θ j) :
    (weightedCovMatrix V θ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · show (weightedCovMatrix V θ)ᴴ = weightedCovMatrix V θ
    ext i k
    simp only [Matrix.conjTranspose_apply, star_trivial, weightedCovMatrix,
      Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro y hy
    have hne : Vᵀ *ᵥ y ≠ 0 := by
      intro hz
      have hh := congrArg (fun z => V *ᵥ z) hz
      rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, Matrix.mulVec_zero] at hh
      exact hy hh
    obtain ⟨j, hj⟩ : ∃ j, (Vᵀ *ᵥ y) j ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    simp only [star_trivial]
    rw [weightedCovMatrix_quad]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hθ i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos (hθ j) (sq_pos_of_ne_zero hj)⟩

private lemma real_matrix_star {l : ℕ} (U : Matrix (Fin l) (Fin l) ℝ) :
    star U = Uᵀ := by
  ext i j
  simp [Matrix.star_eq_conjTranspose]

private lemma spectral_real {l : ℕ} {Q : Matrix (Fin l) (Fin l) ℝ}
    (hQ : Q.PosDef) :
    Q = (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) *
      Matrix.diagonal hQ.isHermitian.eigenvalues *
      star (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) := by
  exact hQ.isHermitian.spectral_theorem

private lemma spectral_unitary_left {l : ℕ} {Q : Matrix (Fin l) (Fin l) ℝ}
    (hQ : Q.PosDef) :
    star (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) *
      (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) = 1 :=
  hQ.isHermitian.eigenvectorUnitary.property.1

private lemma spectral_unitary_right {l : ℕ} {Q : Matrix (Fin l) (Fin l) ℝ}
    (hQ : Q.PosDef) :
    (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) *
      star (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) = 1 :=
  hQ.isHermitian.eigenvectorUnitary.property.2

private lemma diagonal_conjugate_mul {l : ℕ}
    (U : Matrix (Fin l) (Fin l) ℝ) (hU : star U * U = 1)
    (a b : Fin l → ℝ) :
    (U * Matrix.diagonal a * star U) * (U * Matrix.diagonal b * star U) =
      U * Matrix.diagonal (fun i => a i * b i) * star U := by
  calc
    _ = U * Matrix.diagonal a * (star U * U) * Matrix.diagonal b * star U := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hU, Matrix.mul_one, Matrix.mul_assoc U,
        Matrix.diagonal_mul_diagonal]

private lemma diagonal_const_real {l : ℕ} (a : ℝ) :
    Matrix.diagonal (fun _ : Fin l => a) =
      a • (1 : Matrix (Fin l) (Fin l) ℝ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply, Matrix.one_apply, h]

/-- Properties of `posDefInvSqrt Q` for positive definite `Q`. -/
theorem posDefInvSqrt_symm {l : ℕ} {Q : Matrix (Fin l) (Fin l) ℝ} (hQ : Q.PosDef) :
    (posDefInvSqrt Q)ᵀ = posDefInvSqrt Q := by
  unfold posDefInvSqrt
  rw [dif_pos hQ, real_matrix_star]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma inv_sqrt_cancel (a : ℝ) (ha : 0 < a) :
    (Real.sqrt a)⁻¹ * a * (Real.sqrt a)⁻¹ = 1 ∧
    (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ * a = 1 := by
  have hs := Real.sqrt_pos.2 ha
  have he := Real.sq_sqrt ha.le
  constructor <;> field_simp <;> nlinarith

theorem posDefInvSqrt_mul_self_mul {l : ℕ} {Q : Matrix (Fin l) (Fin l) ℝ} (hQ : Q.PosDef) :
    posDefInvSqrt Q * Q * posDefInvSqrt Q = 1 := by
  let U := (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  let a := hQ.isHermitian.eigenvalues
  let b := fun i => (Real.sqrt (a i))⁻¹
  have hU : star U * U = 1 := spectral_unitary_left hQ
  have hU' : U * star U = 1 := spectral_unitary_right hQ
  have hB : posDefInvSqrt Q = U * Matrix.diagonal b * star U := by
    unfold posDefInvSqrt
    rw [dif_pos hQ]
  have hA : Q = U * Matrix.diagonal a * star U := spectral_real hQ
  have hd : (fun i => b i * a i * b i) = (fun _ : Fin l => (1 : ℝ)) := by
    funext i
    exact (inv_sqrt_cancel (a i) (hQ.eigenvalues_pos i)).1
  calc
    _ = (U * Matrix.diagonal b * star U) * (U * Matrix.diagonal a * star U) *
          (U * Matrix.diagonal b * star U) := by
            rw [← hB, ← hA]
    _ = 1 := by
      rw [diagonal_conjugate_mul U hU, diagonal_conjugate_mul U hU,
        hd, diagonal_const_real, one_smul, Matrix.mul_one, hU']

theorem posDefInvSqrt_mul_posDefInvSqrt_mul {l : ℕ} {Q : Matrix (Fin l) (Fin l) ℝ} (hQ : Q.PosDef) :
    posDefInvSqrt Q * posDefInvSqrt Q * Q = 1 := by
  let U := (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  let a := hQ.isHermitian.eigenvalues
  let b := fun i => (Real.sqrt (a i))⁻¹
  have hU : star U * U = 1 := spectral_unitary_left hQ
  have hU' : U * star U = 1 := spectral_unitary_right hQ
  have hB : posDefInvSqrt Q = U * Matrix.diagonal b * star U := by
    unfold posDefInvSqrt
    rw [dif_pos hQ]
  have hA : Q = U * Matrix.diagonal a * star U := spectral_real hQ
  have hd : (fun i => b i * b i * a i) = (fun _ : Fin l => (1 : ℝ)) := by
    funext i
    exact (inv_sqrt_cancel (a i) (hQ.eigenvalues_pos i)).2
  calc
    _ = (U * Matrix.diagonal b * star U) * (U * Matrix.diagonal b * star U) *
          (U * Matrix.diagonal a * star U) := by
            rw [← hB, ← hA]
    _ = 1 := by
      rw [diagonal_conjugate_mul U hU, diagonal_conjugate_mul U hU,
        hd, diagonal_const_real, one_smul, Matrix.mul_one, hU']

theorem posDefInvSqrt_det {l : ℕ} {Q : Matrix (Fin l) (Fin l) ℝ} (hQ : Q.PosDef) :
    (posDefInvSqrt Q).det = (Real.sqrt Q.det)⁻¹ := by
  let U := (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  have hU : U * star U = 1 := spectral_unitary_right hQ
  have hu : U.det * (star U).det = 1 := by
    rw [← Matrix.det_mul, hU, Matrix.det_one]
  have hb : 0 ≤ (posDefInvSqrt Q).det := by
    unfold posDefInvSqrt
    rw [dif_pos hQ, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    change 0 ≤ U.det * (∏ i, (Real.sqrt (hQ.isHermitian.eigenvalues i))⁻¹) *
      (star U).det
    rw [mul_right_comm, hu, one_mul]
    exact Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
  have he := congrArg Matrix.det (posDefInvSqrt_mul_posDefInvSqrt_mul hQ)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one, ← pow_two] at he
  have hs := congrArg Real.sqrt he
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb, Real.sqrt_one] at hs
  have hn : Real.sqrt Q.det ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hs
    exact zero_ne_one hs
  apply mul_right_cancel₀ hn
  rw [hs, inv_mul_cancel₀ hn]

theorem posDefInvSqrt_smul_one {l : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    posDefInvSqrt ((σ ^ 2) • (1 : Matrix (Fin l) (Fin l) ℝ)) = σ⁻¹ • 1 := by
  let Q := (σ ^ 2) • (1 : Matrix (Fin l) (Fin l) ℝ)
  have hQ : Q.PosDef := by
    have h := weightedCovMatrix_posDef (1 : Matrix (Fin l) (Fin l) ℝ)
      (fun _ => σ ^ 2) (by simp) (fun _ => sq_pos_of_pos hσ)
    rw [weightedCovMatrix_eq_mul, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one, diagonal_const_real] at h
    exact h
  let U := (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  let a := hQ.isHermitian.eigenvalues
  have hU : star U * U = 1 := spectral_unitary_left hQ
  have hU' : U * star U = 1 := spectral_unitary_right hQ
  have hA : Q = U * Matrix.diagonal a * star U := spectral_real hQ
  have hd : Matrix.diagonal a = (σ ^ 2) • (1 : Matrix (Fin l) (Fin l) ℝ) := by
    calc
      _ = star U * (U * Matrix.diagonal a * star U) * U := by
        rw [← Matrix.mul_assoc (star U), ← Matrix.mul_assoc (star U),
          hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
      _ = star U * Q * U := by rw [← hA]
      _ = _ := by
        dsimp [Q]
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
  have ha : ∀ i, a i = σ ^ 2 := by
    intro i
    have hi := congrArg (fun M : Matrix (Fin l) (Fin l) ℝ => M i i) hd
    simpa using hi
  have hb : (fun i => (Real.sqrt (a i))⁻¹) = (fun _ : Fin l => σ⁻¹) := by
    funext i
    rw [ha, Real.sqrt_sq hσ.le]
  change posDefInvSqrt Q = _
  unfold posDefInvSqrt
  rw [dif_pos hQ]
  change U * Matrix.diagonal (fun i => (Real.sqrt (a i))⁻¹) * star U = _
  rw [hb, diagonal_const_real, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hU']

private lemma matrix_rank_eq_range {l : ℕ} {ι : Type} [Fintype ι]
    (A : Matrix (Fin l) ι ℝ) :
    A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := by
  let c : ι → Fin l → ℝ := fun j i => A i j
  have hr : LinearMap.range A.mulVecLin = Submodule.span ℝ (Set.range c) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have he : A.mulVecLin v = ∑ i, v i • c i := by
        ext k
        change (A *ᵥ v) k = _
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, c, mul_comm]
      rw [he]
      apply Submodule.sum_mem
      intro i _
      have hi : c i ∈ Submodule.span ℝ (Set.range c) :=
        Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ hi
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      change A *ᵥ Pi.single i 1 = _
      ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, c]
  rw [hr]
  exact Matrix.rank_eq_finrank_span_cols A

private lemma rank_of_right_inverse {l n : ℕ}
    (A : Matrix (Fin l) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)
    (h : A * B = 1) : A.rank = l := by
  have hs : Function.Surjective A.mulVecLin := by
    intro y
    refine ⟨B *ᵥ y, ?_⟩
    change A *ᵥ (B *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  rw [matrix_rank_eq_range, LinearMap.range_eq_top.mpr hs]
  simp

theorem rank_posDefInvSqrt_mul {l n : ℕ} {Q : Matrix (Fin l) (Fin l) ℝ} (hQ : Q.PosDef)
    (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1) :
    (posDefInvSqrt Q * V).rank = l := by
  apply rank_of_right_inverse _ (Vᵀ * (Q * posDefInvSqrt Q))
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (posDefInvSqrt Q) V,
    hV, Matrix.mul_one, ← Matrix.mul_assoc]
  exact posDefInvSqrt_mul_self_mul hQ

private def energy {n : ℕ} (γ : Fin n → ℝ) (F : Finset (Fin n))
    (u : Fin n → ℝ) : ℝ :=
  ∑ j ∈ F, γ j * (u j) ^ 2

private def supportedOn {n : ℕ} (F : Finset (Fin n)) (u : Fin n → ℝ) : Prop :=
  ∀ j, j ∉ F → u j = 0

private def raySet {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (γ : Fin n → ℝ) (F : Finset (Fin n)) : Set ℝ :=
  {q | ∃ u : Fin n → ℝ, u ≠ 0 ∧ supportedOn F u ∧
    q = euclidNormSq (R *ᵥ u) / energy γ F u}

private lemma normSq_nonneg {m : ℕ} (u : Fin m → ℝ) :
    0 ≤ euclidNormSq u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma energy_nonneg {n : ℕ} {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    (F : Finset (Fin n)) (u : Fin n → ℝ) :
    0 ≤ energy γ F u :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hγ j).le (sq_nonneg _))

private lemma energy_pos {n : ℕ} {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    {F : Finset (Fin n)} {u : Fin n → ℝ} (hu : u ≠ 0) (hs : supportedOn F u) :
    0 < energy γ F u := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  have hjF : j ∈ F := by
    by_contra h
    exact hj (hs j h)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hγ i).le (sq_nonneg _))
    ⟨j, hjF, mul_pos (hγ j) (sq_pos_of_ne_zero hj)⟩

private lemma single_supported {n : ℕ} {F : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ F) :
    supportedOn F (Pi.single j (1 : ℝ)) := by
  intro k hk
  have h : k ≠ j := fun e => hk (e.symm ▸ hj)
  simp [Pi.single_apply, h]

private lemma single_ne_zero_real {n : ℕ} (j : Fin n) :
    (Pi.single j (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
  intro h
  have he := congrFun h j
  simp at he

private lemma raySet_nonempty {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (γ : Fin n → ℝ) {F : Finset (Fin n)} (hF : F.Nonempty) :
    (raySet R γ F).Nonempty := by
  obtain ⟨j, hj⟩ := hF
  exact ⟨_, Pi.single j 1, single_ne_zero_real j, single_supported hj, rfl⟩

private lemma raySet_nonneg {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j) (F : Finset (Fin n)) :
    ∀ q ∈ raySet R γ F, 0 ≤ q := by
  rintro q ⟨u, _, _, rfl⟩
  exact div_nonneg (normSq_nonneg _) (energy_nonneg hγ _ _)

private lemma lambda_nonneg {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j) (F : Finset (Fin n)) :
    0 ≤ lambdaF R γ F := by
  unfold lambdaF
  split
  next hF =>
    exact le_csInf (raySet_nonempty R γ hF) (raySet_nonneg R hγ F)
  next => exact le_rfl

private lemma lambda_le_ray {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    {F : Finset (Fin n)} {u : Fin n → ℝ} (hu : u ≠ 0) (hs : supportedOn F u) :
    lambdaF R γ F ≤ euclidNormSq (R *ᵥ u) / energy γ F u := by
  have hF : F.Nonempty := by
    by_contra h
    exact hu (funext fun j => hs j (fun hj => h ⟨j, hj⟩))
  unfold lambdaF
  rw [if_pos hF]
  exact csInf_le (show BddBelow (raySet R γ F) from
    ⟨0, fun q hq => raySet_nonneg R hγ F q hq⟩) ⟨u, hu, hs, rfl⟩

private lemma lambda_le_mul {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    {F : Finset (Fin n)} {u : Fin n → ℝ} (hu : u ≠ 0) (hs : supportedOn F u) :
    lambdaF R γ F * energy γ F u ≤ euclidNormSq (R *ᵥ u) :=
  (le_div_iff₀ (energy_pos hγ hu hs)).mp (lambda_le_ray R hγ hu hs)

private lemma energy_of_subset {n : ℕ} (γ : Fin n → ℝ)
    {F G : Finset (Fin n)} (hFG : F ⊆ G) {u : Fin n → ℝ} (hu : supportedOn F u) :
    energy γ G u = energy γ F u := by
  symm
  apply Finset.sum_subset hFG
  intro j _ hj
  simp [hu j hj]

private lemma lambda_antitone {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    {F G : Finset (Fin n)} (hF : F.Nonempty) (hFG : F ⊆ G) :
    lambdaF R γ G ≤ lambdaF R γ F := by
  have he : lambdaF R γ F = sInf (raySet R γ F) := by
    unfold lambdaF
    rw [if_pos hF]
    rfl
  rw [he]
  apply le_csInf (raySet_nonempty R γ hF)
  rintro q ⟨u, hu, hs, rfl⟩
  have hs' : supportedOn G u :=
    fun j hj => hs j (fun h => hj (hFG h))
  rw [← energy_of_subset γ hFG hs]
  exact lambda_le_ray R hγ hu hs'

private lemma lambda_single_bound {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    {F : Finset (Fin n)} {j : Fin n} (hj : j ∈ F) :
    γ j * lambdaF R γ F ≤ euclidNormSq (col R j) := by
  have h := lambda_le_mul R hγ (single_ne_zero_real j) (single_supported hj)
  have he : energy γ F (Pi.single j 1) = γ j := by
    unfold energy
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro i _ hi
      simp [Pi.single_apply, hi]
  have hm : R *ᵥ (Pi.single j (1 : ℝ)) = col R j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, col]
  rw [he, hm, mul_comm] at h
  exact h

private def directionSphere {n : ℕ} (F : Finset (Fin n)) :
    Set (Fin n → ℝ) :=
  {u | supportedOn F u ∧ ‖u‖ = 1}

private lemma directionSphere_compact {n : ℕ} (F : Finset (Fin n)) :
    IsCompact (directionSphere F) := by
  have hc : IsClosed {u : Fin n → ℝ | supportedOn F u} := by
    simp only [supportedOn, Set.setOf_forall]
    exact isClosed_iInter (fun j => isClosed_iInter (fun _ =>
      isClosed_eq (continuous_apply j) continuous_const))
  have he : directionSphere F =
      Metric.sphere (0 : Fin n → ℝ) 1 ∩ {u | supportedOn F u} := by
    ext u
    simp [directionSphere, Metric.mem_sphere, and_comm]
  rw [he]
  exact (isCompact_sphere _ _).inter_right hc

private lemma normalize_mem {n : ℕ} {F : Finset (Fin n)} {u : Fin n → ℝ}
    (hu : u ≠ 0) (hs : supportedOn F u) :
    ‖u‖⁻¹ • u ∈ directionSphere F := by
  constructor
  · intro j hj
    simp [hs j hj]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

private lemma directionSphere_nonempty {n : ℕ} {F : Finset (Fin n)}
    (hF : F.Nonempty) : (directionSphere F).Nonempty := by
  obtain ⟨j, hj⟩ := hF
  exact ⟨_, normalize_mem (single_ne_zero_real j) (single_supported hj)⟩

private lemma direction_ne_zero {n : ℕ} {F : Finset (Fin n)} {u : Fin n → ℝ}
    (hu : u ∈ directionSphere F) : u ≠ 0 := by
  intro h
  have hh := hu.2
  rw [h, norm_zero] at hh
  exact zero_ne_one hh

private lemma normSq_smul {m : ℕ} (a : ℝ) (u : Fin m → ℝ) :
    euclidNormSq (a • u) = a ^ 2 * euclidNormSq u := by
  simp [euclidNormSq, Finset.mul_sum, mul_pow]

private lemma energy_smul {n : ℕ} (γ : Fin n → ℝ) (F : Finset (Fin n))
    (a : ℝ) (u : Fin n → ℝ) :
    energy γ F (a • u) = a ^ 2 * energy γ F u := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma ray_normalize {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (γ : Fin n → ℝ) (F : Finset (Fin n)) {u : Fin n → ℝ} (hu : u ≠ 0) :
    euclidNormSq (R *ᵥ (‖u‖⁻¹ • u)) / energy γ F (‖u‖⁻¹ • u) =
      euclidNormSq (R *ᵥ u) / energy γ F u := by
  rw [Matrix.mulVec_smul, normSq_smul, energy_smul]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hu)))

private lemma continuous_normSq_mulVec {l n : ℕ} :
    Continuous (fun p : Matrix (Fin l) (Fin n) ℝ × (Fin n → ℝ) =>
      euclidNormSq (p.1 *ᵥ p.2)) := by
  unfold euclidNormSq Matrix.mulVec dotProduct
  fun_prop

private lemma continuous_energy {n : ℕ} (γ : Fin n → ℝ) (F : Finset (Fin n)) :
    Continuous (energy γ F) := by
  unfold energy
  fun_prop

private lemma lambda_minimum {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    {F : Finset (Fin n)} (hF : F.Nonempty) :
    ∃ u ∈ directionSphere F,
      euclidNormSq (R *ᵥ u) = lambdaF R γ F * energy γ F u := by
  let f := fun u : Fin n → ℝ => euclidNormSq (R *ᵥ u) / energy γ F u
  have hc : ContinuousOn f (directionSphere F) := by
    have hn : Continuous (fun u : Fin n → ℝ => euclidNormSq (R *ᵥ u)) :=
      continuous_normSq_mulVec.comp (continuous_const.prodMk continuous_id)
    exact hn.continuousOn.div (continuous_energy γ F).continuousOn
      (fun u hu => (energy_pos hγ (direction_ne_zero hu) hu.1).ne')
  obtain ⟨u, hu, hmin⟩ := (directionSphere_compact F).exists_isMinOn
    (directionSphere_nonempty hF) hc
  have hle : f u ≤ lambdaF R γ F := by
    have he : lambdaF R γ F = sInf (raySet R γ F) := by
      unfold lambdaF
      rw [if_pos hF]
      rfl
    rw [he]
    apply le_csInf (raySet_nonempty R γ hF)
    rintro q ⟨v, hv, hs, rfl⟩
    have hm : f u ≤ f (‖v‖⁻¹ • v) := hmin (normalize_mem hv hs)
    unfold f at hm
    rw [ray_normalize R γ F hv] at hm
    exact hm
  have he : f u = lambdaF R γ F :=
    le_antisymm hle (lambda_le_ray R hγ (direction_ne_zero hu) hu.1)
  exact ⟨u, hu, (div_eq_iff (energy_pos hγ (direction_ne_zero hu) hu.1).ne').mp he⟩

private lemma lambda_direction {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    {F : Finset (Fin n)} (hF : F.Nonempty) :
    ∃ u : Fin n → ℝ, u ≠ 0 ∧ supportedOn F u ∧
      euclidNormSq (R *ᵥ u) = lambdaF R γ F * energy γ F u := by
  obtain ⟨u, hu, he⟩ := lambda_minimum R hγ hF
  exact ⟨u, direction_ne_zero hu, hu.1, he⟩

private def columnSpan {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (F : Finset (Fin n)) : Submodule ℝ (Fin l → ℝ) :=
  Submodule.span ℝ (col R '' (F : Set (Fin n)))

private lemma columnSpan_mono {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {F G : Finset (Fin n)} (h : F ⊆ G) :
    columnSpan R F ≤ columnSpan R G := by
  apply Submodule.span_mono
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, h hj, rfl⟩

private lemma col_mem_span {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {F : Finset (Fin n)} {j : Fin n} (hj : j ∈ F) :
    col R j ∈ columnSpan R F :=
  Submodule.subset_span ⟨j, hj, rfl⟩

private lemma rank_eq_columnSpan {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {ι : Type} [Fintype ι] (j : ι → Fin n) (F : Finset (Fin n))
    (hj : ∀ k, k ∈ F ↔ ∃ i, j i = k) :
    (R.submatrix id j).rank = Module.finrank ℝ (columnSpan R F) := by
  have he : Set.range (fun i => col R (j i)) = col R '' (F : Set (Fin n)) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨j i, (hj _).mpr ⟨i, rfl⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨i, rfl⟩ := (hj k).mp hk
      exact ⟨i, rfl⟩
  unfold columnSpan
  rw [← he]
  exact Matrix.rank_eq_finrank_span_cols (R.submatrix id j)

private lemma rank_subtype_eq {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (F : Finset (Fin n)) :
    (R.submatrix id (fun x : F => x.1)).rank =
      Module.finrank ℝ (columnSpan R F) := by
  apply rank_eq_columnSpan
  intro k
  constructor
  · intro hk
    exact ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact i.property

private lemma rank_image_eq {l n m : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (j : Fin m ↪ Fin n) :
    (R.submatrix id j).rank =
      Module.finrank ℝ (columnSpan R (Finset.univ.image j)) := by
  apply rank_eq_columnSpan
  intro k
  simp

private lemma rank_univ_eq {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ) :
    Module.finrank ℝ (columnSpan R Finset.univ) = R.rank := by
  have h := rank_eq_columnSpan R (id : Fin n → Fin n) Finset.univ
    (by intro k; simp)
  have he : R.submatrix id id = R := by ext; rfl
  rw [he] at h
  exact h.symm

private lemma columnSpan_finrank_le {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (F : Finset (Fin n)) :
    Module.finrank ℝ (columnSpan R F) ≤ F.card := by
  rw [← rank_subtype_eq, matrix_rank_eq_range]
  let A := R.submatrix id (fun x : F => x.1)
  simpa using LinearMap.finrank_range_le A.mulVecLin

private lemma extend_by_zero_mulVec {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (F : Finset (Fin n)) (v : F → ℝ) :
    R *ᵥ (fun j => if h : j ∈ F then v ⟨j, h⟩ else 0) =
      R.submatrix id (fun x : F => x.1) *ᵥ v := by
  ext i
  let u := fun j => if h : j ∈ F then v ⟨j, h⟩ else 0
  change (∑ j : Fin n, R i j * u j) = ∑ j : F, R i j.1 * v j
  calc
    _ = ∑ j ∈ F, R i j * u j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ F)
      intro j _ hj
      simp [u, hj]
    _ = ∑ j : F, R i j.1 * u j.1 := by
      simpa using (Finset.sum_attach F (fun j => R i j * u j)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simp [u, j.property]

private lemma independent_of_lambda_pos {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j) {F : Finset (Fin n)}
    (hp : 0 < lambdaF R γ F) :
    Module.finrank ℝ (columnSpan R F) = F.card := by
  let A := R.submatrix id (fun x : F => x.1)
  have hk : LinearMap.ker A.mulVecLin = ⊥ := by
    apply bot_unique
    intro v hv
    have hz : A *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    let u := fun j => if h : j ∈ F then v ⟨j, h⟩ else 0
    have hs : supportedOn F u := by
      intro j hj
      simp [u, hj]
    have hu : u = 0 := by
      by_contra hne
      have hm : R *ᵥ u = 0 := (extend_by_zero_mulVec R F v).trans hz
      have h := lambda_le_mul R hγ hne hs
      rw [hm] at h
      have hzero : euclidNormSq (0 : Fin l → ℝ) = 0 := by simp [euclidNormSq]
      rw [hzero] at h
      exact (not_lt_of_ge h) (mul_pos hp (energy_pos hγ hne hs))
    rw [Submodule.mem_bot]
    ext j
    have h := congrFun hu j.1
    simpa [u, j.property] using h
  rw [← rank_subtype_eq, matrix_rank_eq_range]
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hk] at h
  simpa using h

private lemma extend_independent_columns {l n : ℕ}
    (R : Matrix (Fin l) (Fin n) ℝ) (hR : R.rank = l)
    {F : Finset (Fin n)} (hF : Module.finrank ℝ (columnSpan R F) = F.card) :
    ∃ B : Finset (Fin n), F ⊆ B ∧ B.card = l ∧
      Module.finrank ℝ (columnSpan R B) = l := by
  let C := (Finset.univ : Finset (Fin n)).powerset.filter
    (fun B => F ⊆ B ∧ Module.finrank ℝ (columnSpan R B) = B.card)
  have hFC : F ∈ C := by
    simp [C, hF]
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image C Finset.card ⟨F, hFC⟩
  obtain ⟨hFB, hdim⟩ := (Finset.mem_filter.mp hB).2
  have hall : ∀ j, col R j ∈ columnSpan R B := by
    intro j
    by_contra hj
    have hjB : j ∉ B := fun h => hj (col_mem_span R h)
    have hlt : columnSpan R B < columnSpan R (insert j B) := by
      refine lt_of_le_of_ne (columnSpan_mono R (Finset.subset_insert j B)) ?_
      intro he
      apply hj
      rw [he]
      exact col_mem_span R (Finset.mem_insert_self _ _)
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    have hle := columnSpan_finrank_le R (insert j B)
    have hcard := Finset.card_insert_of_notMem hjB
    have he : Module.finrank ℝ (columnSpan R (insert j B)) = (insert j B).card := by
      omega
    have hm : insert j B ∈ C := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        hFB.trans (Finset.subset_insert j B), he⟩
    have := hmax (insert j B) hm
    omega
  have he : columnSpan R B = columnSpan R Finset.univ := by
    apply le_antisymm (columnSpan_mono R (Finset.subset_univ _))
    apply Submodule.span_le.mpr
    rintro _ ⟨j, _, rfl⟩
    exact hall j
  have hd : Module.finrank ℝ (columnSpan R B) = l := by
    rw [he, rank_univ_eq, hR]
  exact ⟨B, hFB, hdim.symm.trans hd, hd⟩

private def timePrefix {n : ℕ} (F : Finset (Fin n)) (t : Fin n → ℕ)
    (j : Fin n) : Finset (Fin n) :=
  F.filter (fun k => t k ≤ t j)

private noncomputable def timeCost {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (γ : Fin n → ℝ) (F : Finset (Fin n)) (t : Fin n → ℕ) : ℝ :=
  ∑ j ∈ F, γ j * lambdaF R γ (timePrefix F t j)

private lemma timePrefix_self {n : ℕ} {F : Finset (Fin n)} (t : Fin n → ℕ)
    {j : Fin n} (hj : j ∈ F) : j ∈ timePrefix F t j :=
  Finset.mem_filter.mpr ⟨hj, le_rfl⟩

private lemma timePrefix_mono {n : ℕ} (F : Finset (Fin n)) (t : Fin n → ℕ)
    {i j : Fin n} (h : t i ≤ t j) : timePrefix F t i ⊆ timePrefix F t j := by
  intro k hk
  obtain ⟨hkF, hki⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hkF, hki.trans h⟩

private lemma timeCost_nonneg {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j) (F : Finset (Fin n)) (t : Fin n → ℕ) :
    0 ≤ timeCost R γ F t :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hγ j).le (lambda_nonneg R hγ _))

private lemma timeCost_restrict {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    {F B : Finset (Fin n)} (t : Fin n → ℕ) (hBF : B ⊆ F)
    (hzero : ∀ j ∈ F, j ∉ B → lambdaF R γ (timePrefix F t j) = 0) :
    timeCost R γ F t ≤ timeCost R γ B t := by
  unfold timeCost
  calc
    _ = ∑ j ∈ B, γ j * lambdaF R γ (timePrefix F t j) := by
      symm
      apply Finset.sum_subset hBF
      intro j hj hjB
      rw [hzero j hj hjB, mul_zero]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hγ j).le
      apply lambda_antitone R hγ ⟨j, timePrefix_self t hj⟩
      intro k hk
      obtain ⟨hkB, hkj⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hBF hkB, hkj⟩

private lemma timeCost_basis_set {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (hR : R.rank = l) {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    (t : Fin n → ℕ) :
    ∃ B : Finset (Fin n), B.card = l ∧ Module.finrank ℝ (columnSpan R B) = l ∧
      timeCost R γ Finset.univ t ≤ timeCost R γ B t := by
  let F := (Finset.univ : Finset (Fin n)).filter
    (fun j => 0 < lambdaF R γ (timePrefix Finset.univ t j))
  have hi : Module.finrank ℝ (columnSpan R F) = F.card := by
    by_cases hF : F.Nonempty
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image F t hF
      have hp := (Finset.mem_filter.mp hj).2
      have he : F = timePrefix Finset.univ t j := by
        ext k
        constructor
        · intro hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax k hk⟩
        · intro hk
          have hkj := (Finset.mem_filter.mp hk).2
          have hle := lambda_antitone R hγ
            ⟨k, timePrefix_self t (Finset.mem_univ k)⟩
            (timePrefix_mono Finset.univ t hkj)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.trans_le hle⟩
      rw [he]
      exact independent_of_lambda_pos R hγ hp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
      exact le_antisymm (columnSpan_finrank_le R ∅) (by simp)
  obtain ⟨B, hFB, hc, hd⟩ := extend_independent_columns R hR hi
  refine ⟨B, hc, hd, timeCost_restrict R hγ t (Finset.subset_univ B) ?_⟩
  intro j hj hjB
  apply le_antisymm _ (lambda_nonneg R hγ _)
  exact le_of_not_gt (fun hp => hjB (hFB (Finset.mem_filter.mpr ⟨hj, hp⟩)))

private lemma enumerate_by_time {n m : ℕ} (F : Finset (Fin n)) (t : Fin n → ℕ)
    (hc : F.card = m) (ht : Set.InjOn t (F : Set (Fin n))) :
    ∃ j : Fin m ↪ Fin n, Finset.univ.image j = F ∧
      ∀ i k, t (j i) ≤ t (j k) ↔ i ≤ k := by
  have hcard : (F.image t).card = m := (Finset.card_image_iff.mpr ht).trans hc
  let e := (F.image t).orderIsoOfFin hcard
  have hex : ∀ i : Fin m, ∃ k ∈ F, t k = (e i).1 := by
    intro i
    exact Finset.mem_image.mp (e i).property
  choose f hf htf using hex
  have hinj : Function.Injective f := by
    intro i k hik
    apply e.injective
    apply Subtype.ext
    rw [← htf, ← htf, hik]
  let j : Fin m ↪ Fin n := ⟨f, hinj⟩
  refine ⟨j, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact hf i
    · rw [Finset.card_image_of_injective _ j.injective, hc]
      simp
  · intro i k
    change t (f i) ≤ t (f k) ↔ _
    rw [htf, htf]
    exact e.le_iff_le

private lemma timePrefix_image {n m : ℕ} (j : Fin m ↪ Fin n) (t : Fin n → ℕ)
    (ht : ∀ i k, t (j i) ≤ t (j k) ↔ i ≤ k) (i : Fin m) :
    timePrefix (Finset.univ.image j) t (j i) = embPrefix j i := by
  ext k
  constructor
  · intro hk
    obtain ⟨hk, hki⟩ := Finset.mem_filter.mp hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, (ht a i).mp hki⟩, rfl⟩
  · intro hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨ha, hai⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, (ht a i).mpr hai⟩

private lemma timeCost_ordered {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (γ : Fin n → ℝ) (j : Fin l ↪ Fin n) (t : Fin n → ℕ)
    (ht : ∀ i k, t (j i) ≤ t (j k) ↔ i ≤ k) :
    timeCost R γ (Finset.univ.image j) t = orderedBasisCost R γ j := by
  unfold timeCost orderedBasisCost
  rw [Finset.sum_image j.injective.injOn]
  apply Finset.sum_congr rfl
  intro i _
  rw [timePrefix_image j t ht]

private lemma nested_bdd {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (γ : Fin n → ℝ) :
    BddAbove {s : ℝ | ∃ j : Fin l ↪ Fin n,
      (R.submatrix id j).rank = l ∧ s = orderedBasisCost R γ j} := by
  apply (Set.finite_range (orderedBasisCost R γ)).bddAbove.mono
  rintro _ ⟨j, _, rfl⟩
  exact ⟨j, rfl⟩

private lemma ordered_le_nested {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (γ : Fin n → ℝ) (j : Fin l ↪ Fin n) (hj : (R.submatrix id j).rank = l) :
    orderedBasisCost R γ j ≤ nestedRoundingCost R γ :=
  le_csSup (nested_bdd R γ) ⟨j, hj, rfl⟩

private lemma timeCost_le_nested {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (hR : R.rank = l) {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    (t : Fin n → ℕ) (ht : Function.Injective t) :
    timeCost R γ Finset.univ t ≤ nestedRoundingCost R γ := by
  obtain ⟨B, hc, hd, hle⟩ := timeCost_basis_set R hR hγ t
  obtain ⟨j, hj, ho⟩ := enumerate_by_time B t hc ht.injOn
  have hr : (R.submatrix id j).rank = l := by
    rw [rank_image_eq, hj, hd]
  apply hle.trans
  rw [← hj, timeCost_ordered R γ j t ho]
  exact ordered_le_nested R γ j hr

private lemma nested_nonempty {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (hR : R.rank = l) (γ : Fin n → ℝ) :
    {s : ℝ | ∃ j : Fin l ↪ Fin n,
      (R.submatrix id j).rank = l ∧ s = orderedBasisCost R γ j}.Nonempty := by
  obtain ⟨B, _, hc, hd⟩ := extend_independent_columns R hR
    (F := ∅) (le_antisymm (columnSpan_finrank_le R ∅) (by simp))
  obtain ⟨j, hj, _⟩ := enumerate_by_time B Fin.val hc Fin.val_injective.injOn
  refine ⟨_, j, ?_, rfl⟩
  rw [rank_image_eq, hj, hd]

private lemma timeCost_insert_last {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (γ : Fin n → ℝ) (F : Finset (Fin n)) (j : Fin n) (hj : j ∈ F)
    (t : Fin n → ℕ) (ht : Set.InjOn t (↑(F.erase j) : Set (Fin n))) :
    ∃ t' : Fin n → ℕ, Set.InjOn t' (F : Set (Fin n)) ∧
      timeCost R γ F t' = timeCost R γ (F.erase j) t + γ j * lambdaF R γ F := by
  let M := (F.erase j).sup t + 1
  let t' := fun k => if k = j then M else t k
  have hlt : ∀ k ∈ F.erase j, t k < M := by
    intro k hk
    exact Nat.lt_succ_of_le (Finset.le_sup (f := t) hk)
  have hne : ∀ k ∈ F.erase j, t' k = t k := by
    intro k hk
    simp [t', (Finset.mem_erase.mp hk).1]
  have htj : t' j = M := by simp [t']
  have htop : timePrefix F t' j = F := by
    ext k
    simp only [timePrefix, Finset.mem_filter, and_iff_left_iff_imp]
    intro hk
    by_cases h : k = j
    · subst k
      exact le_rfl
    · have hk' := Finset.mem_erase.mpr ⟨h, hk⟩
      rw [hne k hk', htj]
      exact (hlt k hk').le
  have hp : ∀ k ∈ F.erase j,
      timePrefix F t' k = timePrefix (F.erase j) t k := by
    intro k hk
    ext i
    simp only [timePrefix, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hi, hik⟩
      have hij : i ≠ j := by
        intro e
        subst i
        rw [htj, hne k hk] at hik
        exact (not_le_of_gt (hlt k hk)) hik
      rw [hne i (Finset.mem_erase.mpr ⟨hij, hi⟩), hne k hk] at hik
      exact ⟨⟨hij, hi⟩, hik⟩
    · rintro ⟨⟨hij, hi⟩, hik⟩
      rw [hne i (Finset.mem_erase.mpr ⟨hij, hi⟩), hne k hk]
      exact ⟨hi, hik⟩
  refine ⟨t', ?_, ?_⟩
  · intro a ha b hb hab
    by_cases h1 : a = j
    · subst a
      by_cases h2 : b = j
      · exact h2.symm
      · have hb' := Finset.mem_erase.mpr ⟨h2, hb⟩
        rw [htj, hne b hb'] at hab
        exact False.elim ((hlt b hb').ne hab.symm)
    · have ha' := Finset.mem_erase.mpr ⟨h1, ha⟩
      by_cases h2 : b = j
      · subst b
        rw [hne a ha', htj] at hab
        exact False.elim ((hlt a ha').ne hab)
      · have hb' := Finset.mem_erase.mpr ⟨h2, hb⟩
        rw [hne a ha', hne b hb'] at hab
        exact ht ha' hb' hab
  · unfold timeCost
    rw [← Finset.sum_erase_add _ _ hj, htop]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [hp k hk]

private lemma energy_erase {n : ℕ} (γ : Fin n → ℝ) (F : Finset (Fin n))
    {j : Fin n} (hj : j ∈ F) (y : Fin n → ℝ) (hy : |y j| = 1) :
    energy γ F y = energy γ (F.erase j) y + γ j := by
  have he : y j ^ 2 = 1 := by
    rw [← sq_abs, hy, one_pow]
  unfold energy
  rw [← Finset.sum_erase_add _ _ hj, he, mul_one]

private lemma square_sum_expand {ι : Type} (F : Finset ι) (w x u : ι → ℝ)
    (a : ℝ) :
    (∑ i ∈ F, w i * (x i + a * u i) ^ 2) =
      (∑ i ∈ F, w i * x i ^ 2) +
      a * (∑ i ∈ F, 2 * w i * x i * u i) +
      a ^ 2 * (∑ i ∈ F, w i * u i ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma normSq_expand {m : ℕ} (x u : Fin m → ℝ) (a : ℝ) :
    euclidNormSq (x + a • u) =
      euclidNormSq x + a * (∑ i, 2 * x i * u i) + a ^ 2 * euclidNormSq u := by
  simpa [euclidNormSq] using
    (square_sum_expand Finset.univ (fun _ => 1) x u a)

private lemma energy_expand {n : ℕ} (γ : Fin n → ℝ) (F : Finset (Fin n))
    (x u : Fin n → ℝ) (a : ℝ) :
    energy γ F (x + a • u) =
      energy γ F x + a * (∑ i ∈ F, 2 * γ i * x i * u i) +
        a ^ 2 * energy γ F u := by
  simpa [energy] using (square_sum_expand F γ x u a)

private lemma cube_positive_endpoint {n : ℕ} (F : Finset (Fin n))
    (x u : Fin n → ℝ) (hx : x ∈ signedCube n)
    (hi : ∀ j ∈ F, |x j| < 1) (hu : u ≠ 0) (hs : supportedOn F u) :
    ∃ a : ℝ, 0 < a ∧ x + a • u ∈ signedCube n ∧
      ∃ j ∈ F, |(x + a • u) j| = 1 := by
  let D := F.filter (fun j => u j ≠ 0)
  have hD : D.Nonempty := by
    by_contra h
    apply hu
    ext j
    by_cases hj : j ∈ F
    · by_contra hne
      exact h ⟨j, Finset.mem_filter.mpr ⟨hj, hne⟩⟩
    · exact hs j hj
  let step := fun j => if 0 < u j then (1 - x j) / u j else (-1 - x j) / u j
  obtain ⟨j, hj, hm⟩ := Finset.exists_min_image D step hD
  obtain ⟨hjF, hju⟩ := Finset.mem_filter.mp hj
  have ha : 0 < step j := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hi j hjF)
    unfold step
    split
    next hp => exact div_pos (by linarith) hp
    next hp => exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (le_of_not_gt hp) hju)
  refine ⟨step j, ha, ?_, j, hjF, ?_⟩
  · intro k
    obtain ⟨hlo, hhi⟩ := hx k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
    by_cases hk : u k = 0
    · simpa [hk] using (show -1 ≤ x k ∧ x k ≤ 1 from ⟨hlo, hhi⟩)
    have hkF : k ∈ F := by
      by_contra h
      exact hk (hs k h)
    have hle := hm k (Finset.mem_filter.mpr ⟨hkF, hk⟩)
    by_cases hp : 0 < u k
    · have he : step k = (1 - x k) / u k := if_pos hp
      rw [he] at hle
      have hh := (le_div_iff₀ hp).mp hle
      constructor
      · linarith [mul_pos ha hp]
      · linarith
    · have hn : u k < 0 := lt_of_le_of_ne (le_of_not_gt hp) hk
      have he : step k = (-1 - x k) / u k := if_neg hp
      rw [he] at hle
      have hh := (le_div_iff_of_neg hn).mp hle
      constructor
      · linarith
      · linarith [mul_neg_of_pos_of_neg ha hn]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold step
    split
    next hp =>
      rw [div_mul_cancel₀ _ hju]
      have he : x j + (1 - x j) = 1 := by ring
      rw [he, abs_one]
    next hp =>
      rw [div_mul_cancel₀ _ hju]
      have he : x j + (-1 - x j) = -1 := by ring
      rw [he, abs_neg, abs_one]

private noncomputable def roundingPotential {l n : ℕ}
    (R : Matrix (Fin l) (Fin n) ℝ) (γ : Fin n → ℝ) (F : Finset (Fin n))
    (x y : Fin n → ℝ) : ℝ :=
  euclidNormSq (R *ᵥ (y - x)) - lambdaF R γ F * energy γ F y

private lemma potential_affine {l n : ℕ}
    (R : Matrix (Fin l) (Fin n) ℝ) (γ : Fin n → ℝ) (F : Finset (Fin n))
    (x y u : Fin n → ℝ)
    (he : euclidNormSq (R *ᵥ u) = lambdaF R γ F * energy γ F u) :
    ∃ d : ℝ, ∀ a : ℝ,
      roundingPotential R γ F x (y + a • u) =
        roundingPotential R γ F x y + a * d := by
  refine ⟨(∑ i, 2 * (R *ᵥ (y - x)) i * (R *ᵥ u) i) -
    lambdaF R γ F * (∑ i ∈ F, 2 * γ i * y i * u i), ?_⟩
  intro a
  unfold roundingPotential
  rw [add_sub_right_comm, Matrix.mulVec_add, Matrix.mulVec_smul,
    normSq_expand, energy_expand, he]
  ring

private lemma rounding_step {l n : ℕ}
    (R : Matrix (Fin l) (Fin n) ℝ) {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    (F : Finset (Fin n)) (hF : F.Nonempty) (x y : Fin n → ℝ)
    (hy : y ∈ signedCube n) :
    ∃ z : Fin n → ℝ, z ∈ signedCube n ∧
      (∀ k, k ∉ F ∨ |y k| = 1 → z k = y k) ∧
      (∃ j ∈ F, |z j| = 1) ∧
      roundingPotential R γ F x z ≤ roundingPotential R γ F x y := by
  by_cases h : ∃ j ∈ F, |y j| = 1
  · exact ⟨y, hy, fun _ _ => rfl, h, le_rfl⟩
  have hi : ∀ j ∈ F, |y j| < 1 := by
    intro j hj
    exact lt_of_le_of_ne (abs_le.mpr (hy j)) (fun he => h ⟨j, hj, he⟩)
  obtain ⟨u, hu, hs, he⟩ := lambda_direction R hγ hF
  obtain ⟨d, hd⟩ := potential_affine R γ F x y u he
  have hfixed : ∀ a : ℝ, ∀ k, k ∉ F ∨ |y k| = 1 → (y + a • u) k = y k := by
    intro a k hk
    have hkF : k ∉ F := by
      rcases hk with hk | hk
      · exact hk
      · exact fun hkF => h ⟨k, hkF, hk⟩
    simp [hs k hkF]
  by_cases hsign : d ≤ 0
  · obtain ⟨a, ha, hc, hj⟩ := cube_positive_endpoint F y u hy hi hu hs
    refine ⟨y + a • u, hc, hfixed a, hj, ?_⟩
    rw [hd]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le hsign)
  · have hs' : supportedOn F (-u) := by
      intro k hk
      simp [hs k hk]
    obtain ⟨a, ha, hc, hj⟩ :=
      cube_positive_endpoint F y (-u) hy hi (neg_ne_zero.mpr hu) hs'
    have he' : y + a • (-u) = y + (-a) • u := by
      rw [smul_neg, neg_smul]
    rw [he'] at hc hj
    refine ⟨y + (-a) • u, hc, hfixed (-a), hj, ?_⟩
    rw [hd]
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (le_of_not_ge hsign))

private lemma abs_one_sign {a : ℝ} (ha : |a| = 1) : a = -1 ∨ a = 1 := by
  rcases le_total 0 a with h | h
  · right
    rwa [abs_of_nonneg h] at ha
  · left
    rw [abs_of_nonpos h] at ha
    linarith

private lemma rounding_induction {l n : ℕ}
    (R : Matrix (Fin l) (Fin n) ℝ) {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    (x : Fin n → ℝ) (F : Finset (Fin n)) :
    ∀ y : Fin n → ℝ, y ∈ signedCube n → ∀ a : ℝ,
      (F.Nonempty → a ≤ lambdaF R γ F) →
      ∃ (s : Fin n → ℝ) (t : Fin n → ℕ),
        (∀ j ∈ F, s j = -1 ∨ s j = 1) ∧
        (∀ j, j ∉ F ∨ |y j| = 1 → s j = y j) ∧
        Set.InjOn t (F : Set (Fin n)) ∧
        euclidNormSq (R *ᵥ (s - x)) ≤
          euclidNormSq (R *ᵥ (y - x)) + timeCost R γ F t - a * energy γ F y := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro y hy a ha
    by_cases hF : F.Nonempty
    · obtain ⟨z, hz, hfix, ⟨j, hj, hjz⟩, hpot⟩ := rounding_step R hγ F hF x y hy
      have hsub : F.erase j ⊂ F := Finset.erase_ssubset hj
      have hlam : (F.erase j).Nonempty →
          lambdaF R γ F ≤ lambdaF R γ (F.erase j) :=
        fun h => lambda_antitone R hγ h (Finset.erase_subset j F)
      obtain ⟨s, t, hsign, hsf, ht, hbound⟩ :=
        ih (F.erase j) hsub z hz (lambdaF R γ F) hlam
      obtain ⟨t', ht', hcost⟩ := timeCost_insert_last R γ F j hj t ht
      refine ⟨s, t', ?_, ?_, ht', ?_⟩
      · intro k hk
        by_cases he : k = j
        · subst k
          rw [hsf j (Or.inr hjz)]
          exact abs_one_sign hjz
        · exact hsign k (Finset.mem_erase.mpr ⟨he, hk⟩)
      · intro k hk
        have hzk := hfix k hk
        have hk' : k ∉ F.erase j ∨ |z k| = 1 := by
          rcases hk with hk | hk
          · exact Or.inl (fun h => hk (Finset.mem_erase.mp h).2)
          · exact Or.inr (by rw [hzk, hk])
        exact (hsf k hk').trans hzk
      · have he := energy_erase γ F hj z hjz
        have hmul := mul_le_mul_of_nonneg_right (ha hF) (energy_nonneg hγ F y)
        unfold roundingPotential at hpot
        rw [he, mul_add] at hpot
        rw [hcost]
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
      refine ⟨y, Fin.val, ?_, fun _ _ => rfl, Fin.val_injective.injOn, ?_⟩
      · simp
      · simp [timeCost, energy]

/-- **Lemma 2.1 (Weighted martingale rounding).**
For any rank-`l` matrix `R ∈ ℝ^{l × n}` (`l ≥ 1`), positive weights `γ_j > 0`, and
`x ∈ [-1, 1]^n`, there exists a sign word `s ∈ {-1, 1}^n` agreeing with `x` on every
coordinate with `|x_j| = 1` and satisfying `‖R(s - x)‖^2 ≤ M`. -/
theorem lem_rounding {l n : ℕ} (hl : 1 ≤ l) (R : Matrix (Fin l) (Fin n) ℝ)
    (hR : R.rank = l) (γ : Fin n → ℝ) (hγ : ∀ j, 0 < γ j)
    (x : Fin n → ℝ) (hx : x ∈ signedCube n) :
    ∃ s : Fin n → ℝ,
      (∀ j, s j = -1 ∨ s j = 1) ∧
      (∀ j, |x j| = 1 → s j = x j) ∧
      euclidNormSq (R *ᵥ (s - x)) ≤ nestedRoundingCost R γ := by
  obtain ⟨s, t, hs, hf, ht, hb⟩ :=
    rounding_induction R hγ x Finset.univ x hx 0 (fun _ => lambda_nonneg R hγ _)
  have hinj : Function.Injective t :=
    fun i j hij => ht (Finset.mem_univ i) (Finset.mem_univ j) hij
  refine ⟨s, fun j => hs j (Finset.mem_univ j), fun j hj => hf j (Or.inr hj), ?_⟩
  apply le_trans _ (timeCost_le_nested R hR hγ t hinj)
  simpa [euclidNormSq] using hb

/-- Prefix `{σ 0, ..., σ i}` of a permutation `σ : Equiv.Perm (Fin n)`. -/
def permPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter (fun k : Fin n => k ≤ i)).image σ

/-- Permutation cost `∑_{i=0}^{n-1} γ_{σ(i)} λ({σ(0), ..., σ(i)})`. -/
noncomputable def permRoundingCost {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ) (γ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, γ (σ i) * lambdaF R γ (permPrefix σ i)

private lemma timeCost_perm {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (γ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (t : Fin n → ℕ)
    (ht : ∀ i k, t (σ i) ≤ t (σ k) ↔ i ≤ k) :
    timeCost R γ Finset.univ t = permRoundingCost R γ σ := by
  have he : Finset.univ.image σ.toEmbedding = Finset.univ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact σ.surjective k
  have hp : ∀ i, timePrefix Finset.univ t (σ i) = permPrefix σ i := by
    intro i
    have h := timePrefix_image σ.toEmbedding t ht i
    rw [he] at h
    exact h
  unfold timeCost permRoundingCost
  calc
    _ = ∑ k ∈ Finset.univ.image σ.toEmbedding,
          γ k * lambdaF R γ (timePrefix Finset.univ t k) := by rw [he]
    _ = _ := by
      rw [Finset.sum_image σ.toEmbedding.injective.injOn]
      apply Finset.sum_congr rfl
      intro i _
      change γ (σ i) * lambdaF R γ (timePrefix Finset.univ t (σ i)) = _
      rw [hp]

private lemma perm_le_nested {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    (hR : R.rank = l) {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j)
    (σ : Equiv.Perm (Fin n)) :
    permRoundingCost R γ σ ≤ nestedRoundingCost R γ := by
  let t := fun j => (σ.symm j).val
  have ht : Function.Injective t := Fin.val_injective.comp σ.symm.injective
  have ho : ∀ i k, t (σ i) ≤ t (σ k) ↔ i ≤ k := by
    intro i k
    simp only [t, Equiv.symm_apply_apply] <;> rfl
  rw [← timeCost_perm R γ σ t ho]
  exact timeCost_le_nested R hR hγ t ht

private lemma embedding_time {l n : ℕ} (j : Fin l ↪ Fin n) :
    ∃ t : Fin n → ℕ, Function.Injective t ∧
      (∀ i, t (j i) = i.val) ∧
      (∀ k, k ∉ Finset.univ.image j → l ≤ t k) := by
  let t := fun k : Fin n =>
    if h : ∃ i, j i = k then (Classical.choose h).val else l + k.val
  have hin : ∀ i, t (j i) = i.val := by
    intro i
    have h : ∃ a, j a = j i := ⟨i, rfl⟩
    have he := j.injective (Classical.choose_spec h)
    simp [t, h, he]
  have hout : ∀ k, k ∉ Finset.univ.image j → t k = l + k.val := by
    intro k hk
    have h : ¬ ∃ i, j i = k := by simpa using hk
    simp [t, h]
  refine ⟨t, ?_, hin, fun k hk => by rw [hout k hk]; omega⟩
  intro a b hab
  by_cases ha : a ∈ Finset.univ.image j
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rw [hin] at hab
    by_cases hb : b ∈ Finset.univ.image j
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
      rw [hin] at hab
      exact congrArg j (Fin.ext hab)
    · rw [hout b hb] at hab
      omega
  · rw [hout a ha] at hab
    by_cases hb : b ∈ Finset.univ.image j
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
      rw [hin] at hab
      omega
    · rw [hout b hb] at hab
      exact Fin.ext (Nat.add_left_cancel hab)

private lemma ordered_le_some_perm {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j) (j : Fin l ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), orderedBasisCost R γ j ≤ permRoundingCost R γ σ := by
  obtain ⟨t, ht, hin, hout⟩ := embedding_time j
  obtain ⟨e, he, ho⟩ := enumerate_by_time (Finset.univ : Finset (Fin n))
    t (by simp : (Finset.univ : Finset (Fin n)).card = n) ht.injOn
  have hsurj : Function.Surjective e := by
    intro k
    have hk : k ∈ Finset.univ.image e := by rw [he]; simp
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hk
    exact ⟨i, hi⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective e ⟨e.injective, hsurj⟩
  have hσ : ∀ i k, t (σ i) ≤ t (σ k) ↔ i ≤ k := ho
  have hj : ∀ i k, t (j i) ≤ t (j k) ↔ i ≤ k := by
    intro i k
    rw [hin, hin]
    rfl
  let B := Finset.univ.image j
  have hp : ∀ k ∈ B, timePrefix B t k = timePrefix Finset.univ t k := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    ext a
    simp only [timePrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro ha
      refine ⟨?_, ha⟩
      by_contra h
      have hlo := hout a h
      rw [hin] at ha
      omega
  refine ⟨σ, ?_⟩
  rw [← timeCost_perm R γ σ t hσ, ← timeCost_ordered R γ j t hj]
  change timeCost R γ B t ≤ _
  unfold timeCost
  calc
    _ = ∑ k ∈ B, γ k * lambdaF R γ (timePrefix Finset.univ t k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hp k hk]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      intro k _ _
      exact mul_nonneg (hγ k).le (lambda_nonneg R hγ _)

/-- **Lemma 2.1 (Permutation identity).**
When `R` has rank `l ≥ 1` and `γ_j > 0`, `nestedRoundingCost R γ` equals the maximum of
`permRoundingCost R γ σ` over all permutations `σ : Equiv.Perm (Fin n)`. -/
theorem nestedRoundingCost_eq_perm_max {l n : ℕ} (hl : 1 ≤ l) (R : Matrix (Fin l) (Fin n) ℝ)
    (hR : R.rank = l) (γ : Fin n → ℝ) (hγ : ∀ j, 0 < γ j) :
    nestedRoundingCost R γ =
      sSup (Set.range (fun σ : Equiv.Perm (Fin n) => permRoundingCost R γ σ)) := by
  apply le_antisymm
  · apply csSup_le (nested_nonempty R hR γ)
    rintro _ ⟨j, _, rfl⟩
    obtain ⟨σ, hσ⟩ := ordered_le_some_perm R hγ j
    exact hσ.trans (le_csSup (Set.finite_range _).bddAbove ⟨σ, rfl⟩)
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨σ, rfl⟩
    exact perm_le_nested R hR hγ σ

private lemma lambda_lower_eventually {l n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ j, 0 < γ j) (F : Finset (Fin n)) (hF : F.Nonempty)
    (R : Matrix (Fin l) (Fin n) ℝ) (a : ℝ) (ha : a < lambdaF R γ F) :
    ∀ᶠ A in nhds R, a < lambdaF A γ F := by
  let W := {p : Matrix (Fin l) (Fin n) ℝ × (Fin n → ℝ) |
    a * energy γ F p.2 < euclidNormSq (p.1 *ᵥ p.2)}
  have hw : IsOpen W := by
    exact isOpen_lt (continuous_const.mul ((continuous_energy γ F).comp continuous_snd))
      continuous_normSq_mulVec
  have hsub : ({R} : Set (Matrix (Fin l) (Fin n) ℝ)) ×ˢ directionSphere F ⊆ W := by
    rintro ⟨A, u⟩ ⟨hA, hu⟩
    have he : A = R := hA
    subst A
    exact (mul_lt_mul_of_pos_right ha (energy_pos hγ (direction_ne_zero hu) hu.1)).trans_le
      (lambda_le_mul R hγ (direction_ne_zero hu) hu.1)
  obtain ⟨U, V, hU, _, hRU, hFV, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (directionSphere_compact F) hw hsub
  filter_upwards [hU.mem_nhds (hRU (Set.mem_singleton R))] with A hA
  obtain ⟨u, hu, he⟩ := lambda_minimum A hγ hF
  have hlt : a * energy γ F u < euclidNormSq (A *ᵥ u) :=
    huv (show (A, u) ∈ U ×ˢ V from ⟨hA, hFV hu⟩)
  rw [he] at hlt
  exact (mul_lt_mul_iff_of_pos_right (energy_pos hγ (direction_ne_zero hu) hu.1)).mp hlt

private lemma lambda_upper_eventually {l n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ j, 0 < γ j) (F : Finset (Fin n)) (hF : F.Nonempty)
    (R : Matrix (Fin l) (Fin n) ℝ) (b : ℝ) (hb : lambdaF R γ F < b) :
    ∀ᶠ A in nhds R, lambdaF A γ F < b := by
  obtain ⟨u, hu, he⟩ := lambda_minimum R hγ hF
  have hp := energy_pos hγ (direction_ne_zero hu) hu.1
  have hc : Continuous (fun A : Matrix (Fin l) (Fin n) ℝ => euclidNormSq (A *ᵥ u)) :=
    continuous_normSq_mulVec.comp (continuous_id.prodMk continuous_const)
  have hlt : euclidNormSq (R *ᵥ u) < b * energy γ F u := by
    rw [he]
    exact mul_lt_mul_of_pos_right hb hp
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with A hA
  exact (lambda_le_ray A hγ (direction_ne_zero hu) hu.1).trans_lt
    ((div_lt_iff₀ hp).mpr hA)

/-- **Lemma 2.1 (Continuity of `M`).**
For fixed `γ_j > 0`, `R ↦ lambdaF R γ F` is continuous in `R` for every nonempty `F`, and
`R ↦ sSup (range (permRoundingCost R γ))` is continuous in `R` (hence `nestedRoundingCost R γ`
depends continuously on `R` on the open set of rank-`l` matrices). -/
theorem continuous_lambdaF {l n : ℕ} (γ : Fin n → ℝ) (hγ : ∀ j, 0 < γ j)
    (F : Finset (Fin n)) :
    Continuous (fun R : Matrix (Fin l) (Fin n) ℝ => lambdaF R γ F) := by
  by_cases hF : F.Nonempty
  · rw [continuous_iff_continuousAt]
    intro R
    apply tendsto_order.2
    constructor
    · intro a ha
      exact lambda_lower_eventually γ hγ F hF R a ha
    · intro b hb
      exact lambda_upper_eventually γ hγ F hF R b hb
  · simp only [lambdaF, if_neg hF]
    exact continuous_const

private lemma finite_sup_attained {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ i, sSup (Set.range f) = f i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ (le_csSup (Set.finite_range f).bddAbove ⟨i, rfl⟩)⟩
  apply csSup_le (Set.range_nonempty f)
  rintro _ ⟨j, rfl⟩
  exact hi j (Finset.mem_univ j)

private lemma continuous_finite_sup {X ι : Type} [TopologicalSpace X]
    [Fintype ι] [Nonempty ι] (f : X → ι → ℝ)
    (hf : ∀ i, Continuous (fun x => f x i)) :
    Continuous (fun x => sSup (Set.range (f x))) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨i, hi⟩ := finite_sup_attained (f x)
    have hax : a < f x i := by rw [← hi]; exact ha
    filter_upwards [(hf i).continuousAt.eventually (lt_mem_nhds hax)] with y hy
    exact lt_of_lt_of_le hy (le_csSup (Set.finite_range (f y)).bddAbove ⟨i, rfl⟩)
  · intro b hb
    have h : ∀ i, ∀ᶠ y in nhds x, f y i < b := by
      intro i
      have hxb : f x i < b :=
        (le_csSup (Set.finite_range (f x)).bddAbove ⟨i, rfl⟩).trans_lt hb
      exact (hf i).continuousAt.eventually (gt_mem_nhds hxb)
    filter_upwards [Filter.eventually_all.mpr h] with y hy
    obtain ⟨i, hi⟩ := finite_sup_attained (f y)
    change sSup (Set.range (f y)) < b
    rw [hi]
    exact hy i

theorem continuous_permRoundingCost_sup {l n : ℕ} (hn : 1 ≤ n) (γ : Fin n → ℝ) (hγ : ∀ j, 0 < γ j) :
    Continuous (fun R : Matrix (Fin l) (Fin n) ℝ =>
      sSup (Set.range (fun σ : Equiv.Perm (Fin n) => permRoundingCost R γ σ))) := by
  apply continuous_finite_sup (fun R : Matrix (Fin l) (Fin n) ℝ =>
    fun σ : Equiv.Perm (Fin n) => permRoundingCost R γ σ)
  intro σ
  unfold permRoundingCost
  suffices h : ∀ S : Finset (Fin n),
      Continuous (fun R : Matrix (Fin l) (Fin n) ℝ =>
        ∑ i ∈ S, γ (σ i) * lambdaF R γ (permPrefix σ i)) from
    h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (continuous_const.mul
      (continuous_lambdaF γ hγ (permPrefix σ i))).add ih

private lemma indep_bdd {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ) :
    BddAbove {s : ℝ | ∃ F : Finset (Fin n),
      (R.submatrix id (fun x : F => x.1)).rank = F.card ∧
      s = ∑ j ∈ F, euclidNormSq (col R j)} := by
  apply (Set.finite_range (fun F : Finset (Fin n) =>
    ∑ j ∈ F, euclidNormSq (col R j))).bddAbove.mono
  rintro _ ⟨F, _, rfl⟩
  exact ⟨F, rfl⟩

private lemma ordered_le_indep {l n : ℕ} (R : Matrix (Fin l) (Fin n) ℝ)
    {γ : Fin n → ℝ} (hγ : ∀ j, 0 < γ j) (j : Fin l ↪ Fin n)
    (hj : (R.submatrix id j).rank = l) :
    orderedBasisCost R γ j ≤ indepRoundingCost R := by
  let F := Finset.univ.image j
  have hc : F.card = l := by
    unfold F
    rw [Finset.card_image_of_injective _ j.injective]
    simp
  have hr : (R.submatrix id (fun x : F => x.1)).rank = F.card := by
    rw [rank_subtype_eq, hc]
    rw [rank_image_eq] at hj
    exact hj
  calc
    orderedBasisCost R γ j ≤ ∑ i : Fin l, euclidNormSq (col R (j i)) := by
      apply Finset.sum_le_sum
      intro i _
      apply lambda_single_bound R hγ
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, le_rfl⟩, rfl⟩
    _ = ∑ k ∈ F, euclidNormSq (col R k) := by
      unfold F
      rw [Finset.sum_image j.injective.injOn]
    _ ≤ indepRoundingCost R := le_csSup (indep_bdd R) ⟨F, hr, rfl⟩

/-- **Equation (1.3):** `nestedRoundingCost R γ ≤ indepRoundingCost R` whenever `R.rank = l ≥ 1`
and `γ_j > 0`. -/
theorem nestedRoundingCost_le_indepRoundingCost {l n : ℕ} (hl : 1 ≤ l)
    (R : Matrix (Fin l) (Fin n) ℝ) (hR : R.rank = l) (γ : Fin n → ℝ) (hγ : ∀ j, 0 < γ j) :
    nestedRoundingCost R γ ≤ indepRoundingCost R := by
  apply csSup_le (nested_nonempty R hR γ)
  rintro _ ⟨j, hj, rfl⟩
  exact ordered_le_indep R hγ j hj

end CubeSectionIllumination
