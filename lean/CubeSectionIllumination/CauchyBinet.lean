-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Portions of `cauchyBinet` adapted from `physlib`
-- (`QuantumInfo/ForMathlib/Majorization.lean`, Apache-2.0) via `AmoebaRonkin`.
module

public import CubeSectionIllumination.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Cauchy–Binet Formula and Determinantal Basis Sampling

Proves:
- `cauchyBinet`: `det (A * B) = ∑_{S : |S| = m} det(A[:, S]) * det(B[S, :])`,
- `det_one_sub_vecMulVec`: matrix determinant lemma `det (1 - v vᵀ) = 1 - ‖v‖^2`,
- `detSamplingPMF`: for `V ∈ ℝ^{l × n}` with `V Vᵀ = I_l`, the weights
  `μ(F) = (det V_F)^2` on `l`-subsets `F` sum to `1`, are supported on rank-`l` submatrices,
  and have exact marginal inclusion probabilities `∑_{F ∋ j} μ(F) = ‖v_j‖^2 = a_j`.
-/

open Matrix Finset BigOperators

@[expose] public section

namespace CubeSectionIllumination

set_option maxHeartbeats 400000 in
/-- **Cauchy–Binet formula** for rectangular matrices over any commutative ring `R`:
if `A` is `m × n` and `B` is `n × m`, then
`det(A * B) = ∑_{S : |S| = m} det(A[:, S]) * det(B[S, :])`. -/
theorem cauchyBinet {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    {R : Type*} [CommRing R]
    (A : Matrix (Fin m) n R) (B : Matrix n (Fin m) R) :
    (A * B).det = ∑ S : {S : Finset n // S.card = m},
      (A.submatrix id (S.1.orderEmbOfFin S.2)).det *
      (B.submatrix (S.1.orderEmbOfFin S.2) id).det := by
  have h_cauchy_binet : ∀ (A : Matrix (Fin m) n R) (B : Matrix n (Fin m) R),
      Matrix.det (A * B) =
        ∑ σ : Fin m → n, (∏ i, A i (σ i)) * Matrix.det (Matrix.of (fun i j ↦ B (σ i) j)) := by
    simp [Matrix.det_apply']
    simp [Matrix.mul_apply, Finset.mul_sum]
    intro A B; rw [← Finset.sum_comm]; congr; ext x; simp [mul_comm]
    simp only [prod_sum, sum_mul]
    refine Finset.sum_bij (fun f _ => fun i => f (x.symm i) (Finset.mem_univ _)) ?_ ?_ ?_ ?_
    · simp
    · simp only [univ_pi_univ, mem_univ, funext_iff, forall_true_left, forall_const]
      exact fun a₁ a₂ h i => by simpa using h (x i)
    · simp only [mem_univ, univ_pi_univ, exists_const, forall_const]
      exact fun b => ⟨fun i _ => b (x i), by ext i; simp⟩
    · simp only [univ_pi_univ, mem_univ, prod_mul_distrib, prod_attach_univ,
        Equiv.symm_apply_apply, forall_const]
      intro a
      rw [← Equiv.prod_comp x.symm]
      ring_nf
      rw [← Equiv.prod_comp x.symm]
      simp only [mul_comm, mul_assoc]
      conv_rhs => rw [← Equiv.prod_comp x]
      simp [Equiv.symm_apply_apply]
  have h_split :
      ∑ σ : Fin m → n, (∏ i, A i (σ i)) * Matrix.det (Matrix.of (fun i j ↦ B (σ i) j)) =
      ∑ σ : Fin m → n, if Function.Injective σ then
        (∏ i, A i (σ i)) * Matrix.det (Matrix.of (fun i j ↦ B (σ i) j)) else 0 := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with hσ <;> simp_all [Function.Injective]
    obtain ⟨i, j, hij, hne⟩ := hσ
    exact mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq hne (by ext1; simp only [of_apply, hij]))
  have h_group :
      ∑ σ : Fin m → n, (if Function.Injective σ then
        (∏ i, A i (σ i)) * Matrix.det (Matrix.of (fun i j ↦ B (σ i) j)) else 0) =
      ∑ S : {S : Finset n // S.card = m}, ∑ σ : Fin m → n,
        (if Function.Injective σ ∧ Finset.image σ Finset.univ = S.val then
          (∏ i, A i (σ i)) * Matrix.det (Matrix.of (fun i j ↦ B (σ i) j)) else 0) := by
    rw [← Finset.sum_comm, Finset.sum_congr rfl]
    intro σ _
    by_cases hσ : Function.Injective σ
    · simp [hσ]
      rw [Finset.sum_eq_single
        ⟨Finset.image σ Finset.univ, by simp [Finset.card_image_of_injective _ hσ]⟩]
      · simp
      · intro S _ hne
        have hneq : Finset.image σ Finset.univ ≠ S.val := fun h => hne (Subtype.ext h.symm)
        simp [hneq]
      · simp
    · simp [hσ]
  have h_inner : ∀ S : {S : Finset n // S.card = m},
      ∑ σ : Fin m → n, (if Function.Injective σ ∧ Finset.image σ Finset.univ = S.val then
        (∏ i, A i (σ i)) * Matrix.det (Matrix.of (fun i j ↦ B (σ i) j)) else 0) =
      Matrix.det (Matrix.submatrix A id (S.val.orderEmbOfFin S.property)) *
        Matrix.det (Matrix.submatrix B (S.val.orderEmbOfFin S.property) id) := by
    intro S
    have h_inner_sum :
        ∑ σ : Fin m → n, (if Function.Injective σ ∧ Finset.image σ Finset.univ = S.val then
          (∏ i, A i (σ i)) * Matrix.det (Matrix.of (fun i j ↦ B (σ i) j)) else 0) =
        ∑ τ : Equiv.Perm (Fin m),
          (∏ i, A i (S.val.orderEmbOfFin S.property (τ i))) *
            Matrix.det (Matrix.of (fun i j ↦ B (S.val.orderEmbOfFin S.property (τ i)) j)) := by
      have h_filter :
          Finset.filter (fun σ : Fin m → n => Function.Injective σ ∧ Finset.image σ Finset.univ = S.val)
            Finset.univ =
          Finset.image (fun τ : Equiv.Perm (Fin m) => fun i => S.val.orderEmbOfFin S.property (τ i))
            Finset.univ := by
        ext σ
        simp [Finset.mem_image]
        constructor
        · intro hσ
          have hex : ∀ i, ∃ j : Fin m, S.val.orderEmbOfFin S.property j = σ i := by
            intro i
            have hi : σ i ∈ S.val := hσ.2 ▸ Finset.mem_image_of_mem σ (Finset.mem_univ i)
            have h_range : Set.range (S.val.orderEmbOfFin S.property) = (S.val : Set n) := by
              simp [Finset.range_orderEmbOfFin]
            exact h_range.symm.subset hi
          choose a ha using hex
          have ha_inj : Function.Injective a := fun i j hij =>
            hσ.1 (by rw [← ha i, ← ha j, hij])
          exact ⟨Equiv.ofBijective a (Finite.injective_iff_bijective.mp ha_inj),
            funext fun i => ha i⟩
        · rintro ⟨τ, rfl⟩
          refine ⟨(S.val.orderEmbOfFin S.property).injective.comp τ.injective, ?_⟩
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S.val S.property (τ i)
          · intro hx
            have h_range : Set.range (S.val.orderEmbOfFin S.property) = (S.val : Set n) := by
              simp [Finset.range_orderEmbOfFin]
            obtain ⟨j, hj⟩ := h_range.symm.subset hx
            exact ⟨τ.symm j, by simpa using hj⟩
      rw [← Finset.sum_filter, h_filter, Finset.sum_image]
      intro τ₁ _ τ₂ _ hτ
      exact Equiv.ext fun i => (S.val.orderEmbOfFin S.property).injective (congr_fun hτ i)
    rw [h_inner_sum]
    have h_det_perm : ∀ τ : Equiv.Perm (Fin m),
        Matrix.det (Matrix.of (fun i j ↦ B (S.val.orderEmbOfFin S.property (τ i)) j)) =
          Equiv.Perm.sign τ *
            Matrix.det (Matrix.submatrix B (S.val.orderEmbOfFin S.property) id) := by
      intro τ
      have : Matrix.of (fun i j ↦ B (S.val.orderEmbOfFin S.property (τ i)) j) =
          Matrix.submatrix (Matrix.submatrix B (S.val.orderEmbOfFin S.property) id) τ id := by
        ext i j; simp
      rw [this, Matrix.det_permute]
    simp_rw [h_det_perm]
    conv_rhs => rw [← Matrix.det_transpose, Matrix.det_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [transpose_apply, submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
    ring
  rw [h_cauchy_binet, h_split, h_group]
  exact Finset.sum_congr rfl fun S _ => h_inner S

/-- **Matrix determinant lemma** for rank-one perturbation of the identity:
`det (1 - v vᵀ) = 1 - ∑_i v_i^2`. -/
theorem det_one_sub_vecMulVec {l : ℕ} (v : Fin l → ℝ) :
    (1 - Matrix.of fun i j => v i * v j).det = 1 - euclidNormSq v := by
  let vr : Matrix Unit (Fin l) ℝ := Matrix.of fun _ j => v j
  let vc : Matrix (Fin l) Unit ℝ := Matrix.of fun i _ => v i
  let M : Matrix (Unit ⊕ Fin l) (Unit ⊕ Fin l) ℝ := Matrix.fromBlocks 1 vr vc 1
  let L : Matrix (Unit ⊕ Fin l) (Unit ⊕ Fin l) ℝ := Matrix.fromBlocks 1 0 (-vc) 1
  let U : Matrix (Unit ⊕ Fin l) (Unit ⊕ Fin l) ℝ := Matrix.fromBlocks 1 0 (-vc) 1
  have hvc_vr : vc * vr = Matrix.of fun i j => v i * v j := by
    ext i j; simp [vc, vr, Matrix.mul_apply]
  have hvr_vc : vr * vc = Matrix.of fun _ _ => euclidNormSq v := by
    ext _ _; simp [vc, vr, euclidNormSq, Matrix.mul_apply, sq]
  have hLM : L * M = Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) vr 0 (1 - vc * vr) := by
    simp only [L, M, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.zero_mul, add_zero, Matrix.neg_mul, neg_add_cancel]
    congr 1
    rw [sub_eq_add_neg, add_comm]
  have hMU : M * U = Matrix.fromBlocks (1 - vr * vc) vr 0 (1 : Matrix (Fin l) (Fin l) ℝ) := by
    simp only [M, U, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, zero_add, Matrix.mul_neg, add_neg_cancel, sub_eq_add_neg]
  have hdetL : L.det = 1 := by simp [L, Matrix.det_fromBlocks_zero₁₂]
  have hdetLM : (L * M).det = (1 - Matrix.of fun i j => v i * v j).det := by
    rw [hLM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, hvc_vr]
  have hdetMU : (M * U).det = 1 - euclidNormSq v := by
    rw [hMU, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, hvr_vc, Matrix.det_unique]
    simp
  calc (1 - Matrix.of fun i j => v i * v j).det
      = (L * M).det := hdetLM.symm
    _ = L.det * M.det := Matrix.det_mul L M
    _ = M.det * U.det := by rw [hdetL, one_mul, mul_one]
    _ = (M * U).det := (Matrix.det_mul M U).symm
    _ = 1 - euclidNormSq v := hdetMU

/-- Nonnegative squared-minor weights `μ(F) = (det V_F)^2` on `l`-element subsets `F`
(and `0` when `F.card ≠ l`). By `detSamplingPMF_nonneg` every weight is nonnegative, and
under `V * Vᵀ = 1` the weights sum to `1` (`detSamplingPMF_sum`), forming the projected
determinantal basis probability distribution. -/
noncomputable def detSamplingPMF {l n : ℕ} (V : Matrix (Fin l) (Fin n) ℝ)
    (F : Finset (Fin n)) : ℝ :=
  if h : F.card = l then
    ((V.submatrix id (F.orderEmbOfFin h)).det) ^ 2
  else 0

theorem detSamplingPMF_nonneg {l n : ℕ} (V : Matrix (Fin l) (Fin n) ℝ) (F : Finset (Fin n)) :
    0 ≤ detSamplingPMF V F := by
  unfold detSamplingPMF
  split_ifs <;> positivity

theorem detSamplingPMF_sum {l n : ℕ} (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1) :
    ∑ F : Finset (Fin n), detSamplingPMF V F = 1 := by
  have hcb := cauchyBinet V Vᵀ
  rw [hV, Matrix.det_one] at hcb
  rw [hcb]
  have h1 : ∑ F : Finset (Fin n), detSamplingPMF V F =
      ∑ F ∈ Finset.univ.filter (fun F : Finset (Fin n) => F.card = l), detSamplingPMF V F := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun F _ => ?_
    unfold detSamplingPMF; split_ifs <;> rfl
  rw [h1]
  refine Finset.sum_bij (fun F hF => ⟨F, (Finset.mem_filter.mp hF).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun S _ => ⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩, rfl⟩)
    (fun F hF => ?_)
  have hcard : F.card = l := (Finset.mem_filter.mp hF).2
  unfold detSamplingPMF
  rw [dif_pos hcard]
  have htr : (Vᵀ.submatrix (F.orderEmbOfFin hcard) id) = (V.submatrix id (F.orderEmbOfFin hcard))ᵀ := by
    ext i j; rfl
  rw [htr, Matrix.det_transpose, sq]

theorem detSamplingPMF_marginal {l n : ℕ} (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1)
    (j : Fin n) :
    ∑ F ∈ Finset.univ.filter (fun F : Finset (Fin n) => j ∈ F), detSamplingPMF V F =
      euclidNormSq (col V j) := by
  let V' : Matrix (Fin l) (Fin n) ℝ := Matrix.of fun i k => if k = j then 0 else V i k
  have hV'mul : V' * V'ᵀ = 1 - Matrix.of fun i₁ i₂ => col V j i₁ * col V j i₂ := by
    ext i₁ i₂
    have h1 : (V * Vᵀ) i₁ i₂ = (1 : Matrix (Fin l) (Fin l) ℝ) i₁ i₂ := congrFun (congrFun hV i₁) i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply, col] at h1 ⊢
    rw [← h1]
    have hsplit : ∑ k : Fin n, V i₁ k * V i₂ k =
        V i₁ j * V i₂ j + ∑ k ∈ Finset.univ.erase j, V i₁ k * V i₂ k :=
      (Finset.add_sum_erase Finset.univ (fun k => V i₁ k * V i₂ k) (Finset.mem_univ j)).symm
    have hsplit' : ∑ k : Fin n, V' i₁ k * V' i₂ k =
        ∑ k ∈ Finset.univ.erase j, V i₁ k * V i₂ k := by
      simp only [V', Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj := Finset.ne_of_mem_erase hk
      simp [hkj]
    linarith
  have hnot_mem : ∑ F ∈ Finset.univ.filter (fun F : Finset (Fin n) => j ∉ F),
      detSamplingPMF V F = 1 - euclidNormSq (col V j) := by
    have hcb := cauchyBinet V' V'ᵀ
    rw [hV'mul, det_one_sub_vecMulVec] at hcb
    rw [hcb]
    have h1 : ∑ F ∈ Finset.univ.filter (fun F : Finset (Fin n) => j ∉ F), detSamplingPMF V F =
        ∑ F ∈ Finset.univ.filter (fun F : Finset (Fin n) => F.card = l),
          if j ∉ F then detSamplingPMF V F else 0 := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun F _ => ?_
      unfold detSamplingPMF; split_ifs <;> rfl
    rw [h1]
    refine Finset.sum_bij (fun F hF => ⟨F, (Finset.mem_filter.mp hF).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun S _ => ⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩, rfl⟩)
      (fun F hF => ?_)
    have hcard : F.card = l := (Finset.mem_filter.mp hF).2
    have htr : (V'ᵀ.submatrix (F.orderEmbOfFin hcard) id) =
        (V'.submatrix id (F.orderEmbOfFin hcard))ᵀ := by ext a b; rfl
    rw [htr, Matrix.det_transpose]
    by_cases hj : j ∈ F
    · rw [if_neg (not_not.mpr hj)]
      obtain ⟨k, hk⟩ : ∃ k : Fin l, F.orderEmbOfFin hcard k = j := by
        have hr : Set.range (F.orderEmbOfFin hcard) = (F : Set (Fin n)) := by
          simp [Finset.range_orderEmbOfFin]
        exact hr.symm.subset hj
      have hcol0 : ∀ i : Fin l, (V'.submatrix id (F.orderEmbOfFin hcard)) i k = 0 := by
        intro i; simp [V', hk]
      rw [Matrix.det_eq_zero_of_column_eq_zero k hcol0, mul_zero]
    · rw [if_pos hj]
      unfold detSamplingPMF
      rw [dif_pos hcard]
      have hsub : V'.submatrix id (F.orderEmbOfFin hcard) =
          V.submatrix id (F.orderEmbOfFin hcard) := by
        ext i k
        have hne : F.orderEmbOfFin hcard k ≠ j := fun heq =>
          hj (heq ▸ Finset.orderEmbOfFin_mem F hcard k)
        simp [V', hne]
      rw [hsub, sq]
  have htot := detSamplingPMF_sum V hV
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
    (fun F => j ∈ F) (detSamplingPMF V)
  linarith

theorem detSamplingPMF_support {r n l : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (U : Matrix (Fin l) (Fin r) ℝ)
    (F : Finset (Fin n)) (hpos : 0 < detSamplingPMF (U * W) F) :
    F.card = l ∧ (W.submatrix id (fun x : F => x.1)).rank = l := by
  unfold detSamplingPMF at hpos
  split_ifs at hpos with hcard
  · refine ⟨hcard, ?_⟩
    have hdet : ((U * W).submatrix id (F.orderEmbOfFin hcard)).det ≠ 0 := by
      intro h0; rw [h0] at hpos; norm_num at hpos
    have hmul : (U * W).submatrix id (F.orderEmbOfFin hcard) =
        U * W.submatrix id (F.orderEmbOfFin hcard) := by
      ext i k; simp [Matrix.mul_apply]
    have hrank_prod : ((U * W).submatrix id (F.orderEmbOfFin hcard)).rank = l := by
      have hunit : IsUnit ((U * W).submatrix id (F.orderEmbOfFin hcard)).det :=
        isUnit_iff_ne_zero.mpr hdet
      rw [Matrix.rank_of_isUnit _ (Matrix.isUnit_iff_isUnit_det _ |>.mpr hunit), Fintype.card_fin]
    have hle1 : l ≤ (W.submatrix id (F.orderEmbOfFin hcard)).rank := by
      calc l = ((U * W).submatrix id (F.orderEmbOfFin hcard)).rank := hrank_prod.symm
        _ = (U * W.submatrix id (F.orderEmbOfFin hcard)).rank := by rw [hmul]
        _ ≤ (W.submatrix id (F.orderEmbOfFin hcard)).rank := Matrix.rank_mul_le_right U _
    have hle2 : (W.submatrix id (F.orderEmbOfFin hcard)).rank ≤ l := by
      simpa using Matrix.rank_le_width (W.submatrix id (F.orderEmbOfFin hcard))
    have hrank_emb : (W.submatrix id (F.orderEmbOfFin hcard)).rank = l := le_antisymm hle2 hle1
    let e : Fin l ≃ F :=
      Equiv.ofBijective
        (fun i => ⟨F.orderEmbOfFin hcard i, Finset.orderEmbOfFin_mem F hcard i⟩)
        ⟨fun i₁ i₂ h => (F.orderEmbOfFin hcard).injective (congrArg Subtype.val h),
         fun ⟨x, hx⟩ => by
           have hr : Set.range (F.orderEmbOfFin hcard) = (F : Set (Fin n)) := by
             simp [Finset.range_orderEmbOfFin]
           obtain ⟨i, hi⟩ := hr.symm.subset hx
           exact ⟨i, Subtype.ext hi⟩⟩
    have he_val : ∀ k : Fin l, (e k : Fin n) = F.orderEmbOfFin hcard k := fun _ => rfl
    have hcolrange : Set.range (W.submatrix id (fun x : F => x.1)).col =
        Set.range (W.submatrix id (F.orderEmbOfFin hcard)).col := by
      ext y
      simp only [Set.mem_range]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨e.symm x, ?_⟩
        ext i
        simp only [Matrix.col, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        rw [← he_val (e.symm x), e.apply_symm_apply]
      · rintro ⟨k, rfl⟩
        exact ⟨e k, by ext i; simp [Matrix.col, he_val]⟩
    rw [Matrix.rank, Matrix.cRank, hcolrange]
    exact hrank_emb
  · linarith

end CubeSectionIllumination
