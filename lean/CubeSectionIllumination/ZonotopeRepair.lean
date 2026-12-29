-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSectionIllumination.Basic
import Mathlib.Tactic

open scoped BigOperators Matrix Classical
open Filter Topology

@[expose] public section

namespace CubeSectionIllumination

set_option maxHeartbeats 800000

/-- Binomial prefix sum `V(m, k) = ∑_{i=0}^k C(m, i)`. -/
def Vmk (m k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), Nat.choose m i

/-- Elementary exponential upper bound `V(m, k) ≤ z^(-k) * (1 + z)^m` for `0 < z ≤ 1`. -/
theorem Vmk_le_bound (m k : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (Vmk m k : ℝ) ≤ (z ^ k)⁻¹ * (1 + z) ^ m := by
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hz0 k)]
  unfold Vmk
  rw [Nat.cast_sum, Finset.sum_mul]
  calc
    ∑ i ∈ Finset.range (k + 1), (m.choose i : ℝ) * z ^ k
        ≤ ∑ i ∈ Finset.range (k + 1), z ^ i * (m.choose i : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hz0.le hz1
              (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by positivity)
    _ ≤ ∑ i ∈ Finset.range (k + m + 1), z ^ i * (m.choose i : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            simp only [Finset.mem_range] at hi ⊢
            omega
          · intro i _ _
            positivity
    _ = ∑ i ∈ Finset.range (m + 1), z ^ i * (m.choose i : ℝ) := by
          symm
          apply Finset.sum_subset
          · intro i hi
            simp only [Finset.mem_range] at hi ⊢
            omega
          · intro i _ hi
            simp only [Finset.mem_range] at hi
            rw [Nat.choose_eq_zero_of_lt (by omega : m < i)]
            simp
    _ = (1 + z) ^ m := by
          rw [add_comm (1 : ℝ) z, add_pow]
          simp

private theorem Vmk_succ_succ (m k : ℕ) :
    Vmk (m + 1) (k + 1) = Vmk m (k + 1) + Vmk m k := by
  unfold Vmk
  rw [Finset.sum_range_succ' (fun i => (m + 1).choose i) (k + 1),
    Finset.sum_range_succ' (fun i => m.choose i) (k + 1)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Finset.sum_add_distrib]
  simp only [Nat.succ_eq_add_one] <;> omega

private theorem Vmk_zero_left (k : ℕ) : Vmk 0 k = 1 := by
  unfold Vmk
  rw [Finset.sum_range_succ']
  simp

/-- A coordinate `j` is nonconstant on `ker W` if there exists `v ∈ ker W` (`W *ᵥ v = 0`)
with `v j ≠ 0`. Under the open-cube intersection premise `(cubeSection W c ∩ openSignedCube n).Nonempty`,
`vectorSpan_cubeSection` identifies `vectorSpan ℝ (cubeSection W c)` with `ker W`, so this
characterizes nonconstancy of coordinate `j` on `cubeSection W c`. -/
def IsNonconstantCoord {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (j : Fin n) : Prop :=
  ∃ v : Fin n → ℝ, W *ᵥ v = 0 ∧ v j ≠ 0

/-- A sign word `s : Fin n → ℝ` (`s j ∈ {-1, 1}`) is represented by a `Bool` vector
`b : Fin n → Bool` via `signOfBool b j = if b j then 1 else -1`. -/
def signOfBool {n : ℕ} (b : Fin n → Bool) (j : Fin n) : ℝ :=
  if b j then 1 else -1

/-- A subspace `L ≤ (Fin r → ℝ)` is a *flat* of `W` if it is spanned by a subset of columns
`{w_j : j ∈ D}` with `D = {j : w_j ∈ L}`. -/
noncomputable def flatCols {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (L : Submodule ℝ (Fin r → ℝ)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun j => col W j ∈ L)

/-- Complement `S = [n] \ D = {j : w_j ∉ L}` of a flat `L`. -/
noncomputable def flatComp {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (L : Submodule ℝ (Fin r → ℝ)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun j => col W j ∉ L)

/-- A sign word `b : Fin n → Bool` satisfies `IsExposedOnFlat W L b` if:
1. the flat columns `{col W j : j ∈ flatCols W L}` span `L`,
2. there exists a separating vector `u : Fin r → ℝ` with `u ⬝ᵥ col W j = 0` for all
   `j ∈ flatCols W L` and `0 < signOfBool b j * (u ⬝ᵥ col W j)` for all `j ∈ flatComp W L`, and
3. every vector `y ∈ L` (including `0`) admits a strictly positive representation
   `y = ∑ j ∈ flatCols W L, α j • (signOfBool b j • col W j)` with `α j > 0` for all
   `j ∈ flatCols W L`. -/
def IsExposedOnFlat {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) (b : Fin n → Bool) : Prop :=
  Submodule.span ℝ (Set.image (col W) (flatCols W L : Set (Fin n))) = L ∧
  (∃ u : Fin r → ℝ,
    (∀ j ∈ flatCols W L, dotProduct u (col W j) = 0) ∧
    (∀ j ∈ flatComp W L, 0 < signOfBool b j * dotProduct u (col W j))) ∧
  (∀ y ∈ L, ∃ α : Fin n → ℝ,
    (∀ j ∈ flatCols W L, 0 < α j) ∧
    ∑ j ∈ flatCols W L, α j • (signOfBool b j • col W j) = y)

private theorem sign_cases {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    signOfBool b j = 1 ∨ signOfBool b j = -1 := by
  cases h : b j <;> simp [signOfBool, h]

private theorem sign_sq {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    signOfBool b j * signOfBool b j = 1 := by
  rcases sign_cases b j with h | h <;> rw [h] <;> norm_num

private theorem mem_flatCols {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) (j : Fin n) :
    j ∈ flatCols W L ↔ col W j ∈ L := by
  simp [flatCols]

private theorem mem_flatComp {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) (j : Fin n) :
    j ∈ flatComp W L ↔ col W j ∉ L := by
  simp [flatComp]

private theorem choose_small_positive {P : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∃ t : ℝ, 0 < t ∧ P t := by
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t :=
    self_mem_nhdsWithin
  exact (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists

private theorem eventually_lt_at_zero {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f t < g t :=
  (isOpen_lt hf hg).mem_nhds h

private noncomputable def comb {ι E : Type} [AddCommGroup E] [Module ℝ E]
    (D : Finset ι) (w : ι → E) : (ι → ℝ) →ₗ[ℝ] E where
  toFun a := ∑ j ∈ D, a j • w j
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t a := by
    change (∑ j ∈ D, (t * a j) • w j) = t • ∑ j ∈ D, a j • w j
    simp only [Finset.smul_sum, mul_smul]

private noncomputable def unitCoeff {ι : Type} (j : ι) : ι → ℝ :=
  fun i => if i = j then 1 else 0

private theorem comb_unit {ι E : Type} [AddCommGroup E] [Module ℝ E]
    (D : Finset ι) (w : ι → E) {j : ι} (hj : j ∈ D) :
    comb D w (unitCoeff j) = w j := by
  change (∑ i ∈ D, unitCoeff j i • w i) = w j
  rw [Finset.sum_eq_single_of_mem j hj]
  · simp [unitCoeff]
  · intro i _ hij
    simp [unitCoeff, hij]

private theorem mem_comb_range {ι E : Type} [AddCommGroup E] [Module ℝ E]
    (D : Finset ι) (w : ι → E) {j : ι} (hj : j ∈ D) :
    w j ∈ LinearMap.range (comb D w) :=
  ⟨unitCoeff j, comb_unit D w hj⟩

private theorem comb_range_le {ι E : Type} [AddCommGroup E] [Module ℝ E]
    (D : Finset ι) (w : ι → E) (L : Submodule ℝ E)
    (h : ∀ j ∈ D, w j ∈ L) :
    LinearMap.range (comb D w) ≤ L := by
  rintro _ ⟨a, rfl⟩
  exact Submodule.sum_mem L (fun j hj => L.smul_mem (a j) (h j hj))

private theorem comb_range_mono {ι E : Type} [AddCommGroup E] [Module ℝ E]
    {D T : Finset ι} (w : ι → E) (h : D ⊆ T) :
    LinearMap.range (comb D w) ≤ LinearMap.range (comb T w) :=
  comb_range_le D w _ (fun _ hj => mem_comb_range T w (h hj))

private theorem comb_of_support {ι E : Type} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (D : Finset ι) (w : ι → E)
    (a : ι → ℝ) (ha : ∀ j, j ∉ D → a j = 0) :
    comb Finset.univ w a = comb D w a := by
  change (∑ j, a j • w j) = ∑ j ∈ D, a j • w j
  symm
  apply Finset.sum_subset (Finset.subset_univ D)
  intro j _ hj
  rw [ha j hj, zero_smul]

private noncomputable def cutVec {ι : Type} (D : Finset ι) (a : ι → ℝ) : ι → ℝ :=
  fun j => if j ∈ D then a j else 0

private theorem comb_cut {ι E : Type} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (D : Finset ι) (w : ι → E) (a : ι → ℝ) :
    comb Finset.univ w (cutVec D a) = comb D w a := by
  rw [comb_of_support D w (cutVec D a) (by
    intro j hj
    simp [cutVec, hj])]
  change (∑ j ∈ D, cutVec D a j • w j) = ∑ j ∈ D, a j • w j
  apply Finset.sum_congr rfl
  intro j hj
  simp [cutVec, hj]

private theorem comb_cols {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (a : Fin n → ℝ) :
    comb Finset.univ (col W) a = W.mulVecLin a := by
  funext i
  change (∑ j, a j • col W j) i = (W *ᵥ a) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col,
    Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

private theorem mulVec_cut {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (D : Finset (Fin n)) (a : Fin n → ℝ) :
    W.mulVecLin (cutVec D a) = comb D (col W) a := by
  rw [← comb_cols, comb_cut]

private theorem map_mulVec_cut {r n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin r) (Fin n) ℝ) (f : (Fin r → ℝ) →ₗ[ℝ] E)
    (D : Finset (Fin n)) (a : Fin n → ℝ) :
    f (W.mulVecLin (cutVec D a)) = comb D (fun j => f (col W j)) a := by
  rw [mulVec_cut]
  change f (∑ j ∈ D, a j • col W j) = ∑ j ∈ D, a j • f (col W j)
  simp only [map_sum, map_smul]

private theorem signed_span {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (b : Fin n → Bool) (D : Finset (Fin n)) :
    Submodule.span ℝ (Set.image (col W) (D : Set (Fin n))) =
      LinearMap.range (comb D (fun j => signOfBool b j • col W j)) := by
  let w := fun j => signOfBool b j • col W j
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    have hw : w j ∈ LinearMap.range (comb D w) := mem_comb_range D w hj
    have h := (LinearMap.range (comb D w)).smul_mem (signOfBool b j) hw
    change signOfBool b j • (signOfBool b j • col W j) ∈
      LinearMap.range (comb D w) at h
    rw [smul_smul, sign_sq, one_smul] at h
    exact h
  · apply comb_range_le
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

private noncomputable def dotForm {r : ℕ} (u : Fin r → ℝ) :
    (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun x := dotProduct u x
  map_add' x y := by
    simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    change (∑ i, u i * (t * x i)) = t * ∑ i, u i * x i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem exists_dot_representation {r : ℕ} (f : (Fin r → ℝ) →ₗ[ℝ] ℝ) :
    ∃ u : Fin r → ℝ, ∀ x, dotProduct u x = f x := by
  refine ⟨fun i => f (unitCoeff i), fun x => ?_⟩
  have hx : (∑ i, x i • unitCoeff i) = x := by
    funext j
    simp [Finset.sum_apply, unitCoeff]
  calc
    dotProduct (fun i => f (unitCoeff i)) x =
        f (∑ i, x i • unitCoeff i) := by
          simp [dotProduct, map_sum, mul_comm]
    _ = f x := congrArg f hx

private theorem compact_convex_positive_form {m : ℕ} {C : Set (Fin m → ℝ)}
    (hc : Convex ℝ C) (hk : IsCompact C) (h0 : (0 : Fin m → ℝ) ∉ C) :
    ∃ f : (Fin m → ℝ) →ₗ[ℝ] ℝ, ∀ y ∈ C, 0 < f y := by
  by_cases hn : C.Nonempty
  · let q : (Fin m → ℝ) → ℝ := fun x => ∑ i, (x i) ^ 2
    have hcont : Continuous q := by
      unfold q
      fun_prop
    obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn hn hcont.continuousOn
    have hne : ∃ i, x i ≠ 0 := by
      by_contra! h
      have he : x = 0 := funext h
      exact h0 (he ▸ hx)
    obtain ⟨i, hi⟩ := hne
    have hq : 0 < q x := by
      exact Finset.sum_pos' (fun j _ => sq_nonneg (x j))
        ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    refine ⟨dotForm x, ?_⟩
    intro y hy
    change 0 < dotProduct x y
    by_contra! hxy
    obtain ⟨t, ht, ht1, hsmall⟩ :
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * q (y - x) < q x := by
      apply choose_small_positive
      exact (eventually_lt_at_zero (f := fun t => t) (g := fun _ => 1)
        continuous_id continuous_const (by norm_num)).and
        (eventually_lt_at_zero (f := fun t => t * q (y - x)) (g := fun _ => q x)
          (by fun_prop) continuous_const (by simpa using hq))
    have hmem : (1 - t) • x + t • y ∈ C :=
      hc hx hy (sub_nonneg.mpr ht1.le) ht.le (by ring)
    have hle : q x ≤ q ((1 - t) • x + t • y) := hmin hmem
    have heq : q ((1 - t) • x + t • y) =
        q x + t * (2 * (dotProduct x y - q x) + t * q (y - x)) := by
      simp only [q, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq] at hle
    have hneg : 2 * (dotProduct x y - q x) + t * q (y - x) < 0 := by
      linarith
    have := mul_neg_of_pos_of_neg ht hneg
    linarith
  · refine ⟨0, ?_⟩
    intro y hy
    exact (hn ⟨y, hy⟩).elim

private theorem maximal_positive_support {n r : ℕ}
    (w : Fin n → Fin r → ℝ) :
    ∃ (D : Finset (Fin n)) (a : Fin n → ℝ),
      (∀ j, 0 ≤ a j) ∧
      (∀ j, j ∈ D ↔ 0 < a j) ∧
      comb Finset.univ w a = 0 ∧
      ∀ z : Fin n → ℝ, (∀ j, 0 ≤ z j) → comb Finset.univ w z = 0 →
        ∀ j, 0 < z j → j ∈ D := by
  let supp := fun a : Fin n → ℝ => Finset.univ.filter (fun j => 0 < a j)
  let T := Finset.univ.filter (fun D : Finset (Fin n) =>
    ∃ a : Fin n → ℝ, (∀ j, 0 ≤ a j) ∧ comb Finset.univ w a = 0 ∧ D = supp a)
  have hn : T.Nonempty := by
    refine ⟨supp 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, ?_, map_zero _, rfl⟩⟩
    intro j
    exact le_rfl
  obtain ⟨D, hD, hmax⟩ := T.exists_max_image Finset.card hn
  obtain ⟨a, ha, ha0, he⟩ := (Finset.mem_filter.mp hD).2
  have hmem (j : Fin n) : j ∈ D ↔ 0 < a j := by
    rw [he]
    simp [supp]
  refine ⟨D, a, ha, hmem, ha0, ?_⟩
  intro z hz hz0 j hj
  have hm : supp (a + z) ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a + z, ?_, ?_, rfl⟩
    · intro i
      exact add_nonneg (ha i) (hz i)
    · rw [map_add, ha0, hz0, add_zero]
  have hsub : D ⊆ supp (a + z) := by
    intro i hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, add_pos_of_pos_of_nonneg ((hmem i).mp hi) (hz i)⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (hmax _ hm)
  rw [heq]
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, add_pos_of_nonneg_of_pos (ha j) hj⟩

private theorem positive_comb_range {n r : ℕ} (D : Finset (Fin n))
    (w : Fin n → Fin r → ℝ) (a : Fin n → ℝ)
    (ha : ∀ j ∈ D, 0 < a j) (ha0 : comb D w a = 0) :
    ∀ y ∈ LinearMap.range (comb D w), ∃ α : Fin n → ℝ,
      (∀ j ∈ D, 0 < α j) ∧ comb D w α = y := by
  intro y hy
  obtain ⟨z, hz⟩ := hy
  obtain ⟨t, ht, hp⟩ : ∃ t : ℝ, 0 < t ∧ ∀ j ∈ D, 0 < a j + t * z j := by
    apply choose_small_positive
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j ∈ D
    · filter_upwards [eventually_lt_at_zero
        (f := fun _ => 0) (g := fun t => a j + t * z j)
        continuous_const (by fun_prop) (by simpa using ha j hj)] with t h
      exact fun _ => h
    · exact Eventually.of_forall (fun _ h => (hj h).elim)
  refine ⟨t⁻¹ • (a + t • z), ?_, ?_⟩
  · intro j hj
    change 0 < t⁻¹ * (a j + t * z j)
    exact mul_pos (inv_pos.mpr ht) (hp j hj)
  · rw [map_smul, map_add, map_smul, ha0, zero_add, hz,
      inv_smul_smul₀ ht.ne']

private theorem separate_outside_support {n r : ℕ}
    (w : Fin n → Fin r → ℝ) (D : Finset (Fin n))
    (L : Submodule ℝ (Fin r → ℝ))
    (hmax : ∀ a : Fin n → ℝ, (∀ j, 0 ≤ a j) →
      comb Finset.univ w a ∈ L → ∀ j, 0 < a j → j ∈ D) :
    ∃ f : (Fin r → ℝ) →ₗ[ℝ] ℝ, L ≤ LinearMap.ker f ∧
      ∀ j, j ∉ D → 0 < f (w j) := by
  let S := Finset.univ.filter (fun j => j ∉ D)
  let P : Set (Fin n → ℝ) :=
    Set.Icc 0 (fun _ => 1) ∩ {a | (∑ j ∈ S, a j) = 1}
  have hcompact : IsCompact P := by
    have hclosed : IsClosed {a : Fin n → ℝ | (∑ j ∈ S, a j) = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact isCompact_Icc.inter_right hclosed
  have hconvex : Convex ℝ P := by
    intro x hx y hy a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      change 0 ≤ a * x j + b * y j
      exact add_nonneg (mul_nonneg ha (hx.1.1 j)) (mul_nonneg hb (hy.1.1 j))
    · intro j
      change a * x j + b * y j ≤ 1
      have hxj : x j ≤ 1 := hx.1.2 j
      have hyj : y j ≤ 1 := hy.1.2 j
      calc
        a * x j + b * y j ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hxj ha)
            (mul_le_mul_of_nonneg_left hyj hb)
        _ = 1 := by simpa using hab
    · change (∑ j ∈ S, (a * x j + b * y j)) = 1
      have hx' : (∑ j ∈ S, x j) = 1 := hx.2
      have hy' : (∑ j ∈ S, y j) = 1 := hy.2
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hx', hy', mul_one, mul_one, hab]
  let Q := (Fin r → ℝ) ⧸ L
  let e := (Module.finBasis ℝ Q).equivFun
  let F : (Fin r → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ Q) → ℝ) :=
    e.toLinearMap.comp L.mkQ
  have hF (x : Fin r → ℝ) : F x = 0 ↔ x ∈ L := by
    change e (L.mkQ x) = 0 ↔ x ∈ L
    rw [← map_zero e, e.injective.eq_iff, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  let A := F.comp (comb Finset.univ w)
  have h0 : (0 : Fin (Module.finrank ℝ Q) → ℝ) ∉ A '' P := by
    rintro ⟨a, ha, he⟩
    have hm : comb Finset.univ w a ∈ L := (hF _).mp he
    have hzero : ∀ j ∈ S, a j = 0 := by
      intro j hj
      have hj' : j ∉ D := (Finset.mem_filter.mp hj).2
      have hnj : 0 ≤ a j := ha.1.1 j
      exact le_antisymm (le_of_not_gt (fun hp =>
        hj' (hmax a (fun i => ha.1.1 i) hm j hp))) hnj
    have hsum : (∑ j ∈ S, a j) = 1 := ha.2
    rw [Finset.sum_eq_zero hzero] at hsum
    norm_num at hsum
  have hc : Convex ℝ (A '' P) := hconvex.linear_image A
  have hk : IsCompact (A '' P) :=
    hcompact.image A.continuous_of_finiteDimensional
  obtain ⟨g, hg⟩ := compact_convex_positive_form hc hk h0
  refine ⟨g.comp F, ?_, ?_⟩
  · intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, (hF x).mpr hx, map_zero]
  · intro j hj
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have hunit : unitCoeff j ∈ P := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i
        change 0 ≤ unitCoeff j i
        unfold unitCoeff
        split <;> norm_num
      · intro i
        change unitCoeff j i ≤ 1
        unfold unitCoeff
        split <;> norm_num
      · change (∑ i ∈ S, unitCoeff j i) = 1
        rw [Finset.sum_eq_single_of_mem j hjS]
        · simp [unitCoeff]
        · intro i _ hij
          simp [unitCoeff, hij]
    have hp := hg (A (unitCoeff j)) ⟨unitCoeff j, hunit, rfl⟩
    change 0 < g (F (comb Finset.univ w (unitCoeff j))) at hp
    rw [comb_unit _ _ (Finset.mem_univ j)] at hp
    exact hp

/-- **Lemma 3.1, Part (1) (Existence of minimal zonotope face flat for every sign word).**
For every `b : Fin n → Bool`, there exists a flat `L ≤ (Fin r → ℝ)` on which `b` is exposed.
Moreover, if `W *ᵥ signOfBool b ∈ interior (zonotope W)`, then `b` is exposed on `L = ⊤`
(so `flatComp W ⊤ = ∅`, `k = 0`). -/
theorem exists_exposed_flat {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (hW : W * Wᵀ = 1) (b : Fin n → Bool) :
    ∃ L : Submodule ℝ (Fin r → ℝ), IsExposedOnFlat W L b := by
  let w := fun j => signOfBool b j • col W j
  obtain ⟨D, a, ha, hD, ha0, hmax⟩ := maximal_positive_support w
  let L := LinearMap.range (comb D w)
  have haD : comb D w a = 0 := by
    rw [← comb_of_support D w a (by
      intro j hj
      exact le_antisymm (le_of_not_gt (fun h => hj ((hD j).mpr h))) (ha j))]
    exact ha0
  have hpos : ∀ y ∈ L, ∃ α : Fin n → ℝ,
      (∀ j ∈ D, 0 < α j) ∧ comb D w α = y :=
    positive_comb_range D w a (fun j hj => (hD j).mp hj) haD
  have hmax' : ∀ z : Fin n → ℝ, (∀ j, 0 ≤ z j) →
      comb Finset.univ w z ∈ L → ∀ j, 0 < z j → j ∈ D := by
    intro z hz hm j hj
    obtain ⟨α, hα, he⟩ := hpos _ (L.neg_mem hm)
    have hcut : ∀ i, 0 ≤ cutVec D α i := by
      intro i
      by_cases hi : i ∈ D
      · simpa [cutVec, hi] using (hα i hi).le
      · simp [cutVec, hi]
    apply hmax (z + cutVec D α) (fun i => add_nonneg (hz i) (hcut i))
    · rw [map_add, comb_cut, he, add_neg_cancel]
    · exact add_pos_of_pos_of_nonneg hj (hcut j)
  obtain ⟨f, hf, hfpos⟩ := separate_outside_support w D L hmax'
  obtain ⟨u, hu⟩ := exists_dot_representation f
  have hcols : flatCols W L = D := by
    ext j
    rw [mem_flatCols]
    constructor
    · intro hj
      by_contra h
      have hzero : f (w j) = 0 :=
        LinearMap.mem_ker.mp (hf (L.smul_mem (signOfBool b j) hj))
      exact (hfpos j h).ne' hzero
    · intro hj
      have hw : w j ∈ L := mem_comb_range D w hj
      have h := L.smul_mem (signOfBool b j) hw
      change signOfBool b j • (signOfBool b j • col W j) ∈ L at h
      rw [smul_smul, sign_sq, one_smul] at h
      exact h
  refine ⟨L, ?_, ⟨u, ?_, ?_⟩, ?_⟩
  · rw [hcols]
    exact signed_span W b D
  · intro j hj
    rw [hu]
    exact LinearMap.mem_ker.mp (hf ((mem_flatCols W L j).mp hj))
  · intro j hj
    have hj' : j ∉ D := by
      rw [← hcols, mem_flatCols]
      exact (mem_flatComp W L j).mp hj
    have hp := hfpos j hj'
    change 0 < f (signOfBool b j • col W j) at hp
    rw [map_smul, smul_eq_mul] at hp
    rw [hu]
    exact hp
  · rw [hcols]
    exact hpos

theorem isExposedOnFlat_top_of_mem_interior {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (hW : W * Wᵀ = 1) (b : Fin n → Bool)
    (hint : W *ᵥ signOfBool b ∈ interior (zonotope W)) :
    IsExposedOnFlat W ⊤ b := by
  have hcols : flatCols W ⊤ = Finset.univ := by
    ext j
    simp [flatCols]
  have hcomp : flatComp W ⊤ = ∅ := by
    ext j
    simp [flatComp]
  refine ⟨?_, ⟨0, ?_, ?_⟩, ?_⟩
  · rw [hcols]
    apply top_unique
    intro y _
    have he : W.mulVecLin (Wᵀ *ᵥ y) = y := by
      change W *ᵥ (Wᵀ *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
    rw [← he, ← comb_cols]
    change (∑ j : Fin n, (Wᵀ *ᵥ y) j • col W j) ∈
      Submodule.span ℝ (Set.image (col W)
        (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)))
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨j, Finset.mem_univ _, rfl⟩
  · intro j _
    simp
  · rw [hcomp]
    simp
  · rw [hcols]
    intro y _
    let p := W.mulVecLin (signOfBool b)
    let γ : ℝ → Fin r → ℝ := fun t => (1 + t) • p - t • y
    have hc : Continuous γ := by
      unfold γ
      fun_prop
    have hp : γ 0 ∈ interior (zonotope W) := by
      simpa [γ, p] using hint
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ interior (zonotope W) :=
      hc.continuousAt (isOpen_interior.mem_nhds hp)
    obtain ⟨t, ht, hγ⟩ := choose_small_positive hev
    obtain ⟨z, hz, he⟩ := interior_subset hγ
    have he' : W.mulVecLin z = (1 + t) • W.mulVecLin (signOfBool b) - t • y := he
    let a : Fin n → ℝ := t⁻¹ • ((1 + t) • signOfBool b - z)
    refine ⟨fun j => signOfBool b j * a j, ?_, ?_⟩
    · intro j _
      change 0 < signOfBool b j * (t⁻¹ * ((1 + t) * signOfBool b j - z j))
      obtain ⟨hl, hu⟩ := hz j
      rcases sign_cases b j with hs | hs
      · rw [hs, one_mul, mul_one]
        exact mul_pos (inv_pos.mpr ht) (by linarith)
      · rw [hs]
        have hneg : (1 + t) * (-1) - z j < 0 := by linarith
        have h := mul_neg_of_pos_of_neg (inv_pos.mpr ht) hneg
        linarith
    · calc
        ∑ j, (signOfBool b j * a j) • (signOfBool b j • col W j)
            = comb Finset.univ (col W) a := by
              change _ = ∑ j, a j • col W j
              apply Finset.sum_congr rfl
              intro j _
              rw [smul_smul]
              have heq : signOfBool b j * a j * signOfBool b j = a j := by
                rw [mul_comm (signOfBool b j) (a j), mul_assoc, sign_sq, mul_one]
              rw [heq]
        _ = W.mulVecLin a := comb_cols W a
        _ = y := by
          unfold a
          rw [map_smul, map_sub, map_smul, he', sub_sub_cancel,
            inv_smul_smul₀ ht.ne']

private noncomputable def boolSign (a : Bool) : ℝ :=
  if a then 1 else -1

private noncomputable def patterns {ι : Type} [Fintype ι] {r : ℕ}
    (w : ι → Fin r → ℝ) (L : Submodule ℝ (Fin r → ℝ)) (S : Finset ι) :
    Finset (ι → Bool) :=
  Finset.univ.filter (fun p =>
    (∀ j, j ∉ S → p j = false) ∧
    ∃ f : (Fin r → ℝ) →ₗ[ℝ] ℝ, L ≤ LinearMap.ker f ∧
      ∀ j ∈ S, 0 < boolSign (p j) * f (w j))

private theorem mem_patterns_univ {ι : Type} [Fintype ι] {r : ℕ}
    (w : ι → Fin r → ℝ) (L : Submodule ℝ (Fin r → ℝ))
    (p : ι → Bool) (f : (Fin r → ℝ) →ₗ[ℝ] ℝ)
    (hf : L ≤ LinearMap.ker f)
    (hp : ∀ j, 0 < boolSign (p j) * f (w j)) :
    p ∈ patterns w L Finset.univ := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, f, hf, ?_⟩
  · intro j hj
    exact (hj (Finset.mem_univ j)).elim
  · intro j _
    exact hp j

private theorem patterns_card_le {ι : Type} [Fintype ι] {r : ℕ}
    (w : ι → Fin r → ℝ) (S : Finset ι)
    (L : Submodule ℝ (Fin r → ℝ)) (k : ℕ)
    (hk : r ≤ Module.finrank ℝ L + k) :
    (patterns w L S).card ≤ Vmk S.card k := by
  induction S using Finset.induction_on generalizing L k with
  | empty =>
      rw [Finset.card_empty, Vmk_zero_left]
      have hsub : patterns w L ∅ ⊆ {fun _ => false} := by
        intro p hp
        have h := (Finset.mem_filter.mp hp).2.1
        apply Finset.mem_singleton.mpr
        funext j
        exact h j (Finset.notMem_empty _)
      simpa using Finset.card_le_card hsub
  | @insert i S hi ih =>
      let T := patterns w L (insert i S)
      by_cases hwi : w i ∈ L
      · have hempty : T = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨_, f, hf, hw⟩ := (Finset.mem_filter.mp hp).2
          have h := hw i (Finset.mem_insert_self _ _)
          have he : f (w i) = 0 := LinearMap.mem_ker.mp (hf hwi)
          rw [he, mul_zero] at h
          exact (lt_irrefl 0) h
        change T.card ≤ _
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      · let L' := L ⊔ Submodule.span ℝ ({w i} : Set (Fin r → ℝ))
        have hlt : L < L' := by
          refine lt_of_le_of_ne le_sup_left ?_
          intro he
          have hm : w i ∈ L' :=
            (show Submodule.span ℝ ({w i} : Set (Fin r → ℝ)) ≤ L' from
              le_sup_right) (Submodule.subset_span (Set.mem_singleton _))
          exact hwi (he.symm ▸ hm)
        have hd := Submodule.finrank_lt_finrank_of_lt hlt
        have hd' : Module.finrank ℝ L' ≤ r := by
          simpa using L'.finrank_le
        cases k with
        | zero => omega
        | succ k =>
            let erase : (ι → Bool) → ι → Bool :=
              fun p j => if j = i then false else p j
            let A := T.filter (fun p => p i = true)
            let B := T.filter (fun p => p i = false)
            have hsplit : A ∪ B = T := by
              ext p
              simp only [A, B, Finset.mem_union, Finset.mem_filter]
              cases p i <;> simp
            have hinj (c : Bool) :
                Set.InjOn erase (↑(T.filter (fun p => p i = c)) : Set (ι → Bool)) := by
              intro p hp q hq he
              have hp' := (Finset.mem_filter.mp hp).2
              have hq' := (Finset.mem_filter.mp hq).2
              funext j
              by_cases hj : j = i
              · subst j
                exact hp'.trans hq'.symm
              · simpa [erase, hj] using congrFun he j
            have herase (p : ι → Bool) (hp : p ∈ T) :
                erase p ∈ patterns w L S := by
              obtain ⟨hz, f, hf, hw⟩ := (Finset.mem_filter.mp hp).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, f, hf, ?_⟩
              · intro j hj
                by_cases hji : j = i
                · simp [erase, hji]
                · have hnot : j ∉ insert i S := by simp [hji, hj]
                  simp [erase, hji, hz j hnot]
              · intro j hj
                have hji : j ≠ i := by
                  intro he
                  exact hi (he ▸ hj)
                simpa [erase, hji] using hw j (Finset.mem_insert_of_mem hj)
            have hunion : A.image erase ∪ B.image erase ⊆ patterns w L S := by
              intro q hq
              rcases Finset.mem_union.mp hq with hq | hq
              · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
                exact herase p (Finset.mem_filter.mp hp).1
              · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
                exact herase p (Finset.mem_filter.mp hp).1
            have hinter : A.image erase ∩ B.image erase ⊆ patterns w L' S := by
              intro q hq
              obtain ⟨hqa, hqb⟩ := Finset.mem_inter.mp hq
              obtain ⟨p, hp, ep⟩ := Finset.mem_image.mp hqa
              obtain ⟨p', hp', ep'⟩ := Finset.mem_image.mp hqb
              obtain ⟨hpT, hpi⟩ := Finset.mem_filter.mp hp
              obtain ⟨hpT', hpi'⟩ := Finset.mem_filter.mp hp'
              obtain ⟨_, f, hf, hw⟩ := (Finset.mem_filter.mp hpT).2
              obtain ⟨_, g, hg, hw'⟩ := (Finset.mem_filter.mp hpT').2
              have hfi : 0 < f (w i) := by
                simpa [hpi, boolSign] using hw i (Finset.mem_insert_self _ _)
              have hgi : 0 < -g (w i) := by
                simpa [hpi', boolSign] using hw' i (Finset.mem_insert_self _ _)
              let h : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
                (-g (w i)) • f + (f (w i)) • g
              have hkill : L' ≤ LinearMap.ker h := by
                apply sup_le
                · intro x hx
                  have hfx : f x = 0 := LinearMap.mem_ker.mp (hf hx)
                  have hgx : g x = 0 := LinearMap.mem_ker.mp (hg hx)
                  simp [LinearMap.mem_ker, h, hfx, hgx]
                · apply Submodule.span_le.mpr
                  intro x hx
                  have he : x = w i := Set.mem_singleton_iff.mp hx
                  subst x
                  change -g (w i) * f (w i) + f (w i) * g (w i) = 0
                  ring
              have hz : ∀ j, j ∉ S → q j = false := by
                rw [← ep]
                exact (Finset.mem_filter.mp (herase p hpT)).2.1
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, h, hkill, ?_⟩
              intro j hj
              have hji : j ≠ i := by
                intro he
                exact hi (he ▸ hj)
              have he1 : q j = p j := by
                rw [← ep]
                simp [erase, hji]
              have he2 : q j = p' j := by
                rw [← ep']
                simp [erase, hji]
              have h1 : 0 < boolSign (q j) * f (w j) := by
                rw [he1]
                exact hw j (Finset.mem_insert_of_mem hj)
              have h2 : 0 < boolSign (q j) * g (w j) := by
                rw [he2]
                exact hw' j (Finset.mem_insert_of_mem hj)
              change 0 < boolSign (q j) *
                (-g (w i) * f (w j) + f (w i) * g (w j))
              have hsum := add_pos (mul_pos hgi h1) (mul_pos hfi h2)
              linarith
            have hA : (A.image erase).card = A.card :=
              Finset.card_image_of_injOn (hinj true)
            have hB : (B.image erase).card = B.card :=
              Finset.card_image_of_injOn (hinj false)
            have hcount : T.card ≤
                (patterns w L S).card + (patterns w L' S).card := by
              calc
                T.card = (A ∪ B).card := congrArg Finset.card hsplit.symm
                _ ≤ A.card + B.card := Finset.card_union_le _ _
                _ = (A.image erase).card + (B.image erase).card := by
                  rw [hA, hB]
                _ = (A.image erase ∪ B.image erase).card +
                    (A.image erase ∩ B.image erase).card :=
                  (Finset.card_union_add_card_inter _ _).symm
                _ ≤ _ := Nat.add_le_add (Finset.card_le_card hunion)
                  (Finset.card_le_card hinter)
            have ih1 := ih L (k + 1) hk
            have ih2 := ih L' k (by omega)
            change T.card ≤ _
            rw [Finset.card_insert_of_notMem hi, Vmk_succ_succ]
            exact hcount.trans (Nat.add_le_add ih1 ih2)

/-- **Lemma 3.1, Part (2) (Hyperplane-arrangement sign-pattern bound).**
For any fixed flat `L` with `S = flatComp W L`, `m = S.card`, and `k = r - finrank L`,
the number of distinct restrictions `b|_S` among all `b : Fin n → Bool` with
`IsExposedOnFlat W L b` is at most `Vmk m k`. -/
theorem card_exposed_sign_patterns_le {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) :
    (Finset.univ.filter (fun p : flatComp W L → Bool =>
      ∃ b : Fin n → Bool, IsExposedOnFlat W L b ∧ ∀ j : flatComp W L, b j.1 = p j)).card ≤
      Vmk (flatComp W L).card (r - Module.finrank ℝ L) := by
  let w : flatComp W L → Fin r → ℝ := fun j => col W j.1
  have hbound := patterns_card_le w Finset.univ L
    (r - Module.finrank ℝ L) (by omega)
  rw [Finset.card_univ, Fintype.card_coe] at hbound
  refine le_trans (Finset.card_le_card ?_) hbound
  intro p hp
  obtain ⟨b, hexp, hb⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨hspan, ⟨u, hu, hu'⟩, _⟩ := hexp
  have hk : L ≤ LinearMap.ker (dotForm u) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact LinearMap.mem_ker.mpr (hu j hj)
  refine mem_patterns_univ w L p (dotForm u) hk ?_
  intro j
  change 0 < boolSign (p j) * dotProduct u (col W j.1)
  rw [← hb j]
  exact hu' j.1 j.2

private theorem sparse_comb_range {ι E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (F : Finset ι) (w : ι → E) :
    ∃ B : Finset ι, B ⊆ F ∧ B.card ≤ Module.finrank ℝ E ∧
      LinearMap.range (comb F w) ≤ LinearMap.range (comb B w) := by
  have aux : ∀ T : Finset ι, ∃ B : Finset ι, B ⊆ T ∧
      B.card ≤ Module.finrank ℝ (LinearMap.range (comb B w)) ∧
      LinearMap.range (comb T w) ≤ LinearMap.range (comb B w) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        exact ⟨∅, le_rfl, by simp, le_rfl⟩
    | @insert i T hi ih =>
        obtain ⟨B, hB, hcard, hrange⟩ := ih
        by_cases hm : w i ∈ LinearMap.range (comb B w)
        · refine ⟨B, hB.trans (Finset.subset_insert _ _), hcard, ?_⟩
          apply comb_range_le
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hm
          · exact hrange (mem_comb_range T w hj)
        · have hnot : i ∉ B := fun h => hi (hB h)
          have hle : LinearMap.range (comb B w) ≤
              LinearMap.range (comb (insert i B) w) :=
            comb_range_mono w (Finset.subset_insert _ _)
          have hlt : LinearMap.range (comb B w) <
              LinearMap.range (comb (insert i B) w) := by
            refine lt_of_le_of_ne hle ?_
            intro he
            exact hm (he.symm ▸ mem_comb_range (insert i B) w
              (Finset.mem_insert_self _ _))
          have hd := Submodule.finrank_lt_finrank_of_lt hlt
          refine ⟨insert i B, ?_, ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hB hj)
          · rw [Finset.card_insert_of_notMem hnot]
            omega
          · apply comb_range_le
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact mem_comb_range _ w (Finset.mem_insert_self _ _)
            · exact hle (hrange (mem_comb_range T w hj))
  obtain ⟨B, hB, hcard, hrange⟩ := aux F
  exact ⟨B, hB, hcard.trans (LinearMap.range (comb B w)).finrank_le, hrange⟩

private theorem regularize_kernel {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (b : Fin n → Bool) (v : Fin n → ℝ) (hv : W.mulVecLin v = 0) :
    ∃ u : Fin n → ℝ, W.mulVecLin u = 0 ∧
      (∀ j, signOfBool b j * v j < 0 → signOfBool b j * u j < 0) ∧
      ∀ j, IsNonconstantCoord W j → u j ≠ 0 := by
  have aux : ∀ T : Finset (Fin n), ∃ u : Fin n → ℝ,
      W.mulVecLin u = 0 ∧
      (∀ j, signOfBool b j * v j < 0 → signOfBool b j * u j < 0) ∧
      ∀ j ∈ T, IsNonconstantCoord W j → u j ≠ 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        exact ⟨v, hv, fun _ h => h, by simp⟩
    | @insert i T hi ih =>
        obtain ⟨u, hu, hs, hn⟩ := ih
        by_cases h : IsNonconstantCoord W i ∧ u i = 0
        · obtain ⟨⟨e, he, hei⟩, hui⟩ := h
          have he' : W.mulVecLin e = 0 := he
          obtain ⟨t, ht, hp⟩ : ∃ t : ℝ, 0 < t ∧
              ∀ j, u j ≠ 0 → 0 < u j * (u j + t * e j) := by
            apply choose_small_positive
            rw [Filter.eventually_all]
            intro j
            by_cases hj : u j = 0
            · exact Eventually.of_forall (fun _ h => (h hj).elim)
            · have hpos : 0 < u j * (u j + 0 * e j) := by
                simpa [pow_two] using sq_pos_of_ne_zero hj
              filter_upwards [eventually_lt_at_zero (f := fun _ => 0)
                (g := fun t => u j * (u j + t * e j))
                continuous_const (by fun_prop) hpos] with t hh
              exact fun _ => hh
          refine ⟨u + t • e, ?_, ?_, ?_⟩
          · rw [map_add, map_smul, hu, he', smul_zero, add_zero]
          · intro j hj
            have hprev := hs j hj
            have huj : u j ≠ 0 := by
              intro heq
              rw [heq, mul_zero] at hprev
              exact (lt_irrefl _) hprev
            have hprod : 0 < (signOfBool b j * u j) *
                (signOfBool b j * (u j + t * e j)) := by
              rw [mul_mul_mul_comm, sign_sq, one_mul]
              exact hp j huj
            change signOfBool b j * (u j + t * e j) < 0
            by_contra! hnonneg
            exact (not_lt_of_ge
              (mul_nonpos_of_nonpos_of_nonneg hprev.le hnonneg)) hprod
          · intro j hj hnc
            change u j + t * e j ≠ 0
            rcases Finset.mem_insert.mp hj with rfl | hj
            · rw [hui, zero_add]
              exact mul_ne_zero ht.ne' hei
            · have hpos := hp j (hn j hj hnc)
              intro heq
              rw [heq, mul_zero] at hpos
              exact (lt_irrefl _) hpos
        · refine ⟨u, hu, hs, ?_⟩
          intro j hj hnc
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact fun heq => h ⟨hnc, heq⟩
          · exact hn j hj hnc
  obtain ⟨u, hu, hs, hn⟩ := aux Finset.univ
  exact ⟨u, hu, hs, fun j => hn j (Finset.mem_univ j)⟩

private theorem frozen_inward {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (c : Fin r → ℝ) (x y : Fin n → ℝ)
    (hx : x ∈ cubeSection W c) (hy : y ∈ cubeSection W c)
    (hyo : y ∈ openSignedCube n) (j : Fin n) (hj : |x j| = 1) :
    IsNonconstantCoord W j ∧ x j * (y j - x j) < 0 := by
  have he : W.mulVecLin (y - x) = 0 := by
    have hx' : W.mulVecLin x = c := hx.2
    have hy' : W.mulVecLin y = c := hy.2
    rw [map_sub, hx', hy', sub_self]
  obtain ⟨hl, hu⟩ := hyo j
  have hsign : x j * (y j - x j) < 0 := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hj with h | h
    · rw [h, one_mul]
      linarith
    · rw [h]
      linarith
  refine ⟨⟨y - x, he, ?_⟩, hsign⟩
  intro hz
  change y j - x j = 0 at hz
  rw [hz, mul_zero] at hsign
  exact (lt_irrefl _) hsign

private theorem repair_mod_flat {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) (F : Finset (Fin n))
    (b : Fin n → Bool) (v : Fin n → ℝ) (hv : W.mulVecLin v = 0) :
    ∃ (B : Finset (Fin n)) (u : Fin n → ℝ),
      B ⊆ F ∧ B.card ≤ r - Module.finrank ℝ L ∧ W.mulVecLin u ∈ L ∧
      (∀ j, j ∉ F → u j = v j) ∧
      (∀ j ∈ F, j ∉ B → u j = -signOfBool b j) := by
  let w := fun j => L.mkQ (col W j)
  obtain ⟨B, hB, hcard, hrange⟩ := sparse_comb_range F w
  let a := fun j => -signOfBool b j - v j
  have hm : comb F w a ∈ LinearMap.range (comb B w) :=
    hrange ⟨a, rfl⟩
  obtain ⟨d, hd⟩ := hm
  let u := v + cutVec F a - cutVec B d
  have hdim : Module.finrank ℝ ((Fin r → ℝ) ⧸ L) ≤
      r - Module.finrank ℝ L := by
    have h := L.finrank_quotient_add_finrank
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    omega
  refine ⟨B, u, hB, hcard.trans hdim, ?_, ?_, ?_⟩
  · have hzero : L.mkQ (W.mulVecLin u) = 0 := by
      unfold u
      rw [map_sub, map_add, hv, zero_add, map_sub,
        map_mulVec_cut, map_mulVec_cut]
      change comb F w a - comb B w d = 0
      rw [hd, sub_self]
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hzero
    exact hzero
  · intro j hj
    have hjB : j ∉ B := fun h => hj (hB h)
    simp [u, cutVec, hj, hjB]
  · intro j hj hjB
    simp [u, cutVec, hj, hjB, a]

private theorem repair_on_flat {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) (b : Fin n → Bool)
    (hexp : IsExposedOnFlat W L b) (u : Fin n → ℝ) (hu : W.mulVecLin u ∈ L) :
    ∃ v : Fin n → ℝ, W.mulVecLin v = 0 ∧
      (∀ j ∈ flatCols W L, signOfBool b j * v j < 0) ∧
      (∀ j, j ∉ flatCols W L → v j = u j) := by
  let D := flatCols W L
  have hm : comb D (col W) u ∈ L := by
    exact Submodule.sum_mem L (fun j hj =>
      L.smul_mem (u j) ((mem_flatCols W L j).mp hj))
  obtain ⟨α, hα, he⟩ := hexp.2.2 _ (L.sub_mem hu hm)
  let a := fun j => α j * signOfBool b j
  have he' : comb D (col W) a = W.mulVecLin u - comb D (col W) u := by
    change (∑ j ∈ D, (α j * signOfBool b j) • col W j) = _
    simpa only [D, smul_smul] using he
  let v := u - cutVec D (u + a)
  refine ⟨v, ?_, ?_, ?_⟩
  · unfold v
    rw [map_sub, mulVec_cut, map_add, he']
    abel
  · intro j hj
    have hj' : j ∈ D := hj
    have hvj : v j = -(α j * signOfBool b j) := by
      simp [v, cutVec, hj', a]
    rw [hvj, mul_neg, mul_left_comm, sign_sq, mul_one]
    exact neg_neg_of_pos (hα j hj)
  · intro j hj
    have hj' : j ∉ D := hj
    simp [v, cutVec, hj']

/-- **Lemma 3.1, Part (3) (`k`-flip zonotope-face repair).**
Given `K = cubeSection W c` meeting `(-1, 1)^n`, a vertex `x ∈ K.extremePoints ℝ`, and a sign
word `b : Fin n → Bool` agreeing with `x` on frozen coordinates (`|x j| = 1 → signOfBool b j = x j`)
with `IsExposedOnFlat W L b`, there exists a repaired sign word `t ∈ {-1, 1}^n` such that:
- `t` agrees with `b` on `flatCols W L`,
- `(Finset.univ.filter (fun j => t j ≠ b j)).card ≤ r - Module.finrank ℝ L`,
- `t` agrees with `x` on frozen coordinates (`|x j| = 1 → signOfBool t j = x j`),
- there exists `v : Fin n → ℝ` with `W *ᵥ v = 0` and `∀ j, IsNonconstantCoord W j → signOfBool t j * v j < 0`. -/
theorem lem_repair_exists {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (x : Fin n → ℝ) (hx : x ∈ (cubeSection W c).extremePoints ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) (b : Fin n → Bool)
    (hexp : IsExposedOnFlat W L b)
    (hagree : ∀ j, |x j| = 1 → signOfBool b j = x j) :
    ∃ (t : Fin n → Bool) (v : Fin n → ℝ),
      (∀ j ∈ flatCols W L, t j = b j) ∧
      (Finset.univ.filter (fun j => t j ≠ b j)).card ≤ r - Module.finrank ℝ L ∧
      (∀ j, |x j| = 1 → signOfBool t j = x j) ∧
      W *ᵥ v = 0 ∧
      (∀ j, IsNonconstantCoord W j → signOfBool t j * v j < 0) := by
  obtain ⟨y, hy, hyo⟩ := hopen
  have hxK : x ∈ cubeSection W c := hx.1
  let v₀ := y - x
  have hv₀ : W.mulVecLin v₀ = 0 := by
    have hx' : W.mulVecLin x = c := hxK.2
    have hy' : W.mulVecLin y = c := hy.2
    unfold v₀
    rw [map_sub, hx', hy', sub_self]
  let F := Finset.univ.filter (fun j => j ∉ flatCols W L ∧ |x j| ≠ 1)
  obtain ⟨B, u, hB, hcard, hu, huout, huin⟩ :=
    repair_mod_flat W L F b v₀ hv₀
  obtain ⟨v, hv, hvD, hvout⟩ := repair_on_flat W L b hexp u hu
  have hgood : ∀ j, j ∉ B → signOfBool b j * v j < 0 := by
    intro j hjB
    by_cases hjD : j ∈ flatCols W L
    · exact hvD j hjD
    · rw [hvout j hjD]
      by_cases hjF : j ∈ F
      · rw [huin j hjF hjB, mul_neg, sign_sq]
        norm_num
      · have hfr : |x j| = 1 := by
          by_contra h
          exact hjF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjD, h⟩)
        rw [huout j hjF, hagree j hfr]
        exact (frozen_inward W c x y hxK hy hyo j hfr).2
  obtain ⟨v', hv', hs, hn⟩ := regularize_kernel W b v hv
  let t : Fin n → Bool := fun j => if j ∈ B then decide (v' j < 0) else b j
  have ht (j : Fin n) (hj : j ∉ B) : t j = b j := by
    simp [t, hj]
  refine ⟨t, v', ?_, ?_, ?_, hv', ?_⟩
  · intro j hj
    apply ht
    intro hjB
    exact (Finset.mem_filter.mp (hB hjB)).2.1 hj
  · apply le_trans (Finset.card_le_card ?_) hcard
    intro j hj
    by_contra hjB
    exact (Finset.mem_filter.mp hj).2 (ht j hjB)
  · intro j hj
    have hjB : j ∉ B := by
      intro hjB
      exact (Finset.mem_filter.mp (hB hjB)).2.2 hj
    unfold signOfBool
    rw [ht j hjB]
    exact hagree j hj
  · intro j hnc
    by_cases hj : j ∈ B
    · have hne := hn j hnc
      by_cases hneg : v' j < 0
      · simpa [signOfBool, t, hj, hneg] using hneg
      · have hpos : 0 < v' j := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hne)
        simpa [signOfBool, t, hj, hneg] using hpos
    · have he : signOfBool t j = signOfBool b j := by
        simp only [signOfBool, ht j hj]
      rw [he]
      exact hs j (hgood j hj)

private theorem exists_nonconstant_coord {r n : ℕ} (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty) :
    ∃ j, IsNonconstantCoord W j := by
  by_contra! h
  have hker : LinearMap.ker W.mulVecLin = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    funext j
    change v j = 0
    by_contra hj
    exact h j ⟨v, LinearMap.mem_ker.mp hv, hj⟩
  have hd := affineDim_cubeSection W c hW hopen
  unfold affineDim at hd
  rw [vectorSpan_cubeSection W c hopen, hker] at hd
  simp at hd
  omega

private theorem eventually_inside_coordinate {x v : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (h : |x| = 1 → x * v < 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < ε → x + ε * v ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hlo : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < ε → -1 < x + ε * v := by
    rcases hx.1.eq_or_lt with he | hl
    · have hsign := h (by rw [← he]; norm_num)
      have hv : 0 < v := by
        rw [← he] at hsign
        linarith
      exact Eventually.of_forall (fun ε hε => by
        have hp := mul_pos hε hv
        linarith)
    · filter_upwards [eventually_lt_at_zero
        (f := fun _ => -1) (g := fun ε => x + ε * v)
        continuous_const (by fun_prop) (by simpa using hl)] with ε hε
      exact fun _ => hε
  have hhi : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < ε → x + ε * v < 1 := by
    rcases hx.2.eq_or_lt with he | hu
    · have hsign := h (by rw [he]; norm_num)
      have hv : v < 0 := by
        rw [he, one_mul] at hsign
        exact hsign
      exact Eventually.of_forall (fun ε hε => by
        have hn := mul_neg_of_pos_of_neg hε hv
        linarith)
    · filter_upwards [eventually_lt_at_zero
        (f := fun ε => x + ε * v) (g := fun _ => 1)
        (by fun_prop) continuous_const (by simpa using hu)] with ε hε
      exact fun _ => hε
  filter_upwards [hlo, hhi] with ε hl hu
  exact fun hε => ⟨hl hε, hu hε⟩

/-- If `v ∈ ker W` satisfies `signOfBool t j * v j < 0` for every nonconstant coordinate `j`,
then `v` illuminates every point `x ∈ cubeSection W c` that agrees with `t` on its frozen
coordinates (provided `K` has affine dimension `≥ 1`, i.e., `r < n`). -/
theorem illuminatesBy_of_repaired_dir {r n : ℕ} (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (t : Fin n → Bool) (v : Fin n → ℝ)
    (hvker : W *ᵥ v = 0)
    (hsign : ∀ j, IsNonconstantCoord W j → signOfBool t j * v j < 0)
    (x : Fin n → ℝ) (hxK : x ∈ cubeSection W c)
    (hagree : ∀ j, |x j| = 1 → signOfBool t j = x j) :
    IlluminatesBy (cubeSection W c) v x := by
  have hvne : v ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_nonconstant_coord hrn W c hW hopen
    intro he
    have h := hsign j hj
    rw [he, Pi.zero_apply, mul_zero] at h
    exact (lt_irrefl _) h
  have hvspan : v ∈ vectorSpan ℝ (cubeSection W c) := by
    rw [vectorSpan_cubeSection W c hopen, LinearMap.mem_ker]
    exact hvker
  obtain ⟨y, hy, hyo⟩ := hopen
  have hinward (j : Fin n) (hj : |x j| = 1) : x j * v j < 0 := by
    have hnc := (frozen_inward W c x y hxK hy hyo j hj).1
    rw [← hagree j hj]
    exact hsign j hnc
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ j, 0 < ε → x j + ε * v j ∈ Set.Ioo (-1 : ℝ) 1 := by
    apply choose_small_positive
    rw [Filter.eventually_all]
    intro j
    exact eventually_inside_coordinate (hxK.1 j) (hinward j)
  have hopen' : (cubeSection W c ∩ openSignedCube n).Nonempty :=
    ⟨y, hy, hyo⟩
  have hinside : x + ε • v ∈ openSignedCube n := by
    intro j
    exact hsmall j hε
  have hcube : x + ε • v ∈ signedCube n := by
    intro j
    exact ⟨(hinside j).1.le, (hinside j).2.le⟩
  have he : W.mulVecLin (x + ε • v) = c := by
    have hx' : W.mulVecLin x = c := hxK.2
    have hv' : W.mulVecLin v = 0 := hvker
    rw [map_add, map_smul, hx', hv', smul_zero, add_zero]
  refine ⟨hvne, hvspan, ε, hε, ?_⟩
  rw [intrinsicInterior_cubeSection W c hopen']
  exact ⟨⟨hcube, he⟩, hinside⟩

end CubeSectionIllumination
