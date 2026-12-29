-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSectionIllumination.Basic

open scoped BigOperators Matrix Classical

@[expose] public section

namespace CubeSectionIllumination

private lemma invSqrtTwo_sq :
    (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma small_dotProduct {r : ℕ} (a b : Fin r → ℝ)
    (ha : euclidNormSq a < 1 / 2) (hb : euclidNormSq b < 1 / 2) :
    -(1 / 2 : ℝ) < a ⬝ᵥ b ∧ a ⬝ᵥ b < 1 / 2 := by
  have hp :
      (∑ i, 2 * (a i * b i)) ≤ ∑ i, (a i ^ 2 + b i ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (a i - b i)]
  have hn :
      (∑ i, (-2 : ℝ) * (a i * b i)) ≤ ∑ i, (a i ^ 2 + b i ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (a i + b i)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hp hn
  unfold euclidNormSq at ha hb
  unfold dotProduct
  constructor <;> linarith

private lemma exists_coordinate_peak {r n d : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (e : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (he : e '' signedCube d = cubeSection W c)
    (hsmall : maxColNorm W < 1 / Real.sqrt 2) :
    ∀ j : Fin n, ∃ t : Fin d → ℝ,
      1 < e.linear t j ∧ ∀ i : Fin n, i ≠ j → |e.linear t i| < 1 := by
  have hsq (j : Fin n) : euclidNormSq (col W j) < 1 / 2 := by
    have hn : 0 ≤ euclidNormSq (col W j) := by
      unfold euclidNormSq
      exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have ht : Real.sqrt (euclidNormSq (col W j)) < 1 / Real.sqrt 2 :=
      (euclidNorm_le_maxColNorm W j).trans_lt hsmall
    have hh := mul_self_lt_mul_self (Real.sqrt_nonneg _) ht
    rw [← pow_two, ← pow_two, Real.sq_sqrt hn, invSqrtTwo_sq] at hh
    exact hh
  intro j
  have hgram (i : Fin n) :
      -(1 / 2 : ℝ) < (Wᵀ *ᵥ col W j) i ∧
        (Wᵀ *ᵥ col W j) i < 1 / 2 := by
    exact small_dotProduct (col W i) (col W j) (hsq i) (hsq j)
  let v : Fin n → ℝ := (Pi.single j 1 : Fin n → ℝ) - Wᵀ *ᵥ col W j
  have hsingle : W *ᵥ (Pi.single j 1 : Fin n → ℝ) = col W j := by
    funext i
    change (∑ k, W i k * (Pi.single j 1 : Fin n → ℝ) k) = W i j
    simp [Pi.single_apply, mul_ite]
  have hv : W *ᵥ v = 0 := by
    unfold v
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec,
      hsingle, sub_self]
  have hker : v ∈ vectorSpan ℝ (e '' signedCube d) := by
    rw [he, vectorSpan_cubeSection W c hopen, LinearMap.mem_ker]
    exact hv
  rw [← AffineMap.map_vectorSpan] at hker
  obtain ⟨t, _, ht⟩ := Submodule.mem_map.mp hker
  refine ⟨(2 : ℝ) • t, ?_, ?_⟩
  · rw [map_smul, ht]
    change 1 < 2 * ((Pi.single j 1 : Fin n → ℝ) j - (Wᵀ *ᵥ col W j) j)
    rw [Pi.single_eq_same]
    linarith [(hgram j).2]
  · intro i hij
    rw [map_smul, ht]
    change |2 * ((Pi.single j 1 : Fin n → ℝ) i - (Wᵀ *ᵥ col W j) i)| < 1
    have hz : (Pi.single j 1 : Fin n → ℝ) i = 0 := by
      simp [Pi.single_apply, hij, Ne.symm hij]
    rw [hz]
    apply abs_lt.mpr
    constructor <;> linarith [(hgram i).1, (hgram i).2]

private lemma affine_at_zero {d n : ℕ}
    (e : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) (t : Fin d → ℝ) :
    e t = e.linear t + e 0 := by
  simpa only [vadd_eq_add, add_zero] using e.map_vadd (0 : Fin d → ℝ) t

private lemma abs_one_cases {x : ℝ} (hx : |x| = 1) :
    x = 1 ∨ x = -1 := by
  rcases le_total 0 x with h | h
  · left
    rwa [abs_of_nonneg h] at hx
  · right
    rw [abs_of_nonpos h] at hx
    linarith

private lemma facet_coordinate {r n d : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (e : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (hinj : Function.Injective e)
    (he : e '' signedCube d = cubeSection W c)
    (k : Fin d) (s : ℝ) (hs : |s| = 1) :
    ∃ (j : Fin n) (a : ℝ), |s * a + e 0 j| = 1 ∧
      ∀ t : Fin d → ℝ, e.linear t j = t k * a := by
  let p : Fin d → ℝ := Pi.single k s
  have hp : p ∈ signedCube d := by
    intro i
    by_cases hi : i = k
    · subst i
      change -1 ≤ p k ∧ p k ≤ 1
      simpa [p] using (abs_le.mp hs.le)
    · norm_num [p, Pi.single_apply, hi, Ne.symm hi, Set.mem_Icc]
  have hmap (t : Fin d → ℝ) (ht : t ∈ signedCube d) :
      e t ∈ cubeSection W c := by
    rw [← he]
    exact ⟨t, ht, rfl⟩
  have hnot : e p ∉ intrinsicInterior ℝ (cubeSection W c) := by
    rw [← he, intrinsicInterior_image_of_injOn (K := signedCube d) e hinj.injOn,
      intrinsicInterior_signedCube]
    rintro ⟨x, hx, hxp⟩
    have heq : x = p := hinj hxp
    subst x
    have hlt : |p k| < 1 := abs_lt.mpr (hx k)
    simpa [p, hs] using hlt
  rw [intrinsicInterior_cubeSection W c hopen] at hnot
  have hhit : ∃ j : Fin n, |e p j| = 1 := by
    by_contra h
    apply hnot
    refine ⟨hmap p hp, ?_⟩
    intro j
    have hle : |e p j| ≤ 1 := abs_le.mpr ((hmap p hp).1 j)
    have hne : |e p j| ≠ 1 := fun hj => h ⟨j, hj⟩
    exact abs_lt.mp (lt_of_le_of_ne hle hne)
  obtain ⟨j, hj⟩ := hhit
  have hzero (l : Fin d) (hl : l ≠ k) :
      e.linear (Pi.single l 1) j = 0 := by
    let b : Fin d → ℝ := Pi.single l 1
    have hboth (i : Fin d) :
        (b + p) i ∈ Set.Icc (-1 : ℝ) 1 ∧
          (-b + p) i ∈ Set.Icc (-1 : ℝ) 1 := by
      by_cases hi : i = l
      · subst i
        norm_num [b, p, Pi.single_apply, hl, Ne.symm hl, Set.mem_Icc]
      · have hz : b i = 0 := by
          simp [b, Pi.single_apply, hi, Ne.symm hi]
        simpa only [Pi.add_apply, Pi.neg_apply, hz, neg_zero, zero_add] using
          And.intro (hp i) (hp i)
    have h₁ := (hmap (b + p) (fun i => (hboth i).1)).1 j
    have h₂ := (hmap (-b + p) (fun i => (hboth i).2)).1 j
    have he₁ : e (b + p) = e.linear b + e p := by
      simpa only [vadd_eq_add] using e.map_vadd p b
    have he₂ : e (-b + p) = e.linear (-b) + e p := by
      simpa only [vadd_eq_add] using e.map_vadd p (-b)
    rw [he₁, Pi.add_apply, Set.mem_Icc] at h₁
    rw [he₂, map_neg, Pi.add_apply, Pi.neg_apply, Set.mem_Icc] at h₂
    change e.linear b j = 0
    rcases abs_one_cases hj with h | h <;>
      linarith only [h, h₁.1, h₁.2, h₂.1, h₂.2]
  have hform (t : Fin d → ℝ) :
      e.linear t j = t k * e.linear (Pi.single k 1) j := by
    have ht : (∑ l : Fin d, t l • (Pi.single l 1 : Fin d → ℝ)) = t := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    calc
      e.linear t j =
          e.linear (∑ l : Fin d, t l • (Pi.single l 1 : Fin d → ℝ)) j := by
            rw [ht]
      _ = ∑ l : Fin d, t l * e.linear (Pi.single l 1) j := by
            simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul]
      _ = t k * e.linear (Pi.single k 1) j := by
            rw [Finset.sum_eq_single k]
            · intro l _ hl
              rw [hzero l hl, mul_zero]
            · simp
  refine ⟨j, e.linear (Pi.single k 1) j, ?_, hform⟩
  rw [affine_at_zero e p, Pi.add_apply, hform p] at hj
  simpa [p] using hj

private lemma peak_coordinate_unique {n d : ℕ}
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hpeak : ∀ j : Fin n, ∃ t : Fin d → ℝ,
      1 < L t j ∧ ∀ i : Fin n, i ≠ j → |L t i| < 1)
    {k : Fin d} {j l : Fin n} {a b : ℝ}
    (hj : ∀ t : Fin d → ℝ, L t j = t k * a)
    (hl : ∀ t : Fin d → ℝ, L t l = t k * b)
    (hab : |a| ≤ |b|) :
    j = l := by
  by_contra hne
  obtain ⟨t, ht, hu⟩ := hpeak j
  have hle : |L t j| ≤ |L t l| := by
    rw [hj t, hl t, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)
  have hlt : |L t j| < 1 := hle.trans_lt (hu l (Ne.symm hne))
  exact (not_lt_of_ge (le_abs_self (L t j))) (hlt.trans ht)

private lemma full_axis_coordinate {r n d : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (e : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (hinj : Function.Injective e)
    (he : e '' signedCube d = cubeSection W c)
    (hpeak : ∀ j : Fin n, ∃ t : Fin d → ℝ,
      1 < e.linear t j ∧ ∀ i : Fin n, i ≠ j → |e.linear t i| < 1)
    (k : Fin d) :
    ∃ j : Fin n, ∀ t : Fin d → ℝ, |e.linear t j| = |t k| := by
  obtain ⟨j, a, hp, hj⟩ :=
    facet_coordinate W c hopen e hinj he k 1 (by norm_num)
  obtain ⟨l, b, hm, hl⟩ :=
    facet_coordinate W c hopen e hinj he k (-1) (by norm_num)
  have heq : j = l := by
    rcases le_total |a| |b| with hab | hab
    · exact peak_coordinate_unique e.linear hpeak hj hl hab
    · exact (peak_coordinate_unique e.linear hpeak hl hj hab).symm
  subst l
  have hab : a = b := by
    have h := (hj (Pi.single k 1)).symm.trans (hl (Pi.single k 1))
    simpa using h
  subst b
  have hne : a ≠ 0 := by
    obtain ⟨t, ht, _⟩ := hpeak j
    intro h
    rw [hj t, h, mul_zero] at ht
    norm_num at ht
  have ha : a = 1 ∨ a = -1 := by
    rcases abs_one_cases hp with hp' | hp' <;>
      rcases abs_one_cases hm with hm' | hm'
    · exact (hne (by linarith)).elim
    · left
      linarith
    · right
      linarith
    · exact (hne (by linarith)).elim
  refine ⟨j, ?_⟩
  intro t
  rw [hj t, abs_mul]
  rcases ha with h | h <;> simp [h]

private lemma peak_dimension_bound {r n d : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (e : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    (hinj : Function.Injective e)
    (he : e '' signedCube d = cubeSection W c)
    (hpeak : ∀ j : Fin n, ∃ t : Fin d → ℝ,
      1 < e.linear t j ∧ ∀ i : Fin n, i ≠ j → |e.linear t i| < 1) :
    n ≤ d := by
  have hcoord := full_axis_coordinate W c hopen e hinj he hpeak
  let φ : Fin d → Fin n := fun k => Classical.choose (hcoord k)
  have hφ (k : Fin d) (t : Fin d → ℝ) :
      |e.linear t (φ k)| = |t k| :=
    Classical.choose_spec (hcoord k) t
  have hsurj : Function.Surjective φ := by
    intro j
    obtain ⟨t, ht, hrest⟩ := hpeak j
    by_contra hj
    have hlt (k : Fin d) : |t k| < 1 := by
      rw [← hφ k t]
      exact hrest (φ k) (fun h => hj ⟨k, h⟩)
    have hpos : t ∈ signedCube d := by
      intro k
      exact abs_le.mp (hlt k).le
    have hneg : -t ∈ signedCube d := by
      intro k
      have hk : |(-t) k| ≤ 1 := by
        rw [Pi.neg_apply, abs_neg]
        exact (hlt k).le
      exact abs_le.mp hk
    have hp : e t ∈ cubeSection W c := by
      rw [← he]
      exact ⟨t, hpos, rfl⟩
    have hm : e (-t) ∈ cubeSection W c := by
      rw [← he]
      exact ⟨-t, hneg, rfl⟩
    have h₁ := (hp.1 j).2
    have h₂ := (hm.1 j).1
    rw [affine_at_zero e t, Pi.add_apply] at h₁
    rw [affine_at_zero e (-t), map_neg, Pi.add_apply, Pi.neg_apply] at h₂
    linarith
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective φ hsurj

/-- **Proposition 1.5 (lower bound).**
If `K = cubeSection W c` (`W Wᵀ = 1`, `1 ≤ r < n`, meeting `(-1, 1)^n`) is a parallelotope,
then `1 / √2 ≤ maxColNorm W`. -/
theorem proposition_1_5_lower_proof {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (hpar : IsParallelotope (cubeSection W c)) :
    1 / Real.sqrt 2 ≤ maxColNorm W := by
  by_contra h
  have hsmall : maxColNorm W < 1 / Real.sqrt 2 := lt_of_not_ge h
  obtain ⟨e, hinj, he⟩ := hpar
  have hpeak := exists_coordinate_peak W c hW hopen e he hsmall
  have hd := peak_dimension_bound W c hopen e hinj he hpeak
  rw [affineDim_cubeSection W c hW hopen] at hd
  omega

private def pairA (m : ℕ) {r : ℕ} (i : Fin r) : Fin (2 * r + m) :=
  ⟨2 * i.1, by omega⟩

private def pairB (m : ℕ) {r : ℕ} (i : Fin r) : Fin (2 * r + m) :=
  ⟨2 * i.1 + 1, by omega⟩

private lemma single_entry_norm {r : ℕ} (q : ℝ) (hq : 0 ≤ q)
    (v : Fin r → ℝ) (k : Fin r)
    (h : ∀ i, v i = if i = k then q else 0) :
    euclidNorm v = q := by
  unfold euclidNorm euclidNormSq
  rw [Finset.sum_eq_single k]
  · rw [h k, if_pos rfl, Real.sqrt_sq hq]
  · intro i _ hi
    simp [h i, hi]
  · simp

private lemma paired_image {r n d : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (q : ℝ) (hq : 0 < q)
    (a b : Fin r → Fin n)
    (hmul : ∀ i : Fin r, ∀ x : Fin n → ℝ,
      (W *ᵥ x) i = q * x (a i) + q * x (b i))
    (f : Fin d → Fin n)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hf : ∀ t : Fin d → ℝ, ∀ k : Fin d, L t (f k) = t k)
    (hp : ∀ t : Fin d → ℝ, ∀ i : Fin r, L t (b i) = -L t (a i))
    (ha : ∀ i : Fin r, ∃ k : Fin d, a i = f k)
    (hcover : ∀ j : Fin n, (∃ k : Fin d, j = f k) ∨
      (∃ i : Fin r, j = b i))
    (hd : affineDim (cubeSection W 0) = d) :
    IsParallelotope (cubeSection W 0) := by
  unfold IsParallelotope
  rw [hd]
  refine ⟨L.toAffineMap, ?_, ?_⟩
  · intro t u h
    change L t = L u at h
    funext k
    have hk := congrFun h (f k)
    rw [hf, hf] at hk
    exact hk
  · apply Set.ext
    intro x
    constructor
    · rintro ⟨t, ht, rfl⟩
      change L t ∈ cubeSection W 0
      constructor
      · intro j
        rcases hcover j with ⟨k, rfl⟩ | ⟨i, rfl⟩
        · rw [hf]
          exact ht k
        · obtain ⟨k, hk⟩ := ha i
          rw [hp, hk, hf]
          have htk : |t k| ≤ 1 := abs_le.mpr (ht k)
          have hneg : |-(t k)| ≤ 1 := by
            rw [abs_neg]
            exact htk
          exact abs_le.mp hneg
      · funext i
        rw [hmul, hp, Pi.zero_apply]
        ring
    · intro hx
      let t : Fin d → ℝ := fun k => x (f k)
      refine ⟨t, ?_, ?_⟩
      · intro k
        exact hx.1 (f k)
      · change L t = x
        funext j
        rcases hcover j with ⟨k, rfl⟩ | ⟨i, rfl⟩
        · exact hf t k
        · obtain ⟨k, hk⟩ := ha i
          have hi := congrFun hx.2 i
          rw [hmul, Pi.zero_apply, ← mul_add] at hi
          have hi' := (mul_eq_zero.mp hi).resolve_left hq.ne'
          rw [hp, hk, hf]
          change -(x (f k)) = x (b i)
          rw [hk] at hi'
          linarith

set_option maxHeartbeats 800000 in
private lemma pair_parallelotope (r m : ℕ)
    (W : Matrix (Fin r) (Fin (2 * r + m)) ℝ)
    (q : ℝ) (hq : 0 < q)
    (hmul : ∀ i : Fin r, ∀ x : Fin (2 * r + m) → ℝ,
      (W *ᵥ x) i = q * x (pairA m i) + q * x (pairB m i))
    (hd : affineDim (cubeSection W 0) = r + m) :
    IsParallelotope (cubeSection W 0) := by
  let f : Fin (r + m) → Fin (2 * r + m) := fun k =>
    ⟨if k.1 < r then 2 * k.1 else r + k.1, by split <;> omega⟩
  let g : Fin (2 * r + m) → Fin (r + m) := fun j =>
    ⟨if j.1 < 2 * r then j.1 / 2 else j.1 - r, by split <;> omega⟩
  let σ : Fin (2 * r + m) → ℝ := fun j =>
    if j.1 < 2 * r ∧ j.1 % 2 = 1 then -1 else 1
  let L : (Fin (r + m) → ℝ) →ₗ[ℝ] (Fin (2 * r + m) → ℝ) :=
    { toFun := fun t j => σ j * t (g j)
      map_add' := by
        intro t u
        funext j
        exact mul_add (σ j) (t (g j)) (u (g j))
      map_smul' := by
        intro s t
        funext j
        exact mul_left_comm (σ j) s (t (g j)) }
  have hf (t : Fin (r + m) → ℝ) (k : Fin (r + m)) :
      L t (f k) = t k := by
    have hs : σ (f k) = 1 := by
      unfold σ
      apply if_neg
      dsimp only [f]
      split <;> omega
    have hg : g (f k) = k := by
      apply Fin.ext
      dsimp only [g, f]
      split_ifs <;> omega
    change σ (f k) * t (g (f k)) = t k
    rw [hs, hg, one_mul]
  have hp (t : Fin (r + m) → ℝ) (i : Fin r) :
      L t (pairB m i) = -L t (pairA m i) := by
    have hsa : σ (pairA m i) = 1 := by
      unfold σ
      apply if_neg
      dsimp only [pairA]
      omega
    have hsb : σ (pairB m i) = -1 := by
      unfold σ
      apply if_pos
      dsimp only [pairB]
      omega
    have hg : g (pairB m i) = g (pairA m i) := by
      apply Fin.ext
      dsimp only [g, pairA, pairB]
      split_ifs <;> omega
    change σ (pairB m i) * t (g (pairB m i)) =
      -(σ (pairA m i) * t (g (pairA m i)))
    rw [hsa, hsb, hg, neg_one_mul, one_mul]
  have ha (i : Fin r) : ∃ k : Fin (r + m), pairA m i = f k := by
    refine ⟨⟨i.1, by omega⟩, ?_⟩
    apply Fin.ext
    dsimp only [pairA, f]
    split <;> omega
  have hcover (j : Fin (2 * r + m)) :
      (∃ k : Fin (r + m), j = f k) ∨ (∃ i : Fin r, j = pairB m i) := by
    by_cases h : j.1 < 2 * r ∧ j.1 % 2 = 1
    · right
      refine ⟨⟨j.1 / 2, by omega⟩, ?_⟩
      apply Fin.ext
      dsimp only [pairB]
      omega
    · left
      refine ⟨g j, ?_⟩
      apply Fin.ext
      dsimp only [f, g]
      split_ifs <;> omega
  exact paired_image W q hq (pairA m) (pairB m) hmul f L hf hp ha hcover hd

/-- **Proposition 1.5 (equality family).**
For every `r ≥ 1` and `m ≥ 0` with `n = 2r + m`, there exists `W ∈ ℝ^{r × n}` with
orthonormal rows `(e_{2i} + e_{2i+1}) / √2` such that `K = cubeSection W 0` meets `(-1, 1)^n`,
`maxColNorm W = 1 / √2`, `K` is a parallelotope of affine dimension `r + m`, and
`illuminationNumber K = 2 ^ (r + m)`. -/
theorem proposition_1_5_equality_proof (r m : ℕ) (hr : 1 ≤ r) :
    ∃ W : Matrix (Fin r) (Fin (2 * r + m)) ℝ,
      W * Wᵀ = 1 ∧
      (∀ i : Fin r, ∀ x : Fin (2 * r + m) → ℝ,
        (W *ᵥ x) i = (x ⟨2 * i.1, by omega⟩ + x ⟨2 * i.1 + 1, by omega⟩) / Real.sqrt 2) ∧
      (cubeSection W 0 ∩ openSignedCube (2 * r + m)).Nonempty ∧
      maxColNorm W = 1 / Real.sqrt 2 ∧
      IsParallelotope (cubeSection W 0) ∧
      affineDim (cubeSection W 0) = r + m ∧
      illuminationNumber (cubeSection W 0) = 2 ^ (r + m) := by
  let q : ℝ := 1 / Real.sqrt 2
  have hq : 0 < q := by
    exact div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  have hq2 : q ^ 2 = 1 / 2 := invSqrtTwo_sq
  let W : Matrix (Fin r) (Fin (2 * r + m)) ℝ :=
    Matrix.of fun i j =>
      (if j = pairA m i then q else 0) + (if j = pairB m i then q else 0)
  have hmul (i : Fin r) (x : Fin (2 * r + m) → ℝ) :
      (W *ᵥ x) i = q * x (pairA m i) + q * x (pairB m i) := by
    change (∑ j : Fin (2 * r + m),
      ((if j = pairA m i then q else 0) +
        (if j = pairB m i then q else 0)) * x j) = _
    simp [add_mul, ite_mul, Finset.sum_add_distrib]
  have ha (i k : Fin r) :
      W i (pairA m k) = if i = k then q else 0 := by
    have hab : pairA m k ≠ pairB m i := by
      intro h
      have hh := congrArg Fin.val h
      dsimp only [pairA, pairB] at hh
      omega
    by_cases h : i = k
    · subst k
      simp [W, hab]
    · have haa : pairA m k ≠ pairA m i := by
        intro he
        have hh := congrArg Fin.val he
        dsimp only [pairA] at hh
        omega
      simp [W, h, haa, hab]
  have hb (i k : Fin r) :
      W i (pairB m k) = if i = k then q else 0 := by
    have hba : pairB m k ≠ pairA m i := by
      intro h
      have hh := congrArg Fin.val h
      dsimp only [pairA, pairB] at hh
      omega
    by_cases h : i = k
    · subst k
      simp [W, hba]
    · have hbb : pairB m k ≠ pairB m i := by
        intro he
        have hh := congrArg Fin.val he
        dsimp only [pairB] at hh
        omega
      simp [W, h, hba, hbb]
  have hW : W * Wᵀ = 1 := by
    ext i k
    change (W *ᵥ (fun j => W k j)) i = (1 : Matrix (Fin r) (Fin r) ℝ) i k
    rw [hmul, Matrix.one_apply]
    by_cases h : i = k
    · subst k
      simp [ha, hb]
      nlinarith only [hq2]
    · simp [ha, hb, h, Ne.symm h]
  have hopen : (cubeSection W 0 ∩ openSignedCube (2 * r + m)).Nonempty := by
    refine ⟨0, ⟨?_, ?_⟩, ?_⟩
    · intro j
      norm_num [Set.mem_Icc]
    · funext i
      rw [hmul]
      simp
    · intro j
      norm_num [Set.mem_Ioo]
  have hd : affineDim (cubeSection W 0) = r + m := by
    rw [affineDim_cubeSection W 0 hW hopen]
    omega
  have hpar : IsParallelotope (cubeSection W 0) :=
    pair_parallelotope r m W q hq hmul hd
  have hmax : maxColNorm W = q := by
    apply le_antisymm
    · apply (maxColNorm_le_iff W hq.le).mpr
      intro j
      by_cases hj : ∃ k : Fin r, j = pairA m k ∨ j = pairB m k
      · obtain ⟨k, h | h⟩ := hj
        · subst j
          exact (single_entry_norm q hq.le (col W (pairA m k)) k
            (fun i => ha i k)).le
        · subst j
          exact (single_entry_norm q hq.le (col W (pairB m k)) k
            (fun i => hb i k)).le
      · have hz (i : Fin r) : W i j = 0 := by
          have h₁ : j ≠ pairA m i := fun h => hj ⟨i, Or.inl h⟩
          have h₂ : j ≠ pairB m i := fun h => hj ⟨i, Or.inr h⟩
          simp [W, h₁, h₂]
        simpa [euclidNorm, euclidNormSq, col, hz] using hq.le
    · let k : Fin r := ⟨0, hr⟩
      have hk : euclidNorm (col W (pairA m k)) = q :=
        single_entry_norm q hq.le (col W (pairA m k)) k (fun i => ha i k)
      exact hk.ge.trans (euclidNorm_le_maxColNorm W (pairA m k))
  refine ⟨W, hW, ?_, hopen, hmax, hpar, hd, ?_⟩
  · intro i x
    rw [hmul]
    change q * x (pairA m i) + q * x (pairB m i) =
      (x (pairA m i) + x (pairB m i)) / Real.sqrt 2
    unfold q
    ring
  · rw [illuminationNumber_of_isParallelotope hpar, hd]

end CubeSectionIllumination
