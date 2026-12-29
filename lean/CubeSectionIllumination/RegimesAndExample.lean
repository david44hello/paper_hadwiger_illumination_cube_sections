-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSectionIllumination.Basic
public import CubeSectionIllumination.CosineMoments
public import CubeSectionIllumination.CountingBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open scoped BigOperators Matrix Classical
open Filter Topology

@[expose] public section

namespace CubeSectionIllumination

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

private lemma sq_nonneg_vec {m : ℕ} (v : Fin m → ℝ) :
    0 ≤ euclidNormSq v := by
  exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)

private lemma sq_le_of_norm_le {m : ℕ} (v : Fin m → ℝ) {d : ℝ}
    (h : euclidNorm v ≤ d) : euclidNormSq v ≤ d ^ 2 := by
  unfold euclidNorm at h
  nlinarith [Real.sq_sqrt (sq_nonneg_vec v), Real.sqrt_nonneg (euclidNormSq v)]

private lemma sq_smul_vec {m : ℕ} (v : Fin m → ℝ) (a : ℝ) :
    euclidNormSq (a • v) = a ^ 2 * euclidNormSq v := by
  simp [euclidNormSq, mul_pow, Finset.mul_sum]

private lemma sq_smul_col {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (a : ℝ) (j : Fin n) :
    euclidNormSq (col (a • V) j) = a ^ 2 * euclidNormSq (col V j) := by
  exact sq_smul_vec (col V j) a

private lemma sum_col_sq {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (hV : V * Vᵀ = 1) :
    ∑ j, euclidNormSq (col V j) = (m : ℝ) := by
  unfold euclidNormSq col
  rw [Finset.sum_comm]
  have h : ∀ i : Fin m, ∑ j : Fin n, V i j ^ 2 = 1 := by
    intro i
    simpa [Matrix.mul_apply, pow_two] using
      congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A i i) hV
  simp [h]

private lemma sum_pos_col_sq {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (hV : V * Vᵀ = 1) :
    ∑ j ∈ Finset.univ.filter (fun j => 0 < euclidNormSq (col V j)),
      euclidNormSq (col V j) = (m : ℝ) := by
  rw [Finset.sum_filter]
  convert sum_col_sq V hV using 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · rfl
  · exact (le_antisymm (le_of_not_gt h) (sq_nonneg_vec _)).symm

private lemma const_cov {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (hV : V * Vᵀ = 1) (s : ℝ) :
    weightedCovMatrix V (fun _ => s ^ 2) = s ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  calc
    _ = s ^ 2 • (V * Vᵀ) := by
      ext i k
      simp [weightedCovMatrix, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [hV]

private lemma const_cov_det {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (hV : V * Vᵀ = 1) {s : ℝ} (hs : 0 < s) :
    Real.sqrt (weightedCovMatrix V (fun _ => s ^ 2)).det = s ^ m := by
  rw [const_cov V hV, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin, ← pow_mul, Nat.mul_comm, pow_mul,
    Real.sqrt_sq (by positivity : 0 ≤ s ^ m)]

private lemma const_cov_R {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (hV : V * Vᵀ = 1) {s : ℝ} (hs : 0 < s) :
    posDefInvSqrt (weightedCovMatrix V (fun _ => s ^ 2)) * V = s⁻¹ • V := by
  rw [const_cov V hV, posDefInvSqrt_smul_one hs, Matrix.smul_mul, Matrix.one_mul]

private lemma rank_frame {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (hV : V * Vᵀ = 1) : V.rank = m := by
  have h := rank_posDefInvSqrt_mul
    (weightedCovMatrix_posDef V (fun _ => (1 : ℝ) ^ 2) hV
      (fun _ => by norm_num)) V hV
  rw [const_cov_R V hV (by norm_num : (0 : ℝ) < 1)] at h
  simpa using h

private lemma indep_cost_le {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hcol : ∀ j, euclidNormSq (col R j) ≤ A) :
    indepRoundingCost R ≤ (m : ℝ) * A := by
  unfold indepRoundingCost
  apply csSup_le
  · refine ⟨0, ∅, ?_, by simp⟩
    have h := Matrix.rank_le_card_width
      (R.submatrix id (fun x : (∅ : Finset (Fin n)) => x.1))
    simpa using h
  · rintro x ⟨F, hF, rfl⟩
    have hc : F.card ≤ m := by
      rw [← hF]
      simpa using Matrix.rank_le_card_height (R.submatrix id (fun x : F => x.1))
    calc
      _ ≤ ∑ _j ∈ F, A := Finset.sum_le_sum fun j _ => hcol j
      _ = (F.card : ℝ) * A := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hA

private lemma nested_cost_le {m n : ℕ} (hm : 1 ≤ m)
    (V : Matrix (Fin m) (Fin n) ℝ) (hV : V * Vᵀ = 1)
    {s A : ℝ} (hs : 0 < s) (hA : 0 ≤ A)
    (hcol : ∀ j, euclidNormSq (col V j) ≤ A) :
    nestedRoundingCost (posDefInvSqrt (weightedCovMatrix V (fun _ => s ^ 2)) * V)
      (fun _ => 1) ≤ (m : ℝ) * (A / s ^ 2) := by
  have hQ := weightedCovMatrix_posDef V (fun _ => s ^ 2) hV
    (fun _ => by positivity)
  refine (nestedRoundingCost_le_indepRoundingCost hm _
    (rank_posDefInvSqrt_mul hQ V hV) _ (fun _ => zero_lt_one)).trans ?_
  rw [const_cov_R V hV hs]
  apply indep_cost_le _ (by positivity)
  intro j
  rw [sq_smul_col, inv_pow, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (hcol j) (by positivity)

private lemma prod_rpow_const {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    {x : ℝ} (hx : 0 < x) :
    ∏ i ∈ S, x ^ (a i) = x ^ (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Real.rpow_add hx]

private lemma factor_rows {r l : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    (hP : IsOrthProj P) (hPrank : P.rank = l) :
    ∃ U : Matrix (Fin l) (Fin r) ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = P := by
  let E := EuclideanSpace ℝ (Fin r)
  let e : E ≃ₗ[ℝ] (Fin r → ℝ) := WithLp.linearEquiv 2 ℝ (Fin r → ℝ)
  let S := LinearMap.range P.mulVecLin
  let T : Submodule ℝ E := S.map e.symm.toLinearMap
  let d := Module.finrank ℝ T
  let b : OrthonormalBasis (Fin d) ℝ T := stdOrthonormalBasis ℝ T
  let U : Matrix (Fin d) (Fin r) ℝ :=
    Matrix.of fun i j => e (b i : E) j
  have hU : U * Uᵀ = 1 := by
    ext i j
    have h := (orthonormal_iff_ite.mp b.orthonormal) i j
    change inner ℝ (b i : EuclideanSpace ℝ (Fin r))
      (b j : EuclideanSpace ℝ (Fin r)) = _ at h
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ k : Fin r, (b i : E) k * (b j : E) k) = _
    simpa [dotProduct, mul_comm] using h
  have hfix : ∀ x : T, P *ᵥ e (x : E) = e (x : E) := by
    intro x
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp x.property
    have he' : e (x : E) = y := by
      rw [← he]
      exact e.apply_symm_apply y
    rw [he']
    obtain ⟨z, rfl⟩ := hy
    change P *ᵥ (P *ᵥ z) = P *ᵥ z
    rw [Matrix.mulVec_mulVec, hP.2]
  have hPU : P * Uᵀ = Uᵀ := by
    ext i j
    exact congrFun (hfix (b j)) i
  have hUP : U * P = U := by
    simpa [Matrix.transpose_mul, hP.1] using congrArg Matrix.transpose hPU
  have hcol : ∀ j : Fin r, ∃ x : T, e (x : E) = col P j := by
    intro j
    have hc : col P j ∈ S := by
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, col, Pi.single_apply]
    exact ⟨⟨e.symm (col P j), Submodule.mem_map_of_mem hc⟩,
      e.apply_symm_apply _⟩
  choose x hx using hcol
  let A : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i j => b.toBasis.repr (x j) i
  have hA : Uᵀ * A = P := by
    ext i j
    have h := congrArg (fun y : T => e (y : E) i) (b.toBasis.sum_repr (x j))
    change (e ((↑(∑ k, b.toBasis.repr (x j) k • b.toBasis k) : E)) i) =
      e (x j : E) i at h
    rw [hx j] at h
    simpa [U, A, Matrix.mul_apply, col, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, Finset.sum_apply, mul_comm] using h
  have hAU : A = U := by
    calc
      A = (U * Uᵀ) * A := by rw [hU, Matrix.one_mul]
      _ = U := by rw [Matrix.mul_assoc, hA, hUP]
  have hproj : Uᵀ * U = P := by simpa [hAU] using hA
  have hd : d = l := by
    rw [← hPrank, ← rank_frame U hU]
    apply le_antisymm
    · simpa only [hUP] using Matrix.rank_mul_le_right U P
    · simpa only [hproj] using Matrix.rank_mul_le_right Uᵀ U
  rw [← hd]
  exact ⟨U, hU, hproj⟩

theorem exists_orthonormal_factor_of_isOrthProj {r l : ℕ}
    (P : Matrix (Fin r) (Fin r) ℝ) (hP : IsOrthProj P) (hPrank : P.rank = l) :
    ∃ U : Matrix (Fin l) (Fin r) ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = P := by
  exact factor_rows P hP hPrank

private lemma exp_upper_rat {x b : ℝ} (hb : 0 ≤ b)
    (n m : ℕ) (he : (n : ℝ) * x = m)
    (h : (2.718281829 : ℝ) ^ m < b ^ n) :
    Real.exp x < b := by
  by_contra! h'
  have hp := pow_le_pow_left₀ hb h' n
  rw [← Real.exp_nat_mul, he] at hp
  have hm : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hm] at hp
  have h1 : Real.exp 1 ≤ 2.718281829 := by
    linarith [Real.exp_one_lt_d9]
  exact (not_lt_of_ge (hp.trans (pow_le_pow_left₀ (Real.exp_pos _).le h1 m))) h

private lemma exp_lower_rat {x b : ℝ} (hb : 0 ≤ b)
    (n m : ℕ) (he : (n : ℝ) * x = m)
    (h : b ^ n < (2.718281828 : ℝ) ^ m) :
    b < Real.exp x := by
  by_contra! h'
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le h' n
  rw [← Real.exp_nat_mul, he] at hp
  have hm : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hm] at hp
  have h1 : (2.718281828 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  exact (not_lt_of_ge ((pow_le_pow_left₀ (by norm_num) h1 m).trans hp)) h

private lemma exp_half_le : Real.exp (1 / 2) ≤ 1.649 := by
  exact (exp_upper_rat (by norm_num) 2 1 (by norm_num) (by norm_num)).le

private lemma exp_four_half : (80 : ℝ) ≤ Real.exp (9 / 2) := by
  exact (exp_lower_rat (by norm_num) 2 9 (by norm_num) (by norm_num)).le

private lemma exp_four_seven : (105 : ℝ) ≤ Real.exp (47 / 10) := by
  exact (exp_lower_rat (by norm_num) 10 47 (by norm_num) (by norm_num)).le

private lemma exp_four_eight : (120 : ℝ) ≤ Real.exp (24 / 5) := by
  exact (exp_lower_rat (by norm_num) 5 24 (by norm_num) (by norm_num)).le

private lemma exp_six : (402 : ℝ) ≤ Real.exp 6 := by
  exact (exp_lower_rat (by norm_num) 1 6 (by norm_num) (by norm_num)).le

private lemma geometric_exp_bound {u H : ℝ} (hH : 1 < H)
    (hu : H ≤ Real.exp u) (k : ℕ) :
    Real.exp (-u * ((k : ℝ) ^ 2)) ≤ (H⁻¹) ^ k := by
  have hu0 : 0 < u := by
    have h : Real.exp 0 < Real.exp u := by simpa using hH.trans_le hu
    exact Real.exp_lt_exp.mp h
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    exact_mod_cast (show k ≤ k ^ 2 by
      cases k with
      | zero => simp
      | succ k => nlinarith)
  calc
    _ ≤ Real.exp ((k : ℝ) * (-u)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = (Real.exp u)⁻¹ ^ k := by rw [Real.exp_nat_mul, Real.exp_neg]
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (by
        simpa only [one_div] using
          one_div_le_one_div_of_le (by linarith : 0 < H) hu) k

private lemma theta_le_aux {u H : ℝ} (hH : 1 < H) (hu : H ≤ Real.exp u)
    (S : Finset ℤ) :
    ∑ k ∈ S, Real.exp (-u * (k : ℝ) ^ 2) ≤ 1 + 2 / (H - 1) := by
  let f : ℤ → ℝ := fun k => Real.exp (-u * (k : ℝ) ^ 2)
  let A := S.filter (fun k => 0 ≤ k)
  let B := S.filter (fun k => ¬ 0 ≤ k)
  have hH0 : 0 < H := by linarith
  have hr : H⁻¹ < 1 := (inv_lt_one₀ hH0).2 hH
  have hg := hasSum_geometric_of_lt_one (inv_pos.mpr hH0).le hr
  have ha : ∑ k ∈ A, f k ≤ (1 - H⁻¹)⁻¹ := by
    have hi : Set.InjOn Int.toNat (A : Set ℤ) := by
      intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      omega
    calc
      _ ≤ ∑ k ∈ A, (H⁻¹) ^ k.toNat := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        have hcast : (k.toNat : ℝ) = (k : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hk'
        simpa [f, hcast] using geometric_exp_bound hH hu k.toNat
      _ = ∑ k ∈ A.image Int.toNat, (H⁻¹) ^ k := (Finset.sum_image hi).symm
      _ ≤ _ := by
        rw [← hg.tsum_eq]
        exact hg.summable.sum_le_tsum _ (fun _ _ => by positivity)
  have hb : ∑ k ∈ B, f k ≤ H⁻¹ * (1 - H⁻¹)⁻¹ := by
    let g : ℤ → ℕ := fun k => (-k - 1).toNat
    have hi : Set.InjOn g (B : Set ℤ) := by
      intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      unfold g at hij
      omega
    calc
      _ ≤ ∑ k ∈ B, H⁻¹ * (H⁻¹) ^ (g k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        have he : ((g k + 1 : ℕ) : ℝ) = -(k : ℝ) := by
          have h : ((g k + 1 : ℕ) : ℤ) = -k := by unfold g; omega
          exact_mod_cast h
        have h := geometric_exp_bound hH hu (g k + 1)
        rw [he, neg_sq, pow_succ' (H⁻¹) (g k)] at h
        exact h
      _ = ∑ k ∈ B.image g, H⁻¹ * (H⁻¹) ^ k := by
        rw [Finset.sum_image hi]
      _ ≤ _ := by
        have hs := hg.mul_left H⁻¹
        rw [← hs.tsum_eq]
        exact hs.summable.sum_le_tsum _ (fun _ _ => by positivity)
  change ∑ k ∈ S, f k ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k => 0 ≤ k)]
  refine (add_le_add ha hb).trans_eq ?_
  have hne : 1 - H⁻¹ ≠ 0 := by linarith
  have hne' : H - 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma theta_le {u H : ℝ} (hH : 1 < H) (hu : H ≤ Real.exp u) :
    thetaSum u ≤ 1 + 2 / (H - 1) := by
  unfold thetaSum
  by_cases hs : Summable (fun k : ℤ => Real.exp (-u * (k : ℝ) ^ 2))
  · apply le_of_tendsto hs.hasSum
    exact Eventually.of_forall (theta_le_aux hH hu)
  · rw [tsum_eq_zero_of_not_summable hs]
    have : 0 < H - 1 := by linarith
    positivity

private lemma quad_cap {a s A H u B : ℝ} (ha : 0 < a) (hs : 0 < s)
    (haA : a ≤ A) (hH : 1 < H) (hu : H ≤ Real.exp u) (hu0 : 0 ≤ u)
    (hex : u * (2 * A * (1 + s ^ 2)) ≤ (3.14 : ℝ) ^ 2 * s ^ 2)
    (hB : s / Real.sqrt (1 + s ^ 2) * (1 + 2 / (H - 1)) ≤ B) :
    stdGaussExpect (fun g =>
      |Real.cos (Real.sqrt (a / s ^ 2) * g)| ^ (1 / a)) ≤ B := by
  have hpi : (3.14 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 2
  have harg : u ≤ Real.pi ^ 2 * s ^ 2 / (2 * a * (1 + s ^ 2)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * a * (1 + s ^ 2))).2
    calc
      _ ≤ u * (2 * A * (1 + s ^ 2)) := by gcongr
      _ ≤ _ := hex.trans (mul_le_mul_of_nonneg_right hpi (sq_nonneg _))
  have hfun : (fun g : ℝ =>
      |Real.cos (Real.sqrt (a / s ^ 2) * g)| ^ (1 / a)) =
      (fun g : ℝ => |Real.cos (Real.sqrt a * g / s)| ^ (1 / a)) := by
    funext g
    rw [Real.sqrt_div ha.le, Real.sqrt_sq hs.le, div_mul_eq_mul_div]
  rw [hfun]
  refine (lem_cos_quad ha hs).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (theta_le hH (hu.trans (Real.exp_le_exp.mpr harg))) (by positivity)).trans hB

private lemma sigma_ratio :
    (3 / 10 : ℝ) / Real.sqrt (1 + (3 / 10 : ℝ) ^ 2) ≤ 0.2874 := by
  have h : (0 : ℝ) < 1 + (3 / 10 : ℝ) ^ 2 := by norm_num
  apply (div_le_iff₀ (Real.sqrt_pos.2 h)).2
  nlinarith [Real.sq_sqrt h.le, Real.sqrt_nonneg (1 + (3 / 10 : ℝ) ^ 2)]

private lemma quad_three_tenths {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ (3 / 10 : ℝ) ^ 2) :
    stdGaussExpect (fun g =>
      |Real.cos (Real.sqrt (a / (3 / 10 : ℝ) ^ 2) * g)| ^ (1 / a)) ≤
        3 / 10 := by
  refine quad_cap ha (by norm_num) ha' (by norm_num) exp_four_half
    (by norm_num) (by norm_num) ?_
  exact (mul_le_mul_of_nonneg_right sigma_ratio (by norm_num :
    (0 : ℝ) ≤ 1 + 2 / (80 - 1))).trans (by norm_num)

private lemma illumination_finish {n r I : ℕ} (hrn : r < n)
    (h : (I : ℝ) / 2 ^ n * 2 ^ r < 1) :
    I < 2 ^ (n - r) := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp, one_mul] at h
  have he : (2 : ℝ) ^ n = 2 ^ (n - r) * 2 ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hrn.le]
  rw [he] at h
  have h' := (mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < 2 ^ r)).mp h
  exact_mod_cast h'

private lemma prod_theta_cancel {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (hV : V * Vᵀ = 1) {s : ℝ} (hs : 0 < s) :
    (∏ j ∈ Finset.univ.filter (fun j => 0 < euclidNormSq (col V j)),
      (s ^ 2) ^ (-(euclidNormSq (col V j)) / 2)) = (s ^ m)⁻¹ := by
  let D := Finset.univ.filter (fun j => 0 < euclidNormSq (col V j))
  calc
    _ = ∏ j ∈ D, (s ^ euclidNormSq (col V j))⁻¹ := by
      apply Finset.prod_congr rfl
      intro j _
      rw [← Real.rpow_natCast_mul hs.le, ← Real.rpow_neg hs.le]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [Finset.prod_inv_distrib, prod_rpow_const _ _ hs]
      unfold D
      rw [sum_pos_col_sq V hV, Real.rpow_natCast]

private lemma inner_ball_count {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (hδ : maxColNorm W ≤ 3 / 10)
    (hball : euclidClosedBall c (Real.sqrt (r : ℝ) * maxColNorm W) ⊆ interior (zonotope W)) :
    (illuminationNumber (cubeSection W c) : ℝ) / 2 ^ n ≤
      Real.exp ((r : ℝ) / 2) * (3 / 10 : ℝ) ^ r := by
  let s : ℝ := 3 / 10
  have hs : 0 < s := by norm_num [s]
  let D : Finset (Fin n) := Finset.univ
  let extb : (D → Bool) → Fin n → Bool :=
    fun b k => if h : k ∈ D then b ⟨k, h⟩ else true
  let Q := weightedCovMatrix W (fun _ => s ^ 2)
  let S := Finset.univ.filter (fun b : D → Bool =>
    euclidNormSq (posDefInvSqrt Q *ᵥ
      ((∑ j : D, signOfBool (extb b) j.1 • col W j.1) + -c)) ≤ (r : ℝ))
  have hcos : ∀ j, 0 < euclidNormSq (col W j) →
      stdGaussExpect (fun g =>
        |Real.cos (Real.sqrt (euclidNormSq (col W j) / s ^ 2) * g)| ^
          (1 / euclidNormSq (col W j))) ≤ s := by
    intro j hj
    exact quad_three_tenths hj
      (sq_le_of_norm_le _ ((euclidNorm_le_maxColNorm W j).trans hδ))
  have hcount := fourier_gaussian_sign_count_bound hr W hW
    (fun _ => s ^ 2) (fun _ => by positivity) (fun _ => s) hcos D (-c) (r : ℝ)
  have hcount' : (S.card : ℝ) / 2 ^ n ≤ Real.exp ((r : ℝ) / 2) * s ^ r := by
    change (S.card : ℝ) / 2 ^ D.card ≤
      Real.exp ((r : ℝ) / 2) * Real.sqrt Q.det *
        (∏ j ∈ Finset.univ.filter (fun j => 0 < euclidNormSq (col W j)),
          (s ^ 2) ^ (-(euclidNormSq (col W j)) / 2)) *
        (∏ j ∈ D.filter (fun j => 0 < euclidNormSq (col W j)),
          s ^ euclidNormSq (col W j)) at hcount
    have hD : D.card = n := by simp [D]
    rw [hD, prod_theta_cancel W hW hs, prod_rpow_const _ _ hs] at hcount
    have hsum : ∑ j ∈ D.filter (fun j => 0 < euclidNormSq (col W j)),
        euclidNormSq (col W j) = (r : ℝ) := sum_pos_col_sq W hW
    have hdet : Real.sqrt Q.det = s ^ r := const_cov_det W hW hs
    rw [hsum, Real.rpow_natCast, hdet, mul_assoc _ (s ^ r) (s ^ r)⁻¹,
      mul_inv_cancel₀ (by positivity : s ^ r ≠ 0), mul_one] at hcount
    exact hcount
  let good : (D → Bool) → (Fin n → ℝ) → Prop := fun b v =>
    W *ᵥ v = 0 ∧ ∀ j, IsNonconstantCoord W j → signOfBool (extb b) j * v j < 0
  let dir : (D → Bool) → Fin n → ℝ := fun b => Classical.epsilon (good b)
  have hδ0 : 0 ≤ maxColNorm W := by
    let j : Fin n := ⟨0, by omega⟩
    exact (Real.sqrt_nonneg _).trans (euclidNorm_le_maxColNorm W j)
  have hcost : nestedRoundingCost W (fun _ => 1) ≤
      (r : ℝ) * maxColNorm W ^ 2 := by
    refine (nestedRoundingCost_le_indepRoundingCost hr W (rank_frame W hW)
      _ (fun _ => zero_lt_one)).trans ?_
    apply indep_cost_le W (sq_nonneg _)
    exact fun j => sq_le_of_norm_le _ (euclidNorm_le_maxColNorm W j)
  have hI : illuminationNumber (cubeSection W c) ≤ S.card := by
    refine (illuminationNumber_cubeSection_le_of_vertices hr hrn W c hW hopen
      (V := S.image dir) ?_).trans Finset.card_image_le
    intro x hx
    have hxK : x ∈ cubeSection W c := hx.1
    obtain ⟨y, hy, hagree, hround⟩ := lem_rounding hr W (rank_frame W hW)
      (fun _ => 1) (fun _ => zero_lt_one) x hxK.1
    let b : D → Bool := fun j => decide (y j.1 = 1)
    have hb : signOfBool (extb b) = y := by
      funext j
      rcases hy j with hj | hj <;> norm_num [signOfBool, extb, b, D, hj]
    have hres : euclidNormSq (W *ᵥ y - c) ≤ (r : ℝ) * maxColNorm W ^ 2 := by
      rw [Matrix.mulVec_sub, hxK.2] at hround
      exact hround.trans hcost
    have hint : W *ᵥ signOfBool (extb b) ∈ interior (zonotope W) := by
      apply hball
      rw [hb]
      change Real.sqrt (euclidNormSq (W *ᵥ y - c)) ≤ _
      calc
        _ ≤ Real.sqrt ((r : ℝ) * maxColNorm W ^ 2) := Real.sqrt_le_sqrt hres
        _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ0]
    have hmem : b ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsum : (∑ j : D, signOfBool (extb b) j.1 • col W j.1) = W *ᵥ y := by
        rw [hb]
        have he : (∑ j : D, y j.1 • col W j.1) =
            ∑ j ∈ D, y j • col W j := by
          simpa using (Finset.sum_attach D (fun j => y j • col W j))
        rw [he]
        ext i
        simp [D, Finset.sum_apply, col, Matrix.mulVec, dotProduct, mul_comm]
      rw [hsum, ← sub_eq_add_neg]
      have hQ : posDefInvSqrt Q = s⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
        unfold Q
        rw [const_cov W hW, posDefInvSqrt_smul_one hs]
      rw [hQ, Matrix.smul_mulVec, Matrix.one_mulVec, sq_smul_vec, inv_pow,
        inv_mul_le_iff₀ (by positivity : 0 < s ^ 2)]
      refine hres.trans ?_
      rw [mul_comm (s ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδ 2) (by positivity)
    have ha : ∀ j, |x j| = 1 → signOfBool (extb b) j = x j := by
      rw [hb]
      exact hagree
    obtain ⟨t, v, ht, _, _, hv, hv'⟩ :=
      lem_repair_exists W c hW hopen x hx ⊤ (extb b)
        (isExposedOnFlat_top_of_mem_interior W hW _ hint) ha
    have ht' : t = extb b := by
      funext j
      exact ht j (by simp [flatCols])
    subst t
    have hd : good b (dir b) := Classical.epsilon_spec (show ∃ v, good b v from ⟨v, hv, hv'⟩)
    exact ⟨dir b, Finset.mem_image.mpr ⟨b, hmem, rfl⟩,
      illuminatesBy_of_repaired_dir hrn W c hW hopen _ _ hd.1 hd.2 x hxK ha⟩
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hI)
    (by positivity : (0 : ℝ) ≤ 2 ^ n)).trans hcount'

theorem proposition_1_4_proof {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (hδ : maxColNorm W ≤ 3 / 10)
    (hball : euclidClosedBall c (Real.sqrt (r : ℝ) * maxColNorm W) ⊆ interior (zonotope W)) :
    illuminationNumber (cubeSection W c) < 2 ^ (n - r) := by
  apply illumination_finish hrn
  have h := inner_ball_count hr hrn W c hW hopen hδ hball
  have he : Real.exp ((r : ℝ) / 2) = Real.exp (1 / 2) ^ r := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ r)).trans_lt ?_
  rw [← mul_pow, ← mul_pow]
  apply pow_lt_one₀ (by positivity) _ (by omega)
  linarith [exp_half_le]

private noncomputable def repairTerm (z a : ℝ) : ℝ :=
  (1 - z ^ 2) * czConst z ^ (1 / a) / z ^ 2

private lemma repair_nonneg {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1 / 3) (a : ℝ) :
    0 ≤ repairTerm z a := by
  have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith
  have h2 : 0 < 1 - z := by linarith
  unfold repairTerm czConst
  positivity

private lemma master_const {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (hV : V * Vᵀ = 1) (B : Fin n → ℝ) (t : ℕ) (z M : ℝ)
    {s : ℝ} (hs : 0 < s)
    (hpos : ∀ j, 0 ≤ B j + repairTerm z (euclidNormSq (col V j))) :
    masterDetBound V (fun _ => s ^ 2) B t z M =
      Real.exp (M / 2) * ((z ^ 2) ^ t)⁻¹ *
      ∏ j, (B j + repairTerm z (euclidNormSq (col V j))) ^
        (euclidNormSq (col V j)) := by
  let a : Fin n → ℝ := fun j => euclidNormSq (col V j)
  let F := Finset.univ.filter (fun j => 0 < a j)
  have hp : (∏ j ∈ F, ((B j + repairTerm z (a j)) / s) ^ a j) =
      (∏ j, (B j + repairTerm z (a j)) ^ a j) / s ^ m := by
    have hd : (∏ j ∈ F, s ^ a j) = s ^ m := by
      rw [prod_rpow_const _ _ hs]
      have he : ∑ j ∈ F, a j = (m : ℝ) := sum_pos_col_sq V hV
      rw [he, Real.rpow_natCast]
    have hn : (∏ j ∈ F, (B j + repairTerm z (a j)) ^ a j) =
        ∏ j, (B j + repairTerm z (a j)) ^ a j := by
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro j hj hj'
      have h : ¬ 0 < a j := fun h => hj' (Finset.mem_filter.mpr ⟨hj, h⟩)
      have he : a j = 0 := le_antisymm (le_of_not_gt h) (sq_nonneg_vec _)
      rw [he, Real.rpow_zero]
    calc
      _ = ∏ j ∈ F, (B j + repairTerm z (a j)) ^ a j / s ^ a j := by
        apply Finset.prod_congr rfl
        intro j _
        exact Real.div_rpow (hpos j) hs.le (a j)
      _ = _ := by rw [Finset.prod_div_distrib, hd, hn]
  unfold masterDetBound
  dsimp only
  rw [const_cov_det V hV hs, Real.sqrt_sq hs.le]
  change Real.exp (M / 2) * ((z ^ 2) ^ t)⁻¹ * s ^ m *
      (∏ j ∈ F, ((B j + repairTerm z (a j)) / s) ^ a j) = _
  rw [hp]
  have hne : s ^ m ≠ 0 := by positivity
  change _ = Real.exp (M / 2) * ((z ^ 2) ^ t)⁻¹ *
    ∏ j, (B j + repairTerm z (a j)) ^ a j
  field_simp

private lemma real_prod_le {ι : Type*} (S : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) (h : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hsub : ∀ j ∈ S, j ∈ insert i S :=
      fun j hj => Finset.mem_insert.mpr (Or.inr hj)
    have hi' : i ∈ insert i S := Finset.mem_insert_self _ _
    exact mul_le_mul (h i hi')
      (ih (fun j hj => hf j (hsub j hj)) (fun j hj => h j (hsub j hj)))
      (Finset.prod_nonneg fun j hj => hf j (hsub j hj))
      ((hf i hi').trans (h i hi'))

private lemma uniform_det_bound {r n l t : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (htr : t < r) (hl : l = r - t)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1) (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (U : Matrix (Fin l) (Fin r) ℝ) (hU : U * Uᵀ = 1)
    {s A z E C : ℝ} (hs : 0 < s) (hA : 0 ≤ A)
    (hz : 0 < z) (hz' : z ≤ 1 / 3) (hC : 0 < C)
    (hcol : ∀ j, euclidNormSq (col (U * W) j) ≤ A)
    (hE : Real.exp (A / s ^ 2 / 2) ≤ E)
    (b : ℝ → ℝ)
    (hb : ∀ a, 0 < a → a ≤ A →
      0 ≤ b a ∧
      stdGaussExpect (fun g =>
        |Real.cos (Real.sqrt (a / s ^ 2) * g)| ^ (1 / a)) ≤ b a ∧
      b a + repairTerm z a ≤ C) :
    (illuminationNumber (cubeSection W c) : ℝ) / 2 ^ n ≤
      (E * C) ^ l * ((z ^ 2) ^ t)⁻¹ := by
  let V := U * W
  let a : Fin n → ℝ := fun j => euclidNormSq (col V j)
  let B : Fin n → ℝ := fun j => if 0 < a j then b (a j) else 1
  have hV : V * Vᵀ = 1 := by
    unfold V
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W,
      hW, Matrix.one_mul, hU]
  have hB : ∀ j, 0 < a j →
      stdGaussExpect (fun g =>
        |Real.cos (Real.sqrt (a j / s ^ 2) * g)| ^ (1 / a j)) ≤ B j := by
    intro j hj
    simpa [B, hj] using (hb _ hj (hcol j)).2.1
  have hB0 : ∀ j, a j = 0 → B j = 1 := by
    intro j hj
    simp [B, hj]
  have hpos : ∀ j, 0 ≤ B j + repairTerm z (a j) := by
    intro j
    apply add_nonneg _ (repair_nonneg hz hz' _)
    unfold B
    split_ifs with hj
    · exact (hb _ hj (hcol j)).1
    · norm_num
  have h := theorem_1_3_det_proof hr hrn htr hl W c hW hopen
    (Uᵀ * U) U hU rfl (fun _ => s ^ 2) (fun _ => 1)
    (fun _ => by positivity) (fun _ => zero_lt_one) z hz hz' B hB hB0
  let M := nestedRoundingCost
    (posDefInvSqrt (weightedCovMatrix V (fun _ => s ^ 2)) * V) (fun _ => 1)
  change _ ≤ masterDetBound V (fun _ => s ^ 2) B t z M at h
  rw [master_const V hV B t z M hs hpos] at h
  have hM : M ≤ (l : ℝ) * (A / s ^ 2) :=
    nested_cost_le (by omega) V hV hs hA hcol
  have hexp : Real.exp (M / 2) ≤ E ^ l := by
    calc
      _ ≤ Real.exp ((l : ℝ) * (A / s ^ 2 / 2)) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ = _ := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hE l
  have hprod : (∏ j, (B j + repairTerm z (a j)) ^ a j) ≤ C ^ l := by
    calc
      _ ≤ ∏ j, C ^ a j := by
        apply real_prod_le
        · intro j _
          exact Real.rpow_nonneg (hpos j) _
        · intro j _
          by_cases hj : 0 < a j
          · apply Real.rpow_le_rpow (hpos j) _ hj.le
            simpa [B, hj] using (hb _ hj (hcol j)).2.2
          · have he : a j = 0 := le_antisymm (le_of_not_gt hj) (sq_nonneg_vec _)
            simp [he]
      _ = _ := by
        rw [prod_rpow_const _ _ hC]
        have he : ∑ j, a j = (l : ℝ) := sum_col_sq V hV
        rw [he, Real.rpow_natCast]
  refine h.trans ?_
  have hE0 : 0 < E := (Real.exp_pos _).trans_le hE
  calc
    _ ≤ E ^ l * ((z ^ 2) ^ t)⁻¹ * C ^ l := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hexp (by positivity)
      · exact hprod
      · exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hpos j) _
      · positivity
    _ = _ := by rw [mul_pow]; ring

private lemma quartic_tail {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ (13 / 50 : ℝ) ^ 2) :
    2 * ∑' k : ℕ, Real.exp
      (-(Real.pi ^ 2 * (3 / 10 : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) /
        (2 * a * (1 + (3 / 10 : ℝ) ^ 2))) ≤ 0.005 := by
  let u := Real.pi ^ 2 * (3 / 10 : ℝ) ^ 2 / (2 * a * (1 + (3 / 10 : ℝ) ^ 2))
  have hu : 6 ≤ u := by
    unfold u
    apply (le_div_iff₀ (by positivity : 0 < 2 * a * (1 + (3 / 10 : ℝ) ^ 2))).2
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14) Real.pi_gt_d2.le 2]
  have hge := hasSum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ (402 : ℝ)⁻¹) (by norm_num)
  have hmajor := hge.mul_left (402 : ℝ)⁻¹
  let f : ℕ → ℝ := fun k => Real.exp
    (-(Real.pi ^ 2 * (3 / 10 : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) /
      (2 * a * (1 + (3 / 10 : ℝ) ^ 2)))
  have hf : ∀ k, f k ≤ (402 : ℝ)⁻¹ * ((402 : ℝ)⁻¹) ^ k := by
    intro k
    have h := geometric_exp_bound (by norm_num : (1 : ℝ) < 402)
      (exp_six.trans (Real.exp_le_exp.mpr hu)) (k + 1)
    rw [pow_succ' ((402 : ℝ)⁻¹) k] at h
    unfold f
    convert h using 2
    unfold u
    ring
  have hs : Summable f := Summable.of_nonneg_of_le
    (fun k => (Real.exp_pos _).le) hf hmajor.summable
  have hsum := hs.tsum_le_tsum hf hmajor.summable
  rw [hmajor.tsum_eq] at hsum
  change 2 * ∑' k, f k ≤ _
  linarith

private lemma quartic_cap {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ (13 / 50 : ℝ) ^ 2) :
    stdGaussExpect (fun g =>
      |Real.cos (Real.sqrt (a / (3 / 10 : ℝ) ^ 2) * g)| ^ (1 / a)) ≤
        0.2874 * (1.005 - 0.19 * a) := by
  have hfun : (fun g : ℝ =>
      |Real.cos (Real.sqrt (a / (3 / 10 : ℝ) ^ 2) * g)| ^ (1 / a)) =
      (fun g : ℝ => |Real.cos (Real.sqrt a * g / (3 / 10 : ℝ))| ^ (1 / a)) := by
    funext g
    rw [Real.sqrt_div ha.le, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 10),
      div_mul_eq_mul_div]
  rw [hfun]
  refine (lem_cos_quartic ha (by norm_num : (0 : ℝ) < 3 / 10)).trans ?_
  refine le_trans (b := (3 / 10 : ℝ) / Real.sqrt (1 + (3 / 10 : ℝ) ^ 2) *
    (1.005 - 0.19 * a)) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht := quartic_tail ha ha'
    have hlin : 0.21 * a ≤ a / (4 * (1 + (3 / 10 : ℝ) ^ 2) ^ 2) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4 * (1 + (3 / 10 : ℝ) ^ 2) ^ 2)]
      linarith
    have hquad : 105 * a ^ 2 / (288 * (1 + (3 / 10 : ℝ) ^ 2) ^ 4) ≤
        0.02 * a := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 288 * (1 + (3 / 10 : ℝ) ^ 2) ^ 4)]
      nlinarith [mul_le_mul_of_nonneg_left ha' ha.le]
    linarith only [ht, hlin, hquad]
  · exact mul_le_mul_of_nonneg_right sigma_ratio (by linarith)

private lemma repair_endpoint :
    (224 : ℝ) * (4 / 7 : ℝ) ^ (1 / ((13 / 50 : ℝ) ^ 2)) ≤ 0.0575 := by
  have hx : (0 : ℝ) < 4 / 7 := by norm_num
  have hpow : (4 / 7 : ℝ) ^ (133 / 9 : ℝ) ≤ 0.0575 / 224 := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 0.0575 / 224)
      (by decide : (9 : ℕ) ≠ 0)
    rw [← Real.rpow_mul_natCast hx.le] at hp
    have he : (133 / 9 : ℝ) * (9 : ℕ) = (133 : ℕ) := by norm_num
    rw [he, Real.rpow_natCast] at hp
    norm_num at hp
  have hle : (4 / 7 : ℝ) ^ (1 / ((13 / 50 : ℝ) ^ 2)) ≤
      (4 / 7 : ℝ) ^ (133 / 9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx (by norm_num) (by norm_num)
  linarith [hle.trans hpow]

private lemma repair_linear {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ (13 / 50 : ℝ) ^ 2) :
    repairTerm (1 / 15) a ≤ 0.0575 * a / ((13 / 50 : ℝ) ^ 2) := by
  let A : ℝ := (13 / 50 : ℝ) ^ 2
  let x : ℝ := 4 / 7
  have hA : 0 < A := by norm_num [A]
  have hx : 0 < x := by norm_num [x]
  have hlog : Real.log x ≤ -A := by
    have h := Real.log_le_sub_one_of_pos hx
    norm_num [A, x] at *
    linarith
  have hd : 0 ≤ 1 / a - 1 / A := by
    exact sub_nonneg.mpr (one_div_le_one_div_of_le ha ha')
  have he : A / a ≤ Real.exp (Real.log x * (1 / A - 1 / a)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h := mul_le_mul_of_nonneg_right hlog hd
    have heq : A / a = A * (1 / a - 1 / A) + 1 := by
      field_simp <;> ring
    rw [heq]
    linear_combination h
  have hr : x ^ (1 / a) * (A / a) ≤ x ^ (1 / A) := by
    calc
      _ ≤ x ^ (1 / a) * Real.exp (Real.log x * (1 / A - 1 / a)) :=
        mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hx.le _)
      _ = _ := by
        rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx, ← Real.exp_add]
        congr 1
        ring
  have hbound : 224 * (x ^ (1 / a) * (A / a)) ≤ 0.0575 :=
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 224)).trans repair_endpoint
  have hz : repairTerm (1 / 15) a = 224 * x ^ (1 / a) := by
    unfold repairTerm czConst x
    norm_num
    ring
  rw [hz]
  change _ ≤ 0.0575 * a / A
  apply (le_div_iff₀ hA).2
  have h := (div_le_iff₀ ha).mp
    (show 224 * x ^ (1 / a) * A / a ≤ 0.0575 by
      convert hbound using 1
      ring)
  exact h

theorem theorem_1_1_proof {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (hmax : maxColNorm W ≤ 13 / 50) :
    illuminationNumber (cubeSection W c) < 2 ^ (n - r) := by
  have hE : Real.exp (((13 / 50 : ℝ) ^ 2) / ((3 / 10 : ℝ) ^ 2) / 2) ≤ 1.457 := by
    refine (Real.exp_le_exp.mpr (by norm_num :
      ((13 / 50 : ℝ) ^ 2) / ((3 / 10 : ℝ) ^ 2) / 2 ≤ 47 / 125)).trans ?_
    exact (exp_upper_rat (by norm_num) 125 47 (by norm_num) (by norm_num)).le
  have h := uniform_det_bound (t := 0) (l := r) hr hrn (by omega) (by simp)
    W c hW hopen 1 (by simp)
    (s := 3 / 10) (A := (13 / 50 : ℝ) ^ 2) (z := 1 / 15)
    (E := 1.457) (C := 0.343)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro j
      rw [Matrix.one_mul]
      exact sq_le_of_norm_le _ ((euclidNorm_le_maxColNorm W j).trans hmax))
    hE (fun a => 0.2874 * (1.005 - 0.19 * a))
    (by
      intro a ha ha'
      refine ⟨by linarith, quartic_cap ha ha', ?_⟩
      have hd := (le_div_iff₀
        (by norm_num : (0 : ℝ) < (13 / 50 : ℝ) ^ 2)).mp (repair_linear ha ha')
      linarith only [hd, ha'])
  simp only [pow_zero, inv_one, mul_one] at h
  apply illumination_finish hrn
  refine (mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ r)).trans_lt ?_
  rw [← mul_pow]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

private lemma projected_col_sq {r n l : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (U : Matrix (Fin l) (Fin r) ℝ)
    (hU : U * Uᵀ = 1) (j : Fin n) :
    euclidNormSq (col (U * W) j) = euclidNormSq (col (Uᵀ * U * W) j) := by
  have hdiag {k : ℕ} (V : Matrix (Fin k) (Fin n) ℝ) :
      euclidNormSq (col V j) = (Vᵀ * V) j j := by
    simp [euclidNormSq, col, Matrix.mul_apply, pow_two]
  rw [hdiag, hdiag]
  have he : (Uᵀ * U * W)ᵀ * (Uᵀ * U * W) = (U * W)ᵀ * (U * W) := by
    rw [Matrix.mul_assoc Uᵀ U W, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul]
  rw [he]

private lemma repair_integer_cap {z a : ℝ} {N : ℕ}
    (ha : 0 < a) (hN : (N : ℝ) * a ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 1 / 3) :
    repairTerm z a ≤ (1 - z ^ 2) * czConst z ^ N / z ^ 2 := by
  have h1 : 0 < 1 - z := by linarith
  have hc : 0 < czConst z := by
    unfold czConst
    positivity
  have hc' : czConst z ≤ 1 := by
    unfold czConst
    rw [div_le_iff₀ (by positivity : 0 < 2 * (1 - z))]
    linarith
  have hle := Real.rpow_le_rpow_of_exponent_ge hc hc' ((le_div_iff₀ ha).2 hN)
  rw [Real.rpow_natCast] at hle
  unfold repairTerm
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (by nlinarith)) (sq_nonneg _)

private lemma regime_finish {r n t I k : ℕ} (hrn : r < n) (htr : t < r)
    {z C : ℝ} (hz : 0 < z) (hC : 0 < C)
    (hk : k * t ≤ r - t)
    (hc : 2 * (1.649 * C) < 1)
    (hp : (2 * (1.649 * C)) ^ k * (2 / z ^ 2) < 1)
    (h : (I : ℝ) / 2 ^ n ≤ (1.649 * C) ^ (r - t) * ((z ^ 2) ^ t)⁻¹) :
    I < 2 ^ (n - r) := by
  apply illumination_finish hrn
  refine (mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ r)).trans_lt ?_
  let x := 2 * (1.649 * C)
  let y := 2 / z ^ 2
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have he : (1.649 * C) ^ (r - t) * ((z ^ 2) ^ t)⁻¹ * 2 ^ r =
      x ^ (r - t) * y ^ t := by
    have h2 : (2 : ℝ) ^ r = 2 ^ (r - t) * 2 ^ t := by
      rw [← pow_add, Nat.sub_add_cancel htr.le]
    unfold x y
    rw [h2, mul_pow (2 : ℝ) (1.649 * C), div_pow, div_eq_mul_inv]
    ring
  rw [he]
  by_cases ht : t = 0
  · subst t
    simp only [Nat.sub_zero, pow_zero, mul_one]
    exact pow_lt_one₀ hx.le hc (by omega)
  · have hsplit : r - t = (r - t - k * t) + k * t :=
      (Nat.sub_add_cancel hk).symm
    calc
      _ = x ^ (r - t - k * t) * (x ^ k * y) ^ t := by
        rw [mul_pow (x ^ k) y, ← pow_mul x k t, ← mul_assoc,
          ← pow_add, Nat.sub_add_cancel hk]
      _ ≤ 1 * (x ^ k * y) ^ t := by
        exact mul_le_mul_of_nonneg_right (pow_le_one₀ hx.le hc.le) (by positivity)
      _ < 1 := by
        rw [one_mul]
        exact pow_lt_one₀ (by positivity) hp ht

private lemma exceptional_regime {r n t : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (htr : t < r) (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1) (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (U : Matrix (Fin (r - t)) (Fin r) ℝ) (hU : U * Uᵀ = 1)
    {s z B C u H : ℝ} {N k : ℕ}
    (hs : 0 < s) (hz : 0 < z) (hz' : z ≤ 1 / 3)
    (hB : 0 ≤ B) (hC : 0 < C)
    (hmax : maxColNorm (Uᵀ * U * W) ≤ s)
    (hN : (N : ℝ) * s ^ 2 ≤ 1)
    (hH : 1 < H) (hu : H ≤ Real.exp u) (hu0 : 0 ≤ u)
    (hex : u * (2 * s ^ 2 * (1 + s ^ 2)) ≤ (3.14 : ℝ) ^ 2 * s ^ 2)
    (hb : s * (1 + 2 / (H - 1)) ≤ B)
    (hd : B + (1 - z ^ 2) * czConst z ^ N / z ^ 2 ≤ C)
    (hk : k * t ≤ r - t)
    (hc : 2 * (1.649 * C) < 1)
    (hp : (2 * (1.649 * C)) ^ k * (2 / z ^ 2) < 1) :
    illuminationNumber (cubeSection W c) < 2 ^ (n - r) := by
  have hcol : ∀ j, euclidNormSq (col (U * W) j) ≤ s ^ 2 := by
    intro j
    rw [projected_col_sq W U hU]
    exact sq_le_of_norm_le _ ((euclidNorm_le_maxColNorm _ _).trans hmax)
  have hE : Real.exp (s ^ 2 / s ^ 2 / 2) ≤ 1.649 := by
    rw [div_self (by positivity : s ^ 2 ≠ 0)]
    exact exp_half_le
  refine regime_finish hrn htr hz hC hk hc hp ?_
  refine uniform_det_bound hr hrn htr rfl W c hW hopen U hU hs
    (sq_nonneg s) hz hz' hC hcol hE (fun _ => B) ?_
  intro a ha ha'
  refine ⟨hB, quad_cap ha hs ha' hH hu hu0 hex ?_, ?_⟩
  · have hsqrt : 1 ≤ Real.sqrt (1 + s ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg s]
    have hratio : s / Real.sqrt (1 + s ^ 2) ≤ s := by
      exact div_le_self hs.le hsqrt
    have hH' : 0 < H - 1 := by linarith
    exact (mul_le_mul_of_nonneg_right hratio (by positivity)).trans hb
  · exact (add_le_add_right (repair_integer_cap ha
      ((mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg N)).trans hN) hz hz') B).trans hd

theorem theorem_1_2_proof {r n t : ℕ} (hr : 1 ≤ r) (hrn : r < n) (htr : t < r)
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
  obtain ⟨U, hU, hUP⟩ := exists_orthonormal_factor_of_isOrthProj P hP hPrank
  rw [← hUP] at hregime
  rcases hregime with ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, hm⟩
  · have ht' : 9 * t ≤ r := by
      exact_mod_cast (show 9 * (t : ℝ) ≤ r by linarith)
    exact exceptional_regime hr hrn htr W c hW hopen U hU
      (s := 1 / 6) (z := 2 / 9) (B := 0.17) (C := 0.18)
      (N := 36) (k := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hm (by norm_num) (by norm_num) exp_four_seven
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [czConst])
      (by omega) (by norm_num) (by norm_num)
  · have ht' : 5 * t ≤ r := by
      exact_mod_cast (show 5 * (t : ℝ) ≤ r by linarith)
    exact exceptional_regime hr hrn htr W c hW hopen U hU
      (s := 1 / 8) (z := 7 / 25) (B := 0.1272) (C := 0.1335)
      (N := 64) (k := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hm (by norm_num) (by norm_num) exp_four_eight
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [czConst])
      (by omega) (by norm_num) (by norm_num)
  · have ht' : 3 * t ≤ r := by
      exact_mod_cast (show 3 * (t : ℝ) ≤ r by linarith)
    exact exceptional_regime hr hrn htr W c hW hopen U hU
      (s := 1 / 17) (z := 3 / 10) (B := 0.060) (C := 0.061)
      (N := 128) (k := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hm (by norm_num) (by norm_num) exp_four_seven
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [czConst])
      (by omega) (by norm_num) (by norm_num)

private abbrev ExMat := Matrix (Fin 2) (Fin 213) ℝ

private noncomputable def exR (W : ExMat) : ExMat := (3 / 10 : ℝ)⁻¹ • W

private noncomputable def exProd (W : ExMat) : ℝ :=
  ∏ j, ((3 / 10 : ℝ) + repairTerm (1 / 15) (euclidNormSq (col W j))) ^
    (euclidNormSq (col W j))

private lemma ex_col_sq (j : Fin 213) :
    euclidNormSq (col exampleW0 j) =
      if j.val < 13 then (1 / 13 : ℝ) else 1 / 200 := by
  by_cases hj : j.val < 13
  · simp [euclidNormSq, col, exampleW0, hj, Fin.sum_univ_two,
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  · simp [euclidNormSq, col, exampleW0, hj, Fin.sum_univ_two,
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 200)]

private lemma ex_card_first :
    (Finset.univ.filter (fun j : Fin 213 => j.val < 13)).card = 13 := by
  decide

private lemma ex_card_last :
    (Finset.univ.filter (fun j : Fin 213 => ¬ j.val < 13)).card = 200 := by
  decide

private lemma ex_frame : exampleW0 * exampleW0ᵀ = 1 := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin 213 => j.val < 13)]
  have hfirst :
      (∑ j ∈ Finset.univ.filter (fun j : Fin 213 => j.val < 13),
        exampleW0 i j * exampleW0 k j) =
      13 * ((if i = 0 then 1 / Real.sqrt 13 else 0) *
        (if k = 0 then 1 / Real.sqrt 13 else 0)) := by
    have h := Finset.sum_congr
      (s₁ := Finset.univ.filter (fun j : Fin 213 => j.val < 13))
      (s₂ := Finset.univ.filter (fun j : Fin 213 => j.val < 13)) rfl
      (f := fun j => exampleW0 i j * exampleW0 k j)
      (g := fun _ => (if i = 0 then 1 / Real.sqrt 13 else 0) *
        (if k = 0 then 1 / Real.sqrt 13 else 0))
      (by
        intro j hj
        simp [exampleW0, (Finset.mem_filter.mp hj).2])
    rw [h, Finset.sum_const, ex_card_first]
    simp
  have hlast :
      (∑ j ∈ Finset.univ.filter (fun j : Fin 213 => ¬ j.val < 13),
        exampleW0 i j * exampleW0 k j) =
      200 * ((if i = 1 then 1 / Real.sqrt 200 else 0) *
        (if k = 1 then 1 / Real.sqrt 200 else 0)) := by
    calc
      _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin 213 => ¬ j.val < 13),
          (if i = 1 then 1 / Real.sqrt 200 else 0) *
          (if k = 1 then 1 / Real.sqrt 200 else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [exampleW0, (Finset.mem_filter.mp hj).2]
      _ = _ := by rw [Finset.sum_const, ex_card_last]; simp
  rw [hfirst, hlast]
  fin_cases i <;> fin_cases k <;>
    norm_num [Matrix.one_apply, ← sq, div_pow, Real.sq_sqrt]

private noncomputable def rotateEx (a : ℝ) : ExMat :=
  Matrix.of fun i j =>
    if j = 0 then
      Real.cos a * exampleW0 i 0 + Real.sin a * exampleW0 i 13
    else if j = 13 then
      -Real.sin a * exampleW0 i 0 + Real.cos a * exampleW0 i 13
    else exampleW0 i j

private lemma rotateEx_zero : rotateEx 0 = exampleW0 := by
  ext i j
  by_cases h : j = 0
  · subst j
    simp [rotateEx]
  · by_cases h' : j = 13
    · subst j
      simp [rotateEx]
    · simp [rotateEx, h, h']

private lemma rotateEx_frame (a : ℝ) : rotateEx a * (rotateEx a)ᵀ = 1 := by
  rw [← ex_frame]
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  let d : Fin 213 → ℝ := fun j =>
    rotateEx a i j * rotateEx a k j - exampleW0 i j * exampleW0 k j
  have hd : ∀ j, d j = (if j = 0 then d 0 else 0) +
      (if j = 13 then d 13 else 0) := by
    intro j
    by_cases h : j = 0
    · subst j
      simp
    by_cases h' : j = 13
    · subst j
      simp
    simp [d, rotateEx, h, h']
  have hsum : ∑ j, d j = 0 := by
    calc
      _ = ∑ j : Fin 213, ((if j = 0 then d 0 else 0) +
          (if j = 13 then d 13 else 0)) := by
        exact Finset.sum_congr rfl fun j _ => hd j
      _ = d 0 + d 13 := by simp [Finset.sum_add_distrib]
      _ = 0 := by
        simp only [d, rotateEx, Matrix.of_apply]
        norm_num
        linear_combination
          (exampleW0 i 0 * exampleW0 k 0 + exampleW0 i 13 * exampleW0 k 13) *
            Real.sin_sq_add_cos_sq a
  exact sub_eq_zero.mp (by simpa only [d, Finset.sum_sub_distrib] using hsum)

private lemma rotateEx_indep {a : ℝ} (ha : 0 < a) (ha' : a < Real.pi) :
    LinearIndependent ℝ (fun k : Fin 2 => col (rotateEx a) ⟨k.1, by omega⟩) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 := congrFun hg (1 : Fin 2)
  have h0 := congrFun hg (0 : Fin 2)
  have hs : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha ha').ne'
  have h200 : Real.sqrt 200 ≠ 0 := by positivity
  have h13 : Real.sqrt 13 ≠ 0 := by positivity
  norm_num [Fin.sum_univ_two, col, rotateEx, exampleW0, Finset.sum_apply] at h1 h0
  have hg0 : g 0 = 0 := by
    by_contra hn
    simp [hn, hs, h200] at h1
  have hg1 : g 1 = 0 := by
    by_contra hn
    simp [hg0, hn, h13] at h0
  intro i
  fin_cases i <;> assumption

private lemma ex_perturb (ε : ℝ) (hε : 0 < ε) :
    ∃ W : Matrix (Fin 2) (Fin 213) ℝ,
      W * Wᵀ = 1 ∧
      (∀ i j, |W i j - exampleW0 i j| < ε) ∧
      LinearIndependent ℝ (fun k : Fin 2 => col W ⟨k.1, by omega⟩) := by
  have hclose : ∀ᶠ a : ℝ in 𝓝 0, ∀ i j, |rotateEx a i j - exampleW0 i j| < ε := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hc : Continuous (fun a : ℝ => |rotateEx a i j - exampleW0 i j|) := by
      unfold rotateEx
      simp only [Matrix.of_apply]
      split_ifs <;> fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [rotateEx_zero] using hε))
  have hright : ∀ᶠ a : ℝ in 𝓝[>] 0,
      (∀ i j, |rotateEx a i j - exampleW0 i j| < ε) ∧ a < Real.pi ∧ 0 < a := by
    filter_upwards [hclose.filter_mono nhdsWithin_le_nhds,
      (gt_mem_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with a ha hp hpos
    exact ⟨ha, hp, hpos⟩
  obtain ⟨a, ha, hp, hpos⟩ := hright.exists
  exact ⟨rotateEx a, rotateEx_frame a, ha, rotateEx_indep hpos hp⟩

private lemma ex_prod_value :
    exProd exampleW0 =
      ((3 / 10 : ℝ) + 224 * (4 / 7 : ℝ) ^ (13 : ℕ)) *
      ((3 / 10 : ℝ) + 224 * (4 / 7 : ℝ) ^ (200 : ℕ)) := by
  let f : ℝ → ℝ := fun a => ((3 / 10 : ℝ) + repairTerm (1 / 15) a) ^ a
  have he (m : ℕ) (hm : 0 < m) :
      f (1 / (m : ℝ)) ^ m = 3 / 10 + 224 * (4 / 7 : ℝ) ^ m := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hd : repairTerm (1 / 15) (1 / (m : ℝ)) = 224 * (4 / 7 : ℝ) ^ m := by
      unfold repairTerm czConst
      rw [one_div_one_div, Real.rpow_natCast]
      norm_num
      ring
    unfold f
    rw [hd, ← Real.rpow_mul_natCast (by positivity), one_div_mul_cancel hm'.ne',
      Real.rpow_one]
  change (∏ j, f (euclidNormSq (col exampleW0 j))) = _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun j : Fin 213 => j.val < 13)]
  have h1 :
      (∏ j ∈ Finset.univ.filter (fun j : Fin 213 => j.val < 13),
        f (euclidNormSq (col exampleW0 j))) = f (1 / 13) ^ 13 := by
    calc
      _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin 213 => j.val < 13),
          f (1 / 13) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [ex_col_sq, if_pos (Finset.mem_filter.mp hj).2]
      _ = _ := by rw [Finset.prod_const, ex_card_first]
  have h2 :
      (∏ j ∈ Finset.univ.filter (fun j : Fin 213 => ¬ j.val < 13),
        f (euclidNormSq (col exampleW0 j))) = f (1 / 200) ^ 200 := by
    calc
      _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin 213 => ¬ j.val < 13),
          f (1 / 200) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [ex_col_sq, if_neg (Finset.mem_filter.mp hj).2]
      _ = _ := by rw [Finset.prod_const, ex_card_last]
  rw [h1, h2]
  simpa using congrArg₂ (fun x y : ℝ => x * y)
    (he 13 (by decide)) (he 200 (by decide))

private lemma ex_prod_bounds :
    (0.13 : ℝ) < exProd exampleW0 ∧ exProd exampleW0 < 0.15 := by
  rw [ex_prod_value]
  norm_num

private lemma ex_sq_cont (j : Fin 213) :
    Continuous (fun W : ExMat => euclidNormSq (col W j)) := by
  unfold euclidNormSq col
  fun_prop

private lemma ex_prod_cont :
    ContinuousAt exProd exampleW0 := by
  unfold exProd
  generalize (Finset.univ : Finset (Fin 213)) = S
  induction S using Finset.induction_on
  · simp only [Finset.prod_empty]
    exact continuousAt_const
  rename_i j T hjT ih
  simp only [Finset.prod_insert hjT]
  refine ContinuousAt.mul ?_ ih
  have hj : 0 < euclidNormSq (col exampleW0 j) := by
    rw [ex_col_sq]
    split <;> norm_num
  have hc := (ex_sq_cont j).continuousAt (x := exampleW0)
  have hd : ContinuousAt
      (fun W : ExMat => repairTerm (1 / 15) (euclidNormSq (col W j))) exampleW0 := by
    unfold repairTerm
    have hz : (0 : ℝ) < czConst (1 / 15) := by norm_num [czConst]
    have he : ContinuousAt (fun W : ExMat => 1 / euclidNormSq (col W j))
        exampleW0 := continuousAt_const.div hc hj.ne'
    have hp : ContinuousAt (fun W : ExMat =>
        czConst (1 / 15) ^ (1 / euclidNormSq (col W j))) exampleW0 :=
      continuousAt_const.rpow he (Or.inl hz.ne')
    exact (continuousAt_const.mul hp).div_const _
  exact (continuousAt_const.add hd).rpow hc
    (Or.inl (by
      have h := repair_nonneg (by norm_num : (0 : ℝ) < 1 / 15) (by norm_num)
        (euclidNormSq (col exampleW0 j))
      change (3 / 10 : ℝ) + repairTerm (1 / 15) (euclidNormSq (col exampleW0 j)) ≠ 0
      linarith))

private lemma ex_lambda_test (R : ExMat) (F : Finset (Fin 213))
    (u : Fin 213 → ℝ) (hu : u ≠ 0) (hs : ∀ j, j ∉ F → u j = 0)
    (hF : F.Nonempty) :
    lambdaF R (fun _ => 1) F ≤
      euclidNormSq (R *ᵥ u) / ∑ j ∈ F, (u j) ^ 2 := by
  unfold lambdaF
  rw [if_pos hF]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro q ⟨v, _, _, rfl⟩
    exact div_nonneg (sq_nonneg_vec _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg zero_le_one (sq_nonneg _))
  · exact ⟨u, hu, hs, by simp⟩

private lemma ex_lambda_col (R : ExMat) (F : Finset (Fin 213))
    (j : Fin 213) (hj : j ∈ F) :
    lambdaF R (fun _ => 1) F ≤ euclidNormSq (col R j) := by
  let v : Fin 213 → ℝ := Pi.single j 1
  have hv : v ≠ 0 := by
    intro h
    have hh := congrFun h j
    simp [v] at hh
  have hs : ∀ k, k ∉ F → v k = 0 := by
    intro k hk
    have h : k ≠ j := by rintro rfl; exact hk hj
    simp [v, Pi.single_apply, h]
  have hmul : R *ᵥ v = col R j := by
    ext i
    simp [v, col, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsum : ∑ k ∈ F, v k ^ 2 = 1 := by
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [v]
    · intro k _ hk
      simp [v, Pi.single_apply, hk]
  have h := ex_lambda_test R F v hv hs ⟨j, hj⟩
  rwa [hmul, hsum, div_one] at h

private lemma ex_lambda_equal_cols (R : ExMat) (F : Finset (Fin 213))
    (i j : Fin 213) (hi : i ∈ F) (hj : j ∈ F) (hne : i ≠ j)
    (he : col R i = col R j) :
    lambdaF R (fun _ => 1) F ≤ 0 := by
  let v : Fin 213 → ℝ := Pi.single i 1 - Pi.single j 1
  have hv : v ≠ 0 := by
    intro h
    have hh := congrFun h i
    simp [v, Pi.single_apply, hne] at hh
  have hs : ∀ k, k ∉ F → v k = 0 := by
    intro k hk
    have hki : k ≠ i := by rintro rfl; exact hk hi
    have hkj : k ≠ j := by rintro rfl; exact hk hj
    simp [v, Pi.single_apply, hki, hkj]
  have hmul : R *ᵥ v = 0 := by
    unfold v
    rw [Matrix.mulVec_sub]
    have hm (k : Fin 213) : R *ᵥ Pi.single k 1 = col R k := by
      ext a
      simp [col, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hm, hm, he, sub_self]
  have h := ex_lambda_test R F v hv hs ⟨i, hi⟩
  simpa [hmul, euclidNormSq] using h

private lemma ex_ordered_lt (j : Fin 2 ↪ Fin 213) :
    orderedBasisCost (exR exampleW0) (fun _ => 1) j < 1 := by
  let R := exR exampleW0
  let F := embPrefix j 0
  let G := embPrefix j 1
  have hf : j 0 ∈ F := by
    exact Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
  have hg0 : j 0 ∈ G := by
    exact Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, rfl⟩
  have hg1 : j 1 ∈ G := by
    exact Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
  have hcol (k : Fin 213) :
      euclidNormSq (col R k) =
        if k.val < 13 then (100 / 117 : ℝ) else 1 / 18 := by
    unfold R exR
    rw [sq_smul_col, ex_col_sq]
    split <;> norm_num
  have h0 := ex_lambda_col R F (j 0) hf
  rw [hcol] at h0
  have h0' : lambdaF R (fun _ => 1) F ≤ 100 / 117 := by
    split_ifs at h0 <;> linarith
  have h1 : lambdaF R (fun _ => 1) G ≤ 1 / 18 := by
    by_cases hi : (j 0).val < 13
    · by_cases hj : (j 1).val < 13
      · have he : col R (j 0) = col R (j 1) := by
          ext k
          simp [R, exR, col, exampleW0, hi, hj]
        exact (ex_lambda_equal_cols R G _ _ hg0 hg1
          (j.injective.ne (by decide : (0 : Fin 2) ≠ 1)) he).trans (by norm_num)
      · have h := ex_lambda_col R G _ hg1
        rwa [hcol, if_neg hj] at h
    · have h := ex_lambda_col R G _ hg0
      rwa [hcol, if_neg hi] at h
  unfold orderedBasisCost
  rw [Fin.sum_univ_two, one_mul, one_mul]
  change lambdaF R (fun _ => 1) F + lambdaF R (fun _ => 1) G < 1
  linarith

private lemma ex_nested_eventually :
    ∀ᶠ W : ExMat in 𝓝 exampleW0, nestedRoundingCost (exR W) (fun _ => 1) ≤ 1 := by
  have hc : Continuous exR := by
    unfold exR
    fun_prop
  have h : ∀ᶠ W : ExMat in 𝓝 exampleW0, ∀ j : Fin 2 ↪ Fin 213,
      orderedBasisCost (exR W) (fun _ => 1) j < 1 := by
    rw [Filter.eventually_all]
    intro j
    have hcont : Continuous (fun W : ExMat =>
        orderedBasisCost (exR W) (fun _ => 1) j) := by
      simp only [orderedBasisCost, Fin.sum_univ_two, one_mul]
      exact ((continuous_lambdaF (l := 2) (fun _ => 1) (fun _ => zero_lt_one)
        (embPrefix j 0)).comp hc).add
        ((continuous_lambdaF (l := 2) (fun _ => 1) (fun _ => zero_lt_one)
          (embPrefix j 1)).comp hc)
    exact hcont.continuousAt.eventually (gt_mem_nhds (ex_ordered_lt j))
  filter_upwards [h] with W hW
  unfold nestedRoundingCost
  let S := {s : ℝ | ∃ j : Fin 2 ↪ Fin 213,
    ((exR W).submatrix id j).rank = 2 ∧
      s = orderedBasisCost (exR W) (fun _ => 1) j}
  change sSup S ≤ 1
  by_cases hn : S.Nonempty
  · apply csSup_le hn
    rintro x ⟨j, _, rfl⟩
    exact (hW j).le
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    norm_num

private lemma ex_indep_rank (W : ExMat)
    (hli : LinearIndependent ℝ (fun k : Fin 2 => col W ⟨k.1, by omega⟩)) :
    let F : Finset (Fin 213) := {0, 1}
    ((exR W).submatrix id (fun x : F => x.1)).rank = F.card := by
  let F : Finset (Fin 213) := {0, 1}
  let A := (exR W).submatrix id (fun x : F => x.1)
  have hspan : Submodule.span ℝ
      (Set.range (fun k : Fin 2 => col W ⟨k.1, by omega⟩)) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank
    simp
  have hsur : LinearMap.range A.mulVecLin = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    let j : Fin 213 := ⟨k.1, by omega⟩
    have hj : j ∈ F := by
      unfold j F
      fin_cases k <;> decide
    let p : F := ⟨j, hj⟩
    let v : F → ℝ := Pi.single p (3 / 10)
    refine ⟨v, ?_⟩
    ext i
    change (∑ q : F, A i q * v q) = W i j
    rw [Finset.sum_eq_single p]
    · have hv : v p = 3 / 10 := by simp [v]
      rw [hv]
      change ((3 / 10 : ℝ)⁻¹ * W i j) * (3 / 10) = W i j
      ring
    · intro q _ hq
      simp [v, Pi.single_apply, hq]
    · simp
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  have honto := LinearMap.range_eq_top.mp hsur
  choose v hv using fun k : Fin 2 => honto (col I k)
  let B : Matrix F (Fin 2) ℝ := Matrix.of fun i k => v k i
  have hAB : A * B = I := by
    ext i k
    exact congrFun (hv k) i
  have hI : I.rank = 2 := rank_frame I (by simp [I])
  change A.rank = F.card
  apply le_antisymm
  · simpa using Matrix.rank_le_card_width A
  · have h := Matrix.rank_mul_le_left A B
    rw [hAB, hI] at h
    simpa [F] using h

private lemma ex_indep_lower (W : ExMat)
    (hli : LinearIndependent ℝ (fun k : Fin 2 => col W ⟨k.1, by omega⟩)) :
    euclidNormSq (col (exR W) 0) + euclidNormSq (col (exR W) 1) ≤
      indepRoundingCost (exR W) := by
  let R := exR W
  let F : Finset (Fin 213) := {0, 1}
  have hF : (R.submatrix id (fun x : F => x.1)).rank = F.card := ex_indep_rank W hli
  unfold indepRoundingCost
  apply le_csSup
  · refine ⟨∑ j, euclidNormSq (col R j), ?_⟩
    rintro v ⟨G, _, rfl⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
      (fun j _ _ => sq_nonneg_vec _)
  · exact ⟨F, hF, by simp [F, R]⟩

private lemma ex_neighborhood :
    ∀ᶠ W : ExMat in 𝓝 exampleW0,
      (∀ j, euclidNormSq (col W j) < (3 / 10 : ℝ) ^ 2) ∧
      (0.13 : ℝ) < exProd W ∧ exProd W < 0.15 ∧
      nestedRoundingCost (exR W) (fun _ => 1) ≤ 1 ∧
      3 / 2 < euclidNormSq (col (exR W) 0) + euclidNormSq (col (exR W) 1) := by
  have hcol : ∀ᶠ W : ExMat in 𝓝 exampleW0,
      ∀ j, euclidNormSq (col W j) < (3 / 10 : ℝ) ^ 2 := by
    rw [Filter.eventually_all]
    intro j
    have h : euclidNormSq (col exampleW0 j) < (3 / 10 : ℝ) ^ 2 := by
      rw [ex_col_sq]
      split <;> norm_num
    exact (ex_sq_cont j).continuousAt.eventually (gt_mem_nhds h)
  have hc : Continuous exR := by
    unfold exR
    fun_prop
  have hind : ∀ᶠ W : ExMat in 𝓝 exampleW0,
      3 / 2 < euclidNormSq (col (exR W) 0) + euclidNormSq (col (exR W) 1) := by
    have h : (3 / 2 : ℝ) < euclidNormSq (col (exR exampleW0) 0) +
        euclidNormSq (col (exR exampleW0) 1) := by
      unfold exR
      rw [sq_smul_col, sq_smul_col, ex_col_sq, ex_col_sq]
      norm_num
    exact (((ex_sq_cont 0).comp hc).add
      ((ex_sq_cont 1).comp hc)).continuousAt.eventually (lt_mem_nhds h)
  filter_upwards [hcol, ex_prod_cont.eventually (lt_mem_nhds ex_prod_bounds.1),
    ex_prod_cont.eventually (gt_mem_nhds ex_prod_bounds.2), ex_nested_eventually,
    hind] with W ha hb hc' hd he
  exact ⟨ha, hb, hc', hd, he⟩

private lemma ex_neighborhood_radius :
    ∃ η : ℝ, 0 < η ∧ ∀ W : ExMat,
      (∀ i j, |W i j - exampleW0 i j| < η) →
      (∀ j, euclidNormSq (col W j) < (3 / 10 : ℝ) ^ 2) ∧
      (0.13 : ℝ) < exProd W ∧ exProd W < 0.15 ∧
      nestedRoundingCost (exR W) (fun _ => 1) ≤ 1 ∧
      3 / 2 < euclidNormSq (col (exR W) 0) + euclidNormSq (col (exR W) 1) := by
  let f : (Fin 2 → Fin 213 → ℝ) → ExMat := fun W => Matrix.of W
  let x : Fin 2 → Fin 213 → ℝ := fun i j => exampleW0 i j
  have hc : Continuous f := by
    unfold f
    fun_prop
  have ht : Tendsto f (𝓝 x) (𝓝 exampleW0) := hc.continuousAt
  have h := ht.eventually ex_neighborhood
  obtain ⟨η, hη, hclose⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨η, hη, ?_⟩
  intro W hw
  let y : Fin 2 → Fin 213 → ℝ := fun i j => W i j
  have hd : dist y x < η := by
    rw [dist_pi_lt_iff hη]
    intro i
    rw [dist_pi_lt_iff hη]
    intro j
    rw [Real.dist_eq]
    exact hw i j
  exact hclose hd

private lemma ex_master (W : ExMat) (hW : W * Wᵀ = 1) (M : ℝ) :
    masterDetBound W (fun _ => (3 / 10 : ℝ) ^ 2) (fun _ => 3 / 10)
      0 (1 / 15) M = Real.exp (M / 2) * exProd W := by
  rw [master_const W hW _ _ _ _ (by norm_num : (0 : ℝ) < 3 / 10)
    (fun j => add_nonneg (by norm_num)
      (repair_nonneg (by norm_num) (by norm_num) _))]
  simp [exProd]

theorem proposition_6_1_proof :
    let θ : Fin 213 → ℝ := fun _ => (3 / 10 : ℝ) ^ 2
    let γ : Fin 213 → ℝ := fun _ => 1
    let B : Fin 213 → ℝ := fun _ => 3 / 10
    let z : ℝ := 1 / 15
    (∀ ε : ℝ, 0 < ε →
      ∃ W : Matrix (Fin 2) (Fin 213) ℝ,
        W * Wᵀ = 1 ∧
        (∀ i j, |W i j - exampleW0 i j| < ε) ∧
        LinearIndependent ℝ (fun k : Fin 2 => col W ⟨k.1, by omega⟩)) ∧
    (∃ η : ℝ, 0 < η ∧
      ∀ (W : Matrix (Fin 2) (Fin 213) ℝ) (c : Fin 2 → ℝ),
        W * Wᵀ = 1 →
        (∀ i j, |W i j - exampleW0 i j| < η) →
        LinearIndependent ℝ (fun k : Fin 2 => col W ⟨k.1, by omega⟩) →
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
  dsimp only
  refine ⟨ex_perturb, ?_⟩
  obtain ⟨η, hη, hnear⟩ := ex_neighborhood_radius
  let d : ℝ := min (1 / Real.sqrt 13) (1 / Real.sqrt 200)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min η d, lt_min hη hd, ?_⟩
  intro W c hW hclose hli hopen
  obtain ⟨hcol, hplo, hphi, hnest, hind⟩ :=
    hnear W (fun i j => (hclose i j).trans_le (min_le_left _ _))
  have hR : posDefInvSqrt (weightedCovMatrix W (fun _ => (3 / 10 : ℝ) ^ 2)) * W =
      exR W := const_cov_R W hW (by norm_num)
  rw [hR]
  have hcos : ∀ j, 0 < euclidNormSq (col W j) →
      stdGaussExpect (fun g =>
        |Real.cos (Real.sqrt (euclidNormSq (col W j) / (3 / 10 : ℝ) ^ 2) * g)| ^
          (1 / euclidNormSq (col W j))) ≤ 3 / 10 := by
    intro j hj
    exact quad_three_tenths hj (hcol j).le
  have hprod0 : 0 < exProd W := by linarith
  have hupper :
      masterDetBound W (fun _ => (3 / 10 : ℝ) ^ 2) (fun _ => 3 / 10) 0 (1 / 15)
        (nestedRoundingCost (exR W) (fun _ => 1)) < 1 / 4 := by
    rw [ex_master W hW]
    have he : Real.exp (nestedRoundingCost (exR W) (fun _ => 1) / 2) ≤ 1.649 :=
      (Real.exp_le_exp.mpr (by linarith :
        nestedRoundingCost (exR W) (fun _ => 1) / 2 ≤ 1 / 2)).trans exp_half_le
    exact (mul_le_mul_of_nonneg_right he hprod0.le).trans_lt (by linarith)
  have hlower :
      (1 / 4 : ℝ) < masterDetBound W (fun _ => (3 / 10 : ℝ) ^ 2)
        (fun _ => 3 / 10) 0 (1 / 15) (indepRoundingCost (exR W)) := by
    rw [ex_master W hW]
    have hi := hind.trans_le (ex_indep_lower W hli)
    have he : (2 : ℝ) < Real.exp (indepRoundingCost (exR W) / 2) := by
      refine lt_of_lt_of_le (b := Real.exp (3 / 4)) ?_ ?_
      · exact exp_lower_rat (by norm_num) 4 3 (by norm_num) (by norm_num)
      · exact Real.exp_le_exp.mpr (by linarith)
    exact lt_trans (by linarith : (1 / 4 : ℝ) < 2 * exProd W)
      (mul_lt_mul_of_pos_right he hprod0)
  refine ⟨hcos, hupper, ?_, hlower⟩
  have hpos : ∀ j, 0 < euclidNormSq (col W j) := by
    intro j
    by_contra! hj
    have he := le_antisymm hj (sq_nonneg_vec _)
    have hzero : ∀ i, W i j = 0 := by
      intro i
      have hle : (W i j) ^ 2 ≤ euclidNormSq (col W j) :=
        Finset.single_le_sum (f := fun k => (W k j) ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith
    have hex : ∀ i, |exampleW0 i j| < d := by
      intro i
      have hi := (hclose i j).trans_le (min_le_right η d)
      simpa [hzero i] using hi
    by_cases hj' : j.val < 13
    · have h : exampleW0 0 j < 1 / Real.sqrt 13 :=
        (le_abs_self _).trans_lt ((hex 0).trans_le (min_le_left _ _))
      simp [exampleW0, hj'] at h
    · have h : exampleW0 1 j < 1 / Real.sqrt 200 :=
        (le_abs_self _).trans_lt ((hex 1).trans_le (min_le_right _ _))
      simp [exampleW0, hj'] at h
  have hdet := theorem_1_3_det_proof (r := 2) (n := 213) (t := 0) (l := 2)
    (by decide) (by decide) (by decide) rfl W c hW hopen 1 1
    (by simp) (by simp)
    (fun _ => (3 / 10 : ℝ) ^ 2) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (1 / 15) (by norm_num) (by norm_num) (fun _ => 3 / 10)
    (by simpa using hcos)
    (by
      intro j hj
      rw [Matrix.one_mul] at hj
      exact False.elim ((hpos j).ne' hj))
  dsimp only at hdet
  rw [Matrix.one_mul, hR] at hdet
  have hI := hdet.trans_lt hupper
  have hfinal : (illuminationNumber (cubeSection W c) : ℝ) / 2 ^ 213 * 2 ^ 2 < 1 := by
    linarith
  exact illumination_finish (r := 2) (n := 213) (by decide) hfinal

end CubeSectionIllumination
