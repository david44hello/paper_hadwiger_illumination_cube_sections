-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSectionIllumination.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

open scoped BigOperators Matrix Classical Topology ENNReal

@[expose] public section

namespace CubeSectionIllumination

open MeasureTheory Filter

private noncomputable def blDensity (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)

private noncomputable def blDensityVec {l : ℕ} (x : Fin l → ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) ^ l * Real.exp (-(euclidNormSq x) / 2)

private lemma blDensity_pos (x : ℝ) : 0 < blDensity x := by
  unfold blDensity
  positivity

private lemma blDensityVec_pos {l : ℕ} (x : Fin l → ℝ) :
    0 < blDensityVec x := by
  unfold blDensityVec
  positivity

private lemma blDensity_cont : Continuous blDensity := by
  unfold blDensity
  fun_prop

private lemma blDensity_integral : (∫ x : ℝ, blDensity x) = 1 := by
  have h := stdGaussExpect_eq_gaussianReal (fun _ => 1)
  simpa [stdGaussExpect, blDensity] using h

private lemma blDensity_integrable : Integrable blDensity := by
  by_contra h
  have he := integral_undef h
  rw [blDensity_integral] at he
  norm_num at he

private lemma blDensity_prod {l m : ℕ} (a z : Fin m → ℝ)
    (hsum : ∑ j, a j = (l : ℝ)) :
    (∏ j, blDensity (z j) ^ a j) =
      (1 / Real.sqrt (2 * Real.pi)) ^ l *
        Real.exp (-(∑ j, a j * (z j) ^ 2) / 2) := by
  let c : ℝ := 1 / Real.sqrt (2 * Real.pi)
  have hc : 0 < c := by
    unfold c
    positivity
  have he (j : Fin m) :
      blDensity (z j) ^ a j =
        Real.exp ((Real.log c + (-(z j ^ 2) / 2)) * a j) := by
    rw [Real.rpow_def_of_pos (blDensity_pos _)]
    change Real.exp (Real.log (c * Real.exp (-(z j ^ 2) / 2)) * a j) = _
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  simp_rw [he]
  change _ = c ^ l * Real.exp (-(∑ j, a j * z j ^ 2) / 2)
  rw [← Real.exp_sum, ← Real.rpow_natCast, Real.rpow_def_of_pos hc,
    ← Real.exp_add, ← hsum]
  congr 1
  simp only [div_eq_mul_inv, Finset.mul_sum, ← Finset.sum_neg_distrib,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma blDensityVec_integral (l : ℕ) :
    (∫ x : Fin l → ℝ, blDensityVec x) = 1 := by
  have he : (fun x : Fin l → ℝ => blDensityVec x) =
      (fun x : Fin l → ℝ => ∏ i, blDensity (x i)) := by
    funext x
    simpa [blDensityVec, euclidNormSq] using
      (blDensity_prod (l := l) (fun _ : Fin l => (1 : ℝ)) x (by simp)).symm
  rw [he]
  have hp :
      (∫ x : Fin l → ℝ, ∏ i, blDensity (x i)) =
        ∏ _i : Fin l, ∫ t : ℝ, blDensity t := by
    exact MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin l => (volume : Measure ℝ))
      (fun _ : Fin l => blDensity)
  rw [hp]
  simp [blDensity_integral]

private lemma blDensityVec_integrable (l : ℕ) :
    Integrable (fun x : Fin l → ℝ => blDensityVec x) := by
  by_contra h
  have he := integral_undef h
  rw [blDensityVec_integral] at he
  norm_num at he

private def blGram {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (b : Fin m → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Uᵀ * Matrix.diagonal b * U

private def blSynth {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (a b : Fin m → ℝ) : Fin l → ℝ :=
  Uᵀ *ᵥ (fun j => a j * b j)

private lemma blGram_apply {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (b : Fin m → ℝ) (i k : Fin l) :
    blGram U b i k = ∑ j, b j * U j i * U j k := by
  unfold blGram
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, Matrix.diagonal_apply]
  <;> ring_nf <;> simp

private lemma blDiag_mulVec {m : ℕ} (b x : Fin m → ℝ) (j : Fin m) :
    (Matrix.diagonal b *ᵥ x) j = b j * x j := by
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

private lemma bl_reconstruct {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (a : Fin m → ℝ) (hframe : blGram U a = 1) (x : Fin l → ℝ) :
    blSynth U a (U *ᵥ x) = x := by
  have he : (fun j => a j * (U *ᵥ x) j) =
      Matrix.diagonal a *ᵥ (U *ᵥ x) := by
    funext j
    exact (blDiag_mulVec _ _ _).symm
  unfold blSynth
  rw [he, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change blGram U a *ᵥ x = x
  rw [hframe, Matrix.one_mulVec]

private lemma bl_dual {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (a b : Fin m → ℝ) (x : Fin l → ℝ) :
    (∑ i, x i * blSynth U a b i) =
      ∑ j, a j * (U *ᵥ x) j * b j := by
  simp only [blSynth, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma bl_parseval {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (a : Fin m → ℝ) (hframe : blGram U a = 1) (x : Fin l → ℝ) :
    (∑ j, a j * ((U *ᵥ x) j) ^ 2) = euclidNormSq x := by
  have h := bl_dual U a (U *ᵥ x) x
  rw [bl_reconstruct U a hframe] at h
  simpa [euclidNormSq, pow_two, mul_assoc] using h.symm

private lemma bl_trace {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (a : Fin m → ℝ) (hu : ∀ j, euclidNormSq (U j) = 1)
    (hframe : blGram U a = 1) :
    ∑ j, a j = (l : ℝ) := by
  calc
    ∑ j, a j = ∑ j, ∑ i, a j * U j i * U j i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        a j = a j * euclidNormSq (U j) := by rw [hu, mul_one]
        _ = ∑ i, a j * U j i * U j i := by
          simp [euclidNormSq, Finset.mul_sum, pow_two, mul_assoc]
    _ = ∑ i, blGram U a i i := by
      rw [Finset.sum_comm]
      simp_rw [blGram_apply]
    _ = (l : ℝ) := by simp [hframe]

private lemma bl_contraction {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (a : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hframe : blGram U a = 1)
    (b : Fin m → ℝ) :
    euclidNormSq (blSynth U a b) ≤ ∑ j, a j * (b j) ^ 2 := by
  let v := blSynth U a b
  have hd : (∑ j, a j * (U *ᵥ v) j * b j) = euclidNormSq v := by
    rw [← bl_dual]
    change (∑ i, v i * v i) = euclidNormSq v
    simp [euclidNormSq, pow_two]
  have hp := bl_parseval U a hframe v
  have h : (∑ j, 2 * (a j * (U *ᵥ v) j * b j)) ≤
      ∑ j, (a j * ((U *ᵥ v) j) ^ 2 + a j * (b j) ^ 2) := by
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (ha j).le (sq_nonneg ((U *ᵥ v) j - b j))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hd, hp] at h
  change euclidNormSq v ≤ _
  linarith

private lemma bl_log_average {m : ℕ} (w s : Fin m → ℝ) (d : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∀ j, 0 < s j)
    (hw1 : ∑ j, w j = 1) (hd : ∑ j, w j * s j = d) :
    0 < d ∧ (∑ j, w j * Real.log (s j)) ≤ Real.log d := by
  have hex : ∃ j, 0 < w j := by
    by_contra! hn
    have hle : (∑ j, w j) ≤ 0 := Finset.sum_nonpos fun j _ => hn j
    linarith
  obtain ⟨j, hj⟩ := hex
  have hdpos : 0 < d := by
    rw [← hd]
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hw k) (hs k).le)
      ⟨j, Finset.mem_univ _, mul_pos hj (hs j)⟩
  refine ⟨hdpos, ?_⟩
  have hle : (∑ k, w k * Real.log (s k)) ≤
      ∑ k, ((w k * s k) * d⁻¹ - w k + w k * Real.log d) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hs k) hdpos)) (hw k)
    rw [Real.log_div (hs k).ne' hdpos.ne', div_eq_mul_inv] at h
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, hd, hw1, mul_inv_cancel₀ hdpos.ne'] at hle
  simpa using hle

private lemma bl_star {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) :
    star A = Aᵀ := by
  ext i j
  change star (A j i) = A j i
  simp

private lemma bl_spectral {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (b : Fin m → ℝ) :
    ∃ (Q : Matrix (Fin l) (Fin l) ℝ) (d : Fin l → ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ blGram U b = Q * Matrix.diagonal d * Qᵀ := by
  have hh : (blGram U b).IsHermitian := by
    change star (blGram U b) = blGram U b
    rw [bl_star]
    simp [blGram, Matrix.transpose_mul, Matrix.mul_assoc]
  let Q : Matrix (Fin l) (Fin l) ℝ := hh.eigenvectorUnitary
  refine ⟨Q, hh.eigenvalues, ?_, ?_, ?_⟩
  · rw [← bl_star]
    exact hh.eigenvectorUnitary.property.1
  · rw [← bl_star]
    exact hh.eigenvectorUnitary.property.2
  · rw [← bl_star]
    simpa [Q, Function.comp_def] using hh.spectral_theorem

private lemma bl_det {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (a s : Fin m → ℝ) (hu : ∀ j, euclidNormSq (U j) = 1)
    (ha : ∀ j, 0 < a j) (hframe : blGram U a = 1)
    (hs : ∀ j, 0 < s j) :
    (∏ j, (s j) ^ (a j)) ≤ (blGram U (fun j => a j * s j)).det := by
  let b := fun j => a j * s j
  obtain ⟨Q, d, hQ₁, hQ₂, hdiag⟩ := bl_spectral U b
  let V := U * Q
  have hchange (c : Fin m → ℝ) :
      blGram V c = Qᵀ * blGram U c * Q := by
    simp only [blGram, V, Matrix.transpose_mul, Matrix.mul_assoc]
  have hvframe : blGram V a = 1 := by
    rw [hchange, hframe, Matrix.mul_one, hQ₁]
  have hvdiag : blGram V b = Matrix.diagonal d := by
    rw [hchange, hdiag]
    simp only [Matrix.mul_assoc, hQ₁, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hQ₁, Matrix.one_mul]
  have hv (j : Fin m) : ∑ i, V j i ^ 2 = 1 := by
    have he : V * Vᵀ = U * Uᵀ := by
      simp only [V, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ, hQ₂, Matrix.one_mul]
    calc
      ∑ i, V j i ^ 2 = (V * Vᵀ) j j := by
        simp [Matrix.mul_apply, pow_two]
      _ = (U * Uᵀ) j j := by rw [he]
      _ = 1 := by
        simpa [Matrix.mul_apply, euclidNormSq, pow_two] using hu j
  have hlog (i : Fin l) :
      0 < d i ∧ (∑ j, (a j * V j i ^ 2) * Real.log (s j)) ≤ Real.log (d i) := by
    refine bl_log_average (fun j => a j * V j i ^ 2) s (d i)
      (fun j => mul_nonneg (ha j).le (sq_nonneg _)) hs ?_ ?_
    · calc
        ∑ j, a j * V j i ^ 2 = blGram V a i i := by
          rw [blGram_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        _ = 1 := by simp [hvframe]
    · calc
        ∑ j, a j * V j i ^ 2 * s j = blGram V b i i := by
          rw [blGram_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [b]
          ring
        _ = d i := by simp [hvdiag]
  have hsum : (∑ j, Real.log (s j) * a j) ≤ ∑ i, Real.log (d i) := by
    calc
      ∑ j, Real.log (s j) * a j =
          ∑ j, ∑ i, (a j * V j i ^ 2) * Real.log (s j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hv]
        ring
      _ = ∑ i, ∑ j, (a j * V j i ^ 2) * Real.log (s j) := Finset.sum_comm
      _ ≤ ∑ i, Real.log (d i) := Finset.sum_le_sum fun i _ => (hlog i).2
  have hdet : (blGram U b).det = ∏ i, d i := by
    have hqdet := congrArg Matrix.det hQ₂
    rw [Matrix.det_mul, Matrix.det_one] at hqdet
    rw [hdiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc
      Q.det * (∏ i, d i) * Qᵀ.det =
          (Q.det * Qᵀ.det) * ∏ i, d i := by ring
      _ = ∏ i, d i := by rw [hqdet, one_mul]
  change (∏ j, (s j) ^ (a j)) ≤ (blGram U b).det
  rw [hdet]
  calc
    ∏ j, (s j) ^ (a j) = Real.exp (∑ j, Real.log (s j) * a j) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ => Real.rpow_def_of_pos (hs j) _
    _ ≤ Real.exp (∑ i, Real.log (d i)) := Real.exp_le_exp.mpr hsum
    _ = ∏ i, d i := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => Real.exp_log (hlog i).1

private noncomputable def blCDF (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, p t

private lemma blCDF_deriv (p : ℝ → ℝ) (hc : Continuous p) (hi : Integrable p)
    (x : ℝ) : HasDerivAt (blCDF p) (p x) x := by
  have hadd (a b : ℝ) (hab : a ≤ b) :
      blCDF p b = blCDF p a + ∫ t in a..b, p t := by
    have hu : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := by
      ext t
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro (ht | ht)
        · exact ht.trans hab
        · exact ht.2
      · intro ht
        rcases le_or_gt t a with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, ht⟩
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
      refine Set.disjoint_left.mpr fun t ht h => ?_
      exact (not_lt_of_ge ht) h.1
    unfold blCDF
    rw [intervalIntegral.integral_of_le hab, ← hu,
      setIntegral_union hdisj measurableSet_Ioc hi.integrableOn hi.integrableOn]
  have he : blCDF p = fun y => blCDF p x + ∫ t in x..y, p t := by
    funext y
    rcases le_total x y with h | h
    · exact hadd x y h
    · rw [intervalIntegral.integral_symm]
      linarith [hadd y x h]
  have hd : HasDerivAt (fun y => ∫ t in x..y, p t) (p x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [he]
  exact hd.const_add _

private lemma blCDF_limit (p : ℝ → ℝ) (hi : Integrable p)
    {L : Filter ℝ} [L.IsCountablyGenerated] (q : ℝ → ℝ)
    (h : ∀ t, ∀ᶠ x in L, (Set.Iic x).indicator p t = q t) :
    Tendsto (blCDF p) L (𝓝 (∫ t, q t)) := by
  unfold blCDF
  simp_rw [← integral_indicator measurableSet_Iic]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖p t‖)
    ?_ ?_ hi.norm ?_
  · exact Eventually.of_forall fun x =>
      hi.aestronglyMeasurable.indicator measurableSet_Iic
  · refine Eventually.of_forall fun x => ?_
    refine ae_of_all _ fun t => ?_
    by_cases ht : t ∈ Set.Iic x
    · simp [ht]
    · simp [ht]
  · refine ae_of_all _ fun t => ?_
    exact tendsto_const_nhds.congr' ((h t).mono fun _ he => he.symm)

private lemma blCDF_properties (p : ℝ → ℝ) (hc : Continuous p) (hi : Integrable p)
    (hp : ∀ x, 0 < p x) (hone : (∫ x, p x) = 1) :
    StrictMono (blCDF p) ∧
      (∀ x, blCDF p x ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∃ x, blCDF p x = y := by
  have hd := blCDF_deriv p hc hi
  have hmono : StrictMono (blCDF p) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(hd x).deriv]
    exact hp x
  have hl : Tendsto (blCDF p) atBot (𝓝 0) := by
    have h := blCDF_limit p hi (L := atBot) (fun _ => 0) (by
      intro t
      filter_upwards [eventually_lt_atBot t] with x hx
      simp [Set.indicator_of_notMem, not_le.mpr hx])
    simpa using h
  have hr : Tendsto (blCDF p) atTop (𝓝 1) := by
    rw [← hone]
    refine blCDF_limit p hi p ?_
    intro t
    filter_upwards [eventually_ge_atTop t] with x hx
    exact Set.indicator_of_mem hx p
  refine ⟨hmono, ?_, ?_⟩
  · intro x
    constructor
    · have ha : 0 ≤ blCDF p (x - 1) := by
        apply le_of_tendsto hl
        filter_upwards [eventually_le_atBot (x - 1)] with y hy
        exact hmono.monotone hy
      exact ha.trans_lt (hmono (by linarith))
    · have hb : blCDF p (x + 1) ≤ 1 := by
        apply ge_of_tendsto hr
        filter_upwards [eventually_ge_atTop (x + 1)] with y hy
        exact hmono.monotone hy
      exact (hmono (show x < x + 1 by linarith)).trans_le hb
  · intro y hy
    obtain ⟨a, ha⟩ := ((tendsto_order.1 hl).2 y hy.1).exists
    obtain ⟨b, hb⟩ := ((tendsto_order.1 hr).1 y hy.2).exists
    have hab : a ≤ b := le_of_lt (hmono.lt_iff_lt.mp (ha.trans hb))
    have hcont : Continuous (blCDF p) := continuous_iff_continuousAt.mpr
      fun x => (hd x).continuousAt
    obtain ⟨x, _, hx⟩ :=
      intermediate_value_Icc hab hcont.continuousOn
        (show y ∈ Set.Icc (blCDF p a) (blCDF p b) from ⟨ha.le, hb.le⟩)
    exact ⟨x, hx⟩

private lemma bl_transport (p : ℝ → ℝ) (hc : Continuous p) (hi : Integrable p)
    (hp : ∀ x, 0 < p x) (hone : (∫ x, p x) = 1) :
    ∃ T : ℝ → ℝ, StrictMono T ∧
      ∀ x, HasDerivAt T (p x / blDensity (T x)) x := by
  let P := blCDF blDensity
  let R := Function.invFun P
  have hprop := blCDF_properties blDensity blDensity_cont blDensity_integrable
    blDensity_pos blDensity_integral
  have hmono : StrictMono P := hprop.1
  have hright (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) : P (R y) = y :=
    Function.invFun_eq (hprop.2.2 y hy)
  have hder (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt R (blDensity (R y))⁻¹ y := by
    have he : ∀ᶠ z in 𝓝 y, P (R z) = z := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact hright z hz
    have hcont : ContinuousAt R y := by
      change Tendsto R (𝓝 y) (𝓝 (R y))
      apply tendsto_order.2
      constructor
      · intro a ha
        have hlt : P a < y := by
          rw [← hright y hy]
          exact hmono ha
        filter_upwards [he, Ioi_mem_nhds hlt] with z hz hz'
        apply hmono.lt_iff_lt.mp
        rw [hz]
        exact hz'
      · intro b hb
        have hlt : y < P b := by
          rw [← hright y hy]
          exact hmono hb
        filter_upwards [he, Iio_mem_nhds hlt] with z hz hz'
        apply hmono.lt_iff_lt.mp
        rw [hz]
        exact hz'
    exact HasDerivAt.of_local_left_inverse hcont
      (blCDF_deriv blDensity blDensity_cont blDensity_integrable (R y))
      (blDensity_pos _).ne' he
  have hmem := (blCDF_properties p hc hi hp hone).2.1
  let T := fun x => R (blCDF p x)
  have ht (x : ℝ) : HasDerivAt T (p x / blDensity (T x)) x := by
    rw [div_eq_mul_inv, mul_comm]
    exact (hder _ (hmem x)).comp x (blCDF_deriv p hc hi x)
  refine ⟨T, ?_, ht⟩
  apply strictMono_of_deriv_pos
  intro x
  rw [(ht x).deriv]
  exact div_pos (hp x) (blDensity_pos _)

private lemma bl_lift (f : ℝ → ℝ) (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hb : ∃ C : ℝ, ∀ x, f x ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ T s : ℝ → ℝ, StrictMono T ∧ (∀ x, HasDerivAt T (s x) x) ∧
      (∀ x, 0 < s x) ∧
      ∀ x, blDensity x * f x ≤
        s x * blDensity (T x) * (stdGaussExpect f + ε) := by
  obtain ⟨C, hC⟩ := hb
  have hfi : Integrable (fun x => blDensity x * f x) := by
    refine (blDensity_integrable.mul_const C).mono'
      (blDensity_cont.mul hc).aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (blDensity_pos x).le (hn x))]
    exact mul_le_mul_of_nonneg_left (hC x) (blDensity_pos x).le
  have hf0 : 0 ≤ stdGaussExpect f := by
    change 0 ≤ ∫ x, blDensity x * f x
    exact integral_nonneg fun x => mul_nonneg (blDensity_pos x).le (hn x)
  let Z := stdGaussExpect f + ε
  have hZ : 0 < Z := add_pos_of_nonneg_of_pos hf0 hε
  let r := fun x => blDensity x * (f x + ε)
  have hri : Integrable r := by
    unfold r
    simp only [mul_add]
    exact hfi.add (blDensity_integrable.mul_const ε)
  have hr : (∫ x, r x) = Z := by
    unfold r
    simp_rw [mul_add]
    rw [integral_add hfi (blDensity_integrable.mul_const ε),
      integral_mul_const, blDensity_integral, one_mul]
    rfl
  let p := fun x => r x / Z
  have hpc : Continuous p :=
    (blDensity_cont.mul (hc.add continuous_const)).div_const Z
  have hpi : Integrable p := hri.div_const Z
  have hpp (x : ℝ) : 0 < p x :=
    div_pos (mul_pos (blDensity_pos x) (add_pos_of_nonneg_of_pos (hn x) hε)) hZ
  have hpo : (∫ x, p x) = 1 := by
    unfold p
    rw [integral_div, hr, div_self hZ.ne']
  obtain ⟨T, hm, hd⟩ := bl_transport p hpc hpi hpp hpo
  refine ⟨T, fun x => p x / blDensity (T x), hm, hd,
    fun x => div_pos (hpp x) (blDensity_pos _), ?_⟩
  intro x
  change blDensity x * f x ≤ p x / blDensity (T x) * blDensity (T x) * Z
  rw [div_mul_cancel₀ _ (blDensity_pos _).ne']
  unfold p
  rw [div_mul_cancel₀ _ hZ.ne']
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (blDensity_pos x).le

private def blMap {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (a : Fin m → ℝ) (T : Fin m → ℝ → ℝ) (x : Fin l → ℝ) : Fin l → ℝ :=
  blSynth U a (fun j => T j ((U *ᵥ x) j))

private lemma blMap_injective {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (a : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hframe : blGram U a = 1)
    (T : Fin m → ℝ → ℝ) (ht : ∀ j, StrictMono (T j)) :
    Function.Injective (blMap U a T) := by
  intro x y hxy
  let X := U *ᵥ x
  let Y := U *ᵥ y
  let b := fun j => T j (X j)
  let c := fun j => T j (Y j)
  have he : blSynth U a b = blSynth U a c := hxy
  have hzero : (∑ j, a j * (X j - Y j) * (b j - c j)) = 0 := by
    simp only [X, Y, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← bl_dual, ← bl_dual, ← bl_dual, ← bl_dual, he]
    ring
  have hnonneg (j : Fin m) : 0 ≤ a j * (X j - Y j) * (b j - c j) := by
    rcases le_total (X j) (Y j) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (ha j).le (sub_nonpos.mpr h))
        (sub_nonpos.mpr ((ht j).monotone h))
    · exact mul_nonneg (mul_nonneg (ha j).le (sub_nonneg.mpr h))
        (sub_nonneg.mpr ((ht j).monotone h))
  have hsame : X = Y := by
    funext j
    have hj : a j * (X j - Y j) * (b j - c j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnonneg k)).mp hzero j
        (Finset.mem_univ _)
    rcases mul_eq_zero.mp hj with hj | hj
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left (ha j).ne')
    · exact (ht j).injective (sub_eq_zero.mp hj)
  calc
    x = blSynth U a X := (bl_reconstruct U a hframe x).symm
    _ = blSynth U a Y := by rw [hsame]
    _ = y := bl_reconstruct U a hframe y

private noncomputable def blLin {l m : ℕ} (A : Matrix (Fin m) (Fin l) ℝ) :
    (Fin l → ℝ) →L[ℝ] (Fin m → ℝ) :=
  (Matrix.toLin' A).toContinuousLinearMap

private lemma blLin_apply {l m : ℕ} (A : Matrix (Fin m) (Fin l) ℝ)
    (x : Fin l → ℝ) : blLin A x = A *ᵥ x := by
  rfl

private lemma blLin_mul {l m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin l) ℝ) :
    blLin (A * B) = (blLin A).comp (blLin B) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply, blLin_apply, Matrix.mulVec_mulVec]

private lemma blLin_det {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) :
    (blLin A).det = A.det := by
  change LinearMap.det (Matrix.toLin' A) = A.det
  simp

private lemma blMap_deriv {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (a : Fin m → ℝ) (T s : Fin m → ℝ → ℝ)
    (hd : ∀ j x, HasDerivAt (T j) (s j x) x) (x : Fin l → ℝ) :
    HasFDerivAt (blMap U a T)
      (blLin (blGram U (fun j => a j * s j ((U *ᵥ x) j)))) x := by
  let z := U *ᵥ x
  let b := fun j => a j * s j (z j)
  let H := fun y : Fin m → ℝ => fun j => a j * T j (y j)
  have hH : HasFDerivAt H (blLin (Matrix.diagonal b)) z := by
    apply hasFDerivAt_pi''
    intro j
    let P : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have h := ((hd j (z j)).const_mul (a j)).hasFDerivAt.comp z P.hasFDerivAt
    convert h using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro y
    change (Matrix.diagonal b *ᵥ y) j = y j * b j
    rw [blDiag_mulVec, mul_comm]
  have h := (blLin Uᵀ).hasFDerivAt.comp x
    (hH.comp x (blLin U).hasFDerivAt)
  rw [blGram, Matrix.mul_assoc, blLin_mul, blLin_mul]
  exact h

private lemma bl_change_of_variables {l : ℕ}
    (F : (Fin l → ℝ) → (Fin l → ℝ))
    (D : (Fin l → ℝ) → ((Fin l → ℝ) →L[ℝ] (Fin l → ℝ)))
    (hF : Function.Injective F) (hD : ∀ x, HasFDerivAt F (D x) x)
    (g : (Fin l → ℝ) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (C : ℝ) (hC : 0 ≤ C)
    (hle : ∀ x, g x ≤ |(D x).det| * (C * blDensityVec (F x))) :
    (∫ x, g x) ≤ C := by
  by_cases hi : Integrable g
  · have hr : Integrable (fun x : Fin l → ℝ => C * blDensityVec x) :=
      (blDensityVec_integrable l).const_mul C
    have he : (∫ x : Fin l → ℝ, C * blDensityVec x) = C := by
      rw [integral_const_mul, blDensityVec_integral, mul_one]
    have hd' : ∀ x ∈ Set.univ, HasFDerivWithinAt F (D x) Set.univ x :=
      fun x _ => (hD x).hasFDerivWithinAt
    have hc := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (volume : Measure (Fin l → ℝ))) MeasurableSet.univ hd'
      hF.injOn (fun y => ENNReal.ofReal (C * blDensityVec y))
    rw [Measure.restrict_univ] at hc
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    calc
      ENNReal.ofReal (∫ x, g x) = ∫⁻ x, ENNReal.ofReal (g x) :=
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg)
      _ ≤ ∫⁻ x, ENNReal.ofReal |(D x).det| *
          ENNReal.ofReal (C * blDensityVec (F x)) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hle x)
      _ = ∫⁻ y in F '' Set.univ, ENNReal.ofReal (C * blDensityVec y) := hc.symm
      _ ≤ ∫⁻ y : Fin l → ℝ, ENNReal.ofReal (C * blDensityVec y) := by
        apply setLIntegral_le_lintegral
      _ = ENNReal.ofReal (∫ y : Fin l → ℝ, C * blDensityVec y) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal hr
          (ae_of_all _ fun y => mul_nonneg hC (blDensityVec_pos y).le)
      _ = ENNReal.ofReal C := by rw [he]
  · rw [integral_undef hi]
    exact hC

private lemma bl_pointwise {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (a : Fin m → ℝ) (hu : ∀ j, euclidNormSq (U j) = 1)
    (ha : ∀ j, 0 < a j) (hframe : blGram U a = 1)
    (x : Fin l → ℝ) (b s v Z : Fin m → ℝ)
    (hs : ∀ j, 0 < s j) (hv : ∀ j, 0 ≤ v j) (hZ : ∀ j, 0 ≤ Z j)
    (hle : ∀ j, blDensity ((U *ᵥ x) j) * v j ≤ s j * blDensity (b j) * Z j) :
    blDensityVec x * (∏ j, v j ^ a j) ≤
      |(blGram U (fun j => a j * s j)).det| *
        ((∏ j, Z j ^ a j) * blDensityVec (blSynth U a b)) := by
  have hsum := bl_trace U a hu hframe
  have hx : blDensityVec x = ∏ j, blDensity ((U *ᵥ x) j) ^ a j := by
    rw [blDensity_prod a _ hsum, bl_parseval U a hframe]
    rfl
  have hb : (∏ j, blDensity (b j) ^ a j) ≤ blDensityVec (blSynth U a b) := by
    rw [blDensity_prod a b hsum]
    unfold blDensityVec
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h := bl_contraction U a ha hframe b
    linarith
  have hdet := bl_det U a s hu ha hframe hs
  have hZ0 : 0 ≤ ∏ j, Z j ^ a j :=
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hZ j) _
  have hb0 : 0 ≤ ∏ j, blDensity (b j) ^ a j :=
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (blDensity_pos _).le _
  calc
    blDensityVec x * (∏ j, v j ^ a j) =
        ∏ j, (blDensity ((U *ᵥ x) j) * v j) ^ a j := by
      rw [hx, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact (Real.mul_rpow (blDensity_pos _).le (hv j)).symm
    _ ≤ ∏ j, (s j * blDensity (b j) * Z j) ^ a j := by
      have hprod (p q : Fin m → ℝ) (hp : ∀ j, 0 ≤ p j)
          (hpq : ∀ j, p j ≤ q j) (S : Finset (Fin m)) :
          (∏ j ∈ S, p j) ≤ ∏ j ∈ S, q j := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert j S hj ih =>
          rw [Finset.prod_insert hj, Finset.prod_insert hj]
          exact mul_le_mul (hpq j) ih
            (Finset.prod_nonneg fun k _ => hp k) ((hp j).trans (hpq j))
      refine hprod _ _ ?_ ?_ Finset.univ
      · intro j
        exact Real.rpow_nonneg (mul_nonneg (blDensity_pos _).le (hv j)) _
      · intro j
        exact Real.rpow_le_rpow (mul_nonneg (blDensity_pos _).le (hv j))
          (hle j) (ha j).le
    _ = (∏ j, (s j) ^ (a j)) *
        ((∏ j, Z j ^ a j) * ∏ j, blDensity (b j) ^ a j) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Real.mul_rpow (mul_nonneg (hs j).le (blDensity_pos _).le) (hZ j),
        Real.mul_rpow (hs j).le (blDensity_pos _).le]
      ring
    _ ≤ |(blGram U (fun j => a j * s j)).det| *
        ((∏ j, Z j ^ a j) * blDensityVec (blSynth U a b)) := by
      exact mul_le_mul (hdet.trans (le_abs_self _))
        (mul_le_mul_of_nonneg_left hb hZ0) (mul_nonneg hZ0 hb0) (abs_nonneg _)

private lemma bl_eps {l m : ℕ} (U : Matrix (Fin m) (Fin l) ℝ)
    (a : Fin m → ℝ) (hu : ∀ j, euclidNormSq (U j) = 1)
    (ha : ∀ j, 0 < a j) (hframe : blGram U a = 1)
    (f : Fin m → ℝ → ℝ)
    (hf_cont : ∀ j, Continuous (f j))
    (hf_nonneg : ∀ j x, 0 ≤ f j x)
    (hf_bdd : ∀ j, ∃ C : ℝ, ∀ x, f j x ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    stdGaussExpectVec l (fun x => ∏ j, (f j ((U *ᵥ x) j)) ^ (a j)) ≤
      ∏ j, (stdGaussExpect (f j) + ε) ^ (a j) := by
  choose T s ht hd hs hb using
    fun j => bl_lift (f j) (hf_cont j) (hf_nonneg j) (hf_bdd j) ε hε
  let Z := fun j => stdGaussExpect (f j) + ε
  have hZ (j : Fin m) : 0 ≤ Z j := by
    have he : 0 ≤ stdGaussExpect (f j) := by
      change 0 ≤ ∫ x, blDensity x * f j x
      exact integral_nonneg fun x => mul_nonneg (blDensity_pos _).le (hf_nonneg j x)
    exact add_nonneg he hε.le
  let F := blMap U a T
  let D := fun x : Fin l → ℝ =>
    blLin (blGram U (fun j => a j * s j ((U *ᵥ x) j)))
  let g := fun x : Fin l → ℝ =>
    blDensityVec x * ∏ j, (f j ((U *ᵥ x) j)) ^ (a j)
  have hg (x : Fin l → ℝ) : 0 ≤ g x := by
    exact mul_nonneg (blDensityVec_pos _).le
      (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hf_nonneg j _) _)
  have hC : 0 ≤ ∏ j, (Z j) ^ (a j) :=
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hZ j) _
  change (∫ x, g x) ≤ ∏ j, (Z j) ^ (a j)
  refine bl_change_of_variables F D (blMap_injective U a ha hframe T ht)
    (blMap_deriv U a T s hd) g hg _ hC ?_
  intro x
  unfold D
  rw [blLin_det]
  exact bl_pointwise U a hu ha hframe x
    (fun j => T j ((U *ᵥ x) j)) (fun j => s j ((U *ᵥ x) j))
    (fun j => f j ((U *ᵥ x) j)) Z
    (fun j => hs j _) (fun j => hf_nonneg j _) hZ (fun j => hb j _)

/-- **Lemma 3.2 (Geometric Gaussian product inequality).**
Let `u_1, ..., u_m ∈ ℝ^l` be unit vectors and `a_1, ..., a_m > 0` satisfy
`∑_j a_j u_j u_jᵀ = I_l`. For bounded continuous nonnegative functions `f_1, ..., f_m : ℝ → ℝ`,
`E[∏_j f_j(u_j · G_l)^{a_j}] ≤ ∏_j (E[f_j(G)])^{a_j}`. -/
theorem lem_bl {l m : ℕ} (hl : 1 ≤ l)
    (u : Fin m → (Fin l → ℝ)) (a : Fin m → ℝ)
    (hu : ∀ j, euclidNormSq (u j) = 1)
    (ha : ∀ j, 0 < a j)
    (hframe : ∀ i₁ i₂ : Fin l, ∑ j : Fin m, a j * u j i₁ * u j i₂ = if i₁ = i₂ then 1 else 0)
    (f : Fin m → ℝ → ℝ)
    (hf_cont : ∀ j, Continuous (f j))
    (hf_nonneg : ∀ j x, 0 ≤ f j x)
    (hf_bdd : ∀ j, ∃ C : ℝ, ∀ x, f j x ≤ C) :
    stdGaussExpectVec l (fun y => ∏ j : Fin m, (f j (∑ i : Fin l, u j i * y i)) ^ (a j)) ≤
      ∏ j : Fin m, (stdGaussExpect (f j)) ^ (a j) := by
  let U : Matrix (Fin m) (Fin l) ℝ := Matrix.of u
  have hU : blGram U a = 1 := by
    ext i k
    rw [blGram_apply, Matrix.one_apply]
    exact hframe i k
  have hu' : ∀ j, euclidNormSq (U j) = 1 := hu
  let L := stdGaussExpectVec l
    (fun x => ∏ j : Fin m, (f j ((U *ᵥ x) j)) ^ (a j))
  let R := fun ε : ℝ => ∏ j : Fin m, (stdGaussExpect (f j) + ε) ^ (a j)
  have hc : Continuous R := by
    unfold R
    refine continuous_finsetProd _ fun j _ => ?_
    exact (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (ha j).le)
  have hlim : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 (R 0)) :=
    hc.continuousWithinAt
  have hle : L ≤ R 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact bl_eps U a hu' ha hU f hf_cont hf_nonneg hf_bdd ε hε
  simpa only [L, R, U, Matrix.mulVec, Matrix.of_apply, dotProduct, add_zero] using hle

end CubeSectionIllumination
