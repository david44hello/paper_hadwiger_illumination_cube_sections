-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSectionIllumination.Basic
public import CubeSectionIllumination.CauchyBinet
public import CubeSectionIllumination.MartingaleRounding
public import CubeSectionIllumination.ZonotopeRepair
public import CubeSectionIllumination.GaussianProduct
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open scoped BigOperators Matrix Classical
open Finset MeasureTheory

@[expose] public section

namespace CubeSectionIllumination

set_option maxHeartbeats 1600000

private lemma normSq_nonneg {l : ℕ} (x : Fin l → ℝ) :
    0 ≤ euclidNormSq x := by
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma normSq_zero {l : ℕ} {x : Fin l → ℝ}
    (h : euclidNormSq x = 0) : x = 0 := by
  funext i
  have hi : (x i) ^ 2 ≤ euclidNormSq x :=
    Finset.single_le_sum (f := fun j => (x j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change x i = 0
  nlinarith

private lemma orthogonal_product {r n l : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (U : Matrix (Fin l) (Fin r) ℝ)
    (hW : W * Wᵀ = 1) (hU : U * Uᵀ = 1) :
    (U * W) * (U * W)ᵀ = 1 := by
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U W,
    hW, Matrix.mul_one, hU]

private lemma cz_positive {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 3) :
    0 < czConst z := by
  unfold czConst
  have h : 0 < 1 - z := by linarith
  positivity

private lemma cz_le_one {z : ℝ} (hz1 : z ≤ 1 / 3) :
    czConst z ≤ 1 := by
  unfold czConst
  apply (div_le_iff₀ (by linarith : 0 < 2 * (1 - z))).2
  linarith

private lemma gaussian_cos_nonneg (a θ : ℝ) :
    0 ≤ stdGaussExpect (fun g =>
      |Real.cos (Real.sqrt (a / θ) * g)| ^ (1 / a)) := by
  unfold stdGaussExpect
  apply integral_nonneg
  intro x
  positivity

private noncomputable def signSum {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (D : Finset (Fin n))
    (s : D → Bool) : Fin l → ℝ :=
  ∑ j : D, signOfBool (fun k => if hk : k ∈ D then s ⟨k, hk⟩ else true) j.1 •
    col V j.1

private lemma signSum_eq {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (D : Finset (Fin n))
    (s : D → Bool) :
    signSum V D s =
      ∑ j : D, (if s j then (1 : ℝ) else -1) • col V j.1 := by
  unfold signSum
  apply Finset.sum_congr rfl
  intro j _
  simp [signOfBool, j.property]

private lemma signSum_restrict {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (D : Finset (Fin n))
    (b : Fin n → Bool) :
    signSum V D (fun j => b j.1) =
      ∑ j ∈ D, signOfBool b j • col V j := by
  rw [signSum_eq]
  exact Finset.sum_attach D (fun j => signOfBool b j • col V j)

private lemma markov_finite {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (M : ℝ) :
    ((Finset.univ.filter (fun i => E i ≤ M)).card : ℝ) ≤
      Real.exp (M / 2) * ∑ i, Real.exp (-(E i) / 2) := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => E i ≤ M), (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => E i ≤ M),
          Real.exp (M / 2) * Real.exp (-(E i) / 2) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i _ _
      positivity

private noncomputable def gaussianKernel {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (θ : Fin n → ℝ)
    (b : ℝ) (x : Fin l → ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) ^ l *
    Real.exp (-(∑ j : Fin n, θ j * (b * dotProduct (col V j) x) ^ 2) / 2)

private lemma gaussianKernel_nonneg {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (θ : Fin n → ℝ)
    (b : ℝ) (x : Fin l → ℝ) :
    0 ≤ gaussianKernel V θ b x := by
  unfold gaussianKernel
  positivity

private lemma prod_le_of_nonneg_pointwise {ι : Type*} {s : Finset ι}
    {f g : ι → ℝ} :
    (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) →
      (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro hn hle
    have hn' : ∀ j ∈ s, 0 ≤ f j :=
      fun j hj => hn j (Finset.mem_insert_of_mem hj)
    have hle' : ∀ j ∈ s, f j ≤ g j :=
      fun j hj => hle j (Finset.mem_insert_of_mem hj)
    have hi' := Finset.mem_insert_self i s
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hle i hi') (ih hn' hle')
      (Finset.prod_nonneg hn') ((hn i hi').trans (hle i hi'))

private noncomputable def normalDensity (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)

private lemma normalDensity_integral :
    (∫ x : ℝ, normalDensity x) = 1 := by
  have h := stdGaussExpect_eq_gaussianReal (fun _ => 1)
  simpa [stdGaussExpect, normalDensity] using h

private lemma normalDensity_integrable : Integrable normalDensity := by
  by_contra h
  have he := normalDensity_integral
  rw [integral_undef h] at he
  exact zero_ne_one he

private lemma integral_complex_re {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ) :
    (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re := by
  exact integral_re hf

private lemma integral_complex_im {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Integrable f μ) :
    (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im := by
  exact integral_im hf

private lemma normalDensity_complex_integral (f : ℝ → ℂ)
    (hc : Continuous f) (hn : ∀ x, ‖f x‖ = 1) :
    (∫ x : ℝ, (normalDensity x : ℂ) * f x) =
      ∫ x, f x ∂(ProbabilityTheory.gaussianReal 0 1) := by
  have hd : Continuous normalDensity := by
    unfold normalDensity
    fun_prop
  have hcont : Continuous (fun x => (normalDensity x : ℂ) * f x) := by
    fun_prop
  have hi : Integrable (fun x => (normalDensity x : ℂ) * f x) := by
    apply normalDensity_integrable.mono' hcont.aestronglyMeasurable
    filter_upwards with x
    change ‖(normalDensity x : ℂ) * f x‖ ≤ normalDensity x
    have hx : 0 ≤ normalDensity x := by unfold normalDensity; positivity
    rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx]
  have hj : Integrable f (ProbabilityTheory.gaussianReal 0 1) := by
    apply (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    filter_upwards with x
    exact (hn x).le
  apply Complex.ext
  · rw [← integral_complex_re hi, ← integral_complex_re hj]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact stdGaussExpect_eq_gaussianReal (fun x => (f x).re)
  · rw [← integral_complex_im hi, ← integral_complex_im hj]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact stdGaussExpect_eq_gaussianReal (fun x => (f x).im)

private lemma normalDensity_fourier (t : ℝ) :
    (∫ x : ℝ, (normalDensity x : ℂ) *
      Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) =
      (Real.exp (-(t ^ 2) / 2) : ℂ) := by
  let f := fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)
  have hc : Continuous f := by unfold f; fun_prop
  have hn : ∀ x, ‖f x‖ = 1 := by
    intro x
    simp [f, Complex.norm_exp]
  have hchar : charFun (ProbabilityTheory.gaussianReal 0 1) t =
      (Real.exp (-(t ^ 2) / 2) : ℂ) := by
    rw [ProbabilityTheory.charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    norm_num <;> ring
  change (∫ x : ℝ, (normalDensity x : ℂ) * f x) = _
  rw [normalDensity_complex_integral f hc hn, ← hchar, charFun_apply_real]
  apply integral_congr_ae
  filter_upwards with x
  unfold f
  push_cast
  congr 1 <;> ring

private lemma normalDensity_product {l : ℕ} (x : Fin l → ℝ) :
    (∏ i, normalDensity (x i)) =
      (1 / Real.sqrt (2 * Real.pi)) ^ l *
        Real.exp (-(euclidNormSq x) / 2) := by
  simp only [normalDensity, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div,
    Finset.sum_neg_distrib, euclidNormSq]

private lemma standard_fourier {l : ℕ} (w : Fin l → ℝ) :
    (∫ x : Fin l → ℝ,
      ((1 / Real.sqrt (2 * Real.pi)) ^ l *
        Real.exp (-(euclidNormSq x) / 2)) * Real.cos (dotProduct w x)) =
      Real.exp (-(euclidNormSq w) / 2) := by
  let f := fun (i : Fin l) (t : ℝ) =>
    (normalDensity t : ℂ) * Complex.exp (((w i * t : ℝ) : ℂ) * Complex.I)
  let F := fun x : Fin l → ℝ => ∏ i, f i (x i)
  have hf (i : Fin l) :
      (∫ t : ℝ, f i t) = (Real.exp (-(w i ^ 2) / 2) : ℂ) :=
    normalDensity_fourier (w i)
  have h : (∫ x, F x) = (Real.exp (-(euclidNormSq w) / 2) : ℂ) := by
    unfold F
    rw [integral_fintype_prod_volume_eq_prod (f := f)]
    simp_rw [hf]
    rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.sum_div,
      Finset.sum_neg_distrib]
    rfl
  have hi : Integrable F := by
    by_contra hn
    have hne : (Real.exp (-(euclidNormSq w) / 2) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos (-(euclidNormSq w) / 2)).ne'
    exact hne (h.symm.trans (integral_undef hn))
  have hp (x : Fin l → ℝ) :
      F x = (((1 / Real.sqrt (2 * Real.pi)) ^ l *
        Real.exp (-(euclidNormSq x) / 2) : ℝ) : ℂ) *
          Complex.exp (((dotProduct w x : ℝ) : ℂ) * Complex.I) := by
    unfold F f
    rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, normalDensity_product,
      ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    rfl
  have hr (x : Fin l → ℝ) :
      (F x).re = ((1 / Real.sqrt (2 * Real.pi)) ^ l *
        Real.exp (-(euclidNormSq x) / 2)) * Real.cos (dotProduct w x) := by
    rw [hp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have he := congrArg Complex.re h
  rw [← integral_complex_re hi, Complex.ofReal_re] at he
  simp_rw [hr] at he
  exact he

private lemma linear_integral_change {l : ℕ}
    (A B : Matrix (Fin l) (Fin l) ℝ)
    (hBA : B * A = 1) (hAB : A * B = 1)
    (g : (Fin l → ℝ) → ℝ) :
    (∫ y, g y) = |A.det| * ∫ x, g (A *ᵥ x) := by
  let f := A.mulVecLin.toContinuousLinearMap
  have hf (x : Fin l → ℝ) : f x = A *ᵥ x := rfl
  have hder : ∀ x ∈ (Set.univ : Set (Fin l → ℝ)),
      HasFDerivWithinAt f f Set.univ x := by
    intro x _
    exact f.hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn f Set.univ := by
    intro x _ y _ he
    have hh := congrArg (fun z => B *ᵥ z) he
    simpa only [hf, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] using hh
  have hu : f '' Set.univ = Set.univ := by
    ext y
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      refine ⟨B *ᵥ y, Set.mem_univ _, ?_⟩
      rw [hf, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have hd : LinearMap.det (Matrix.toLin' A) = A.det := by simp
  have h := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f' := fun _ => f) MeasurableSet.univ hder hinj g
  rw [hu, setIntegral_univ, setIntegral_univ] at h
  change (∫ y, g y) =
    ∫ x, |LinearMap.det (Matrix.toLin' A)| • g (A *ᵥ x) at h
  simpa only [hd, smul_eq_mul, integral_const_mul] using h

private lemma dot_linear_combination {ι : Type*} [Fintype ι] {l : ℕ}
    (c : ι → ℝ) (v : ι → Fin l → ℝ) (x : Fin l → ℝ) :
    dotProduct (∑ i, c i • v i) x = ∑ i, c i * dotProduct (v i) x := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma covariance_quadratic {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (θ : Fin n → ℝ) (x : Fin l → ℝ) :
    dotProduct (weightedCovMatrix V θ *ᵥ x) x =
      ∑ j, θ j * (dotProduct (col V j) x) ^ 2 := by
  have he : weightedCovMatrix V θ *ᵥ x =
      ∑ j, (θ j * dotProduct (col V j) x) • col V j := by
    funext i
    simp only [Matrix.mulVec, weightedCovMatrix, Matrix.of_apply,
      dotProduct, col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he, dot_linear_combination]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma symmetric_dot {l : ℕ} (S : Matrix (Fin l) (Fin l) ℝ)
    (hs : Sᵀ = S) (x y : Fin l → ℝ) :
    dotProduct x (S *ᵥ y) = dotProduct (S *ᵥ x) y := by
  conv_lhs => rw [← hs]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma gaussian_fourier_change_variables {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1)
    (θ : Fin n → ℝ) (hθ : ∀ j, 0 < θ j)
    (b : ℝ) (hb : 0 < b) :
    Integrable (gaussianKernel V θ b) ∧
    ∀ w : Fin l → ℝ,
      Real.exp (-(euclidNormSq (posDefInvSqrt (weightedCovMatrix V θ) *ᵥ w)) / 2) =
        Real.sqrt (weightedCovMatrix V θ).det * b ^ l *
          ∫ x : Fin l → ℝ, gaussianKernel V θ b x *
            Real.cos (b * dotProduct w x) := by
  let Q := weightedCovMatrix V θ
  let S := posDefInvSqrt Q
  let A := b⁻¹ • S
  let B := b • (S * Q)
  have hQ : Q.PosDef := weightedCovMatrix_posDef V θ hV hθ
  have hs : Sᵀ = S := posDefInvSqrt_symm hQ
  have hsq : S * Q * S = 1 := posDefInvSqrt_mul_self_mul hQ
  have hss : S * S * Q = 1 := posDefInvSqrt_mul_posDefInvSqrt_mul hQ
  have hBA : B * A = 1 := by
    unfold A B
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hb.ne',
      one_smul, hsq]
  have hAB : A * B = 1 := by
    unfold A B
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hb.ne',
      one_smul, ← Matrix.mul_assoc, hss]
  have hdet : Real.sqrt Q.det * b ^ l * |A.det| = 1 := by
    have hpos : 0 < Real.sqrt Q.det := Real.sqrt_pos.mpr hQ.det_pos
    have hd : A.det = (b ^ l)⁻¹ * (Real.sqrt Q.det)⁻¹ := by
      simp only [A, Matrix.det_smul, Fintype.card_fin, smul_eq_mul, inv_pow,
        S, posDefInvSqrt_det hQ]
    rw [hd, abs_of_pos (by positivity)]
    field_simp
  have ha (x : Fin l → ℝ) : b • (A *ᵥ x) = S *ᵥ x := by
    unfold A
    rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  have hd (w x : Fin l → ℝ) :
      b * dotProduct w (A *ᵥ x) = dotProduct w (S *ᵥ x) := by
    rw [← ha x]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hquad (x : Fin l → ℝ) :
      (∑ j : Fin n, θ j * (dotProduct (col V j) (S *ᵥ x)) ^ 2) =
        euclidNormSq x := by
    rw [← covariance_quadratic]
    change dotProduct (Q *ᵥ (S *ᵥ x)) (S *ᵥ x) = euclidNormSq x
    rw [symmetric_dot S hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hsq, Matrix.one_mulVec]
    simp [dotProduct, euclidNormSq, sq]
  have hi (w : Fin l → ℝ) :
      (∫ x : Fin l → ℝ, gaussianKernel V θ b x *
        Real.cos (b * dotProduct w x)) =
        |A.det| * Real.exp (-(euclidNormSq (S *ᵥ w)) / 2) := by
    rw [linear_integral_change A B hBA hAB
      (fun x => gaussianKernel V θ b x * Real.cos (b * dotProduct w x)),
      ← standard_fourier (S *ᵥ w)]
    apply congrArg (fun t : ℝ => |A.det| * t)
    apply integral_congr_ae
    filter_upwards with x
    simp only [gaussianKernel, hd, hquad, symmetric_dot S hs w x]
  constructor
  · have hz : (∫ x, gaussianKernel V θ b x) = |A.det| := by
      simpa [dotProduct, euclidNormSq] using hi 0
    by_contra hn
    rw [integral_undef hn] at hz
    rw [← hz, mul_zero] at hdet
    exact zero_ne_one hdet
  · intro w
    change Real.exp (-(euclidNormSq (S *ᵥ w)) / 2) =
      Real.sqrt Q.det * b ^ l *
        ∫ x, gaussianKernel V θ b x * Real.cos (b * dotProduct w x)
    rw [hi w, ← mul_assoc, hdet, one_mul]

private lemma signed_cos_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (c : ℝ) (I : Finset ι) :
    (∑ s : ι → Bool,
      Real.cos ((∑ i ∈ I, if s i then y i else -y i) + c)) =
      (Fintype.card (ι → Bool) : ℝ) * Real.cos c *
        ∏ i ∈ I, Real.cos (y i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    let flip := fun (s : ι → Bool) (i : ι) => if i = j then !(s i) else s i
    have hinv : Function.Involutive flip := by
      intro s
      funext i
      by_cases hi : i = j <;> simp [flip, hi]
    let e : (ι → Bool) ≃ (ι → Bool) := ⟨flip, flip, hinv, hinv⟩
    let t := fun (s : ι → Bool) (i : ι) => if s i then y i else -y i
    let g := fun s : ι → Bool => (∑ i ∈ I, t s i) + c
    let F := fun s : ι → Bool => Real.cos ((∑ i ∈ insert j I, t s i) + c)
    have he : (∑ s, F (flip s)) = ∑ s, F s := e.sum_comp F
    have hF (s : ι → Bool) : F s = Real.cos (t s j + g s) := by
      unfold F g
      rw [Finset.sum_insert hj, add_assoc]
    have hp (s : ι → Bool) :
        F s + F (flip s) = 2 * Real.cos (g s) * Real.cos (y j) := by
      have hg : g (flip s) = g s := by
        unfold g
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hij : i ≠ j := by
          intro h
          subst i
          exact hj hi
        simp [t, flip, hij]
      have ht : t (flip s) j = -t s j := by
        cases h : s j <;> simp [t, flip, h]
      have hc : Real.cos (t s j) = Real.cos (y j) := by
        cases h : s j <;> simp [t, h]
      rw [hF, hF, hg, ht, Real.cos_add (t s j) (g s),
        Real.cos_add (-t s j) (g s), Real.cos_neg, Real.sin_neg, hc]
      ring
    change (∑ s, F s) = _
    rw [Finset.prod_insert hj, mul_comm (Real.cos (y j)), ← mul_assoc, ← ih]
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    calc
      _ = ∑ s, (F s + F (flip s)) := by
        rw [Finset.sum_add_distrib, he, two_mul]
      _ = ∑ s, 2 * Real.cos (g s) * Real.cos (y j) :=
        Finset.sum_congr rfl (fun s _ => hp s)
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]

private lemma sign_cosine_average {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (D : Finset (Fin n))
    (shift x : Fin l → ℝ) (b : ℝ) :
    (∑ s : D → Bool,
      Real.cos (b * dotProduct (signSum V D s + shift) x)) ≤
      (2 : ℝ) ^ D.card *
        ∏ j ∈ D, |Real.cos (b * dotProduct (col V j) x)| := by
  let y := fun j : D => b * dotProduct (col V j.1) x
  let c := b * dotProduct shift x
  have he (s : D → Bool) :
      b * dotProduct (signSum V D s + shift) x =
        (∑ j : D, if s j then y j else -y j) + c := by
    rw [signSum_eq, add_dotProduct, dot_linear_combination,
      mul_add, Finset.mul_sum]
    unfold c
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    cases h : s j <;> simp [h, y]
  have hcard : (Fintype.card (D → Bool) : ℝ) = (2 : ℝ) ^ D.card := by
    simp [Fintype.card_fun]
  have hp : (∏ j : D, Real.cos (y j)) =
      ∏ j ∈ D, Real.cos (b * dotProduct (col V j) x) :=
    Finset.prod_attach D (fun j => Real.cos (b * dotProduct (col V j) x))
  simp_rw [he]
  rw [signed_cos_sum y c Finset.univ, hcard, hp, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, Finset.abs_prod]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Real.abs_cos_le_one _)

private lemma integrable_kernel_mul {l : ℕ}
    (K : (Fin l → ℝ) → ℝ) (hK : Integrable K)
    (hK0 : ∀ x, 0 ≤ K x)
    (f : (Fin l → ℝ) → ℝ) (hf : Continuous f)
    (hf1 : ∀ x, |f x| ≤ 1) :
    Integrable (fun x => K x * f x) := by
  apply hK.mono' (hK.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with x
  change ‖K x * f x‖ ≤ K x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 x)]
  exact mul_le_of_le_one_right (hK0 x) (hf1 x)

private lemma fourier_average_le {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1)
    (θ : Fin n → ℝ) (hθ : ∀ j, 0 < θ j)
    (D : Finset (Fin n)) (shift : Fin l → ℝ)
    (b : ℝ) (hb : 0 < b) :
    (∑ s : D → Bool,
      Real.exp (-(euclidNormSq (posDefInvSqrt (weightedCovMatrix V θ) *ᵥ
        (signSum V D s + shift))) / 2)) ≤
      Real.sqrt (weightedCovMatrix V θ).det * b ^ l *
        ((2 : ℝ) ^ D.card *
          ∫ x : Fin l → ℝ, gaussianKernel V θ b x *
            ∏ j ∈ D, |Real.cos (b * dotProduct (col V j) x)|) := by
  obtain ⟨hK, hfourier⟩ := gaussian_fourier_change_variables V hV θ hθ b hb
  let K := gaussianKernel V θ b
  let f : (D → Bool) → (Fin l → ℝ) → ℝ :=
    fun s x => Real.cos (b * dotProduct (signSum V D s + shift) x)
  let g : (Fin l → ℝ) → ℝ :=
    fun x => ∏ j ∈ D, |Real.cos (b * dotProduct (col V j) x)|
  have hK0 : ∀ x, 0 ≤ K x := gaussianKernel_nonneg V θ b
  have hf : ∀ s, Integrable (fun x => K x * f s x) := by
    intro s
    apply integrable_kernel_mul K hK hK0 (f s)
    · unfold f dotProduct
      fun_prop
    · intro x
      exact Real.abs_cos_le_one _
  have hg : Integrable (fun x => K x * g x) := by
    apply integrable_kernel_mul K hK hK0 g
    · unfold g dotProduct
      fun_prop
    · intro x
      unfold g
      rw [abs_of_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))]
      calc
        _ ≤ ∏ _j ∈ D, (1 : ℝ) :=
          prod_le_of_nonneg_pointwise (fun _ _ => abs_nonneg _)
            (fun _ _ => Real.abs_cos_le_one _)
        _ = 1 := by simp
  simp_rw [hfourier]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∑ s : D → Bool, ∫ x, K x * f s x) ≤
    (2 : ℝ) ^ D.card * ∫ x, K x * g x
  rw [← integral_finsetSum _ (fun s _ => hf s), ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ (fun s _ => hf s))
    (hg.const_mul ((2 : ℝ) ^ D.card))
  intro x
  change (∑ s : D → Bool, K x * f s x) ≤
    (2 : ℝ) ^ D.card * (K x * g x)
  rw [← Finset.mul_sum, mul_left_comm ((2 : ℝ) ^ D.card)]
  exact mul_le_mul_of_nonneg_left (sign_cosine_average V D shift x b) (hK0 x)

private lemma frame_entry {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1)
    (i k : Fin l) :
    ∑ j : Fin n, col V j i * col V j k = if i = k then 1 else 0 := by
  have h := congrArg (fun A : Matrix (Fin l) (Fin l) ℝ => A i k) hV
  simpa [Matrix.mul_apply, Matrix.one_apply, col] using h

private lemma frame_trace {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1) :
    ∑ j ∈ Finset.univ.filter (fun j => 0 < euclidNormSq (col V j)),
      euclidNormSq (col V j) = (l : ℝ) := by
  have h : ∑ j : Fin n, euclidNormSq (col V j) = (l : ℝ) := by
    unfold euclidNormSq
    rw [Finset.sum_comm]
    simp_rw [sq, frame_entry V hV]
    simp
  rw [← h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · rfl
  · exact le_antisymm (normSq_nonneg _)
      (le_of_not_gt hj)

private lemma frame_quadratic {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1)
    (x : Fin l → ℝ) :
    ∑ j : Fin n, (dotProduct (col V j) x) ^ 2 = euclidNormSq x := by
  have h : V *ᵥ (Vᵀ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  calc
    _ = dotProduct (Vᵀ *ᵥ x) (Vᵀ *ᵥ x) := by
      simp [dotProduct, Matrix.mulVec, col, sq]
    _ = dotProduct x (V *ᵥ (Vᵀ *ᵥ x)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [h]; simp [dotProduct, euclidNormSq, sq]

private noncomputable def unitCol {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (j : Fin n) : Fin l → ℝ :=
  (Real.sqrt (euclidNormSq (col V j)))⁻¹ • col V j

private lemma unitCol_norm {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (j : Fin n)
    (hj : 0 < euclidNormSq (col V j)) :
    euclidNormSq (unitCol V j) = 1 := by
  let a := euclidNormSq (col V j)
  have ha : 0 < a := hj
  calc
    _ = (Real.sqrt a)⁻¹ ^ 2 * a := by
      unfold unitCol
      change (∑ i, ((Real.sqrt a)⁻¹ * col V j i) ^ 2) =
        (Real.sqrt a)⁻¹ ^ 2 * ∑ i, (col V j i) ^ 2
      simp only [mul_pow, Finset.mul_sum]
    _ = 1 := by rw [inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']

private lemma unitCol_frame {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1)
    (i k : Fin l) :
    (∑ j ∈ Finset.univ.filter (fun j => 0 < euclidNormSq (col V j)),
      euclidNormSq (col V j) * unitCol V j i * unitCol V j k) =
      if i = k then 1 else 0 := by
  rw [← frame_entry V hV i k, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < euclidNormSq (col V j)
  · rw [if_pos hj]
    have hs := Real.sqrt_pos.2 hj
    have he := Real.sq_sqrt hj.le
    simp only [unitCol, Pi.smul_apply, smul_eq_mul]
    field_simp
    rw [he]
  · rw [if_neg hj]
    have hz := normSq_zero
      (le_antisymm (le_of_not_gt hj) (normSq_nonneg (col V j)))
    simp [hz]

private lemma bl_finset {l n : ℕ} (hl : 1 ≤ l)
    (J : Finset (Fin n)) (u : Fin n → Fin l → ℝ) (a : Fin n → ℝ)
    (hu : ∀ j ∈ J, euclidNormSq (u j) = 1)
    (ha : ∀ j ∈ J, 0 < a j)
    (hframe : ∀ i k : Fin l,
      ∑ j ∈ J, a j * u j i * u j k = if i = k then 1 else 0)
    (f : Fin n → ℝ → ℝ)
    (hc : ∀ j ∈ J, Continuous (f j))
    (hn : ∀ j ∈ J, ∀ x, 0 ≤ f j x)
    (hb : ∀ j ∈ J, ∃ C : ℝ, ∀ x, f j x ≤ C) :
    stdGaussExpectVec l (fun x =>
      ∏ j ∈ J, (f j (dotProduct (u j) x)) ^ a j) ≤
      ∏ j ∈ J, (stdGaussExpect (f j)) ^ a j := by
  let e := (Fintype.equivFin J).symm
  have hs (g : Fin n → ℝ) :
      (∑ i : Fin (Fintype.card J), g (e i).1) = ∑ j ∈ J, g j := by
    exact (e.sum_comp (fun j : J => g j.1)).trans (Finset.sum_attach J g)
  have hp (g : Fin n → ℝ) :
      (∏ i : Fin (Fintype.card J), g (e i).1) = ∏ j ∈ J, g j := by
    exact (e.prod_comp (fun j : J => g j.1)).trans (Finset.prod_attach J g)
  have h := lem_bl hl (fun i => u (e i).1) (fun i => a (e i).1)
    (fun i => hu _ (e i).2) (fun i => ha _ (e i).2)
    (fun i k => (hs (fun j => a j * u j i * u j k)).trans (hframe i k))
    (fun i => f (e i).1) (fun i => hc _ (e i).2)
    (fun i => hn _ (e i).2) (fun i => hb _ (e i).2)
  have he (x : Fin l → ℝ) :
      (∏ i : Fin (Fintype.card J),
        (f (e i).1 (∑ k, u (e i).1 k * x k)) ^ a (e i).1) =
        ∏ j ∈ J, (f j (dotProduct (u j) x)) ^ a j :=
    hp (fun j => (f j (dotProduct (u j) x)) ^ a j)
  simp_rw [he, hp (fun j => (stdGaussExpect (f j)) ^ a j)] at h
  exact h

private noncomputable def blFactor (a θ b : ℝ) (d : Prop) [Decidable d]
    (w : ℝ) : ℝ :=
  Real.exp ((1 - b ^ 2 * θ) * w ^ 2 / 2) *
    (if d then |Real.cos (b * Real.sqrt a * w)| ^ (1 / a) else 1)

private lemma blFactor_nonneg (a θ b : ℝ) (d : Prop) [Decidable d]
    (w : ℝ) : 0 ≤ blFactor a θ b d w := by
  unfold blFactor
  split_ifs <;> positivity

private lemma blFactor_continuous (a θ b : ℝ) (d : Prop) [Decidable d]
    (ha : 0 < a) : Continuous (blFactor a θ b d) := by
  unfold blFactor
  by_cases hd : d
  · simp only [if_pos hd]
    have he : 0 ≤ 1 / a := by positivity
    fun_prop
  · simp only [if_neg hd]
    fun_prop

private lemma blFactor_le_one (a θ b : ℝ) (d : Prop) [Decidable d]
    (ha : 0 < a) (hb : 1 ≤ b ^ 2 * θ) (w : ℝ) :
    blFactor a θ b d w ≤ 1 := by
  have hh : Real.exp ((1 - b ^ 2 * θ) * w ^ 2 / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
  unfold blFactor
  apply le_trans (mul_le_of_le_one_right (Real.exp_pos _).le _ ) hh
  split_ifs
  · exact Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by positivity)
  · exact le_rfl

open MeasureTheory.Measure Real in
private lemma real_dilation_integral (g : ℝ → ℝ) (c : ℝ) (hc : 0 < c) :
    (∫ x : ℝ, g (c * x)) = c⁻¹ * ∫ x : ℝ, g x := by
  simpa only [smul_eq_mul, abs_inv, abs_of_pos hc, one_div] using
    integral_comp_mul_left g c

private lemma blFactor_integral (a θ b : ℝ) (d : Prop) [Decidable d]
    (ha : 0 < a) (hθ : 0 < θ) (hb : 0 < b) :
    stdGaussExpect (blFactor a θ b d) =
      (b * Real.sqrt θ)⁻¹ *
        (if d then
          stdGaussExpect (fun g => |Real.cos (Real.sqrt (a / θ) * g)| ^ (1 / a))
        else 1) := by
  let f := fun g : ℝ =>
    if d then |Real.cos (Real.sqrt (a / θ) * g)| ^ (1 / a) else 1
  have hn : stdGaussExpect (fun _ => 1) = 1 := by
    simpa [stdGaussExpect, normalDensity] using normalDensity_integral
  have hf : stdGaussExpect f =
      (if d then
        stdGaussExpect (fun g => |Real.cos (Real.sqrt (a / θ) * g)| ^ (1 / a))
      else 1) := by
    by_cases hd : d <;> simp [f, hd, hn]
  let g := fun x : ℝ => normalDensity x * f x
  have hc : 0 < b * Real.sqrt θ := mul_pos hb (Real.sqrt_pos.mpr hθ)
  have he (x : ℝ) :
      -(x ^ 2) / 2 + (1 - b ^ 2 * θ) * x ^ 2 / 2 =
        -((b * Real.sqrt θ * x) ^ 2) / 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hθ.le]
    ring
  have hw (x : ℝ) :
      Real.sqrt (a / θ) * (b * Real.sqrt θ * x) =
        b * Real.sqrt a * x := by
    have hs := Real.sqrt_pos.mpr hθ
    rw [Real.sqrt_div ha.le]
    field_simp
  rw [← hf]
  calc
    _ = ∫ x : ℝ, g (b * Real.sqrt θ * x) := by
      unfold stdGaussExpect
      apply integral_congr_ae
      filter_upwards with x
      unfold g normalDensity f blFactor
      rw [← mul_assoc, mul_assoc (1 / Real.sqrt (2 * Real.pi)),
        ← Real.exp_add, he, hw]
    _ = (b * Real.sqrt θ)⁻¹ * stdGaussExpect f :=
      real_dilation_integral g _ hc

private lemma exists_dilation {n : ℕ} (θ : Fin n → ℝ)
    (hθ : ∀ j, 0 < θ j) :
    ∃ b : ℝ, 0 < b ∧ ∀ j, 1 ≤ b ^ 2 * θ j := by
  let b := 1 + ∑ j, (Real.sqrt (θ j))⁻¹
  have hb : 0 < b := by
    unfold b
    have h : 0 ≤ ∑ j, (Real.sqrt (θ j))⁻¹ :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  refine ⟨b, hb, ?_⟩
  intro j
  have hs := Real.sqrt_pos.2 (hθ j)
  have hj : (Real.sqrt (θ j))⁻¹ ≤ b := by
    have h := Finset.single_le_sum (f := fun k => (Real.sqrt (θ k))⁻¹)
      (fun _ _ => by positivity) (Finset.mem_univ j)
    unfold b
    linarith
  have hmul : 1 ≤ b * Real.sqrt (θ j) := by
    simpa [hs.ne'] using mul_le_mul_of_nonneg_right hj hs.le
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hmul 2
  simpa [mul_pow, Real.sq_sqrt (hθ j).le] using hp

private lemma blFactor_power (a θ b w : ℝ) (d : Prop) [Decidable d]
    (ha : 0 < a) :
    (blFactor a θ b d ((Real.sqrt a)⁻¹ * w)) ^ a =
      Real.exp ((w ^ 2 - θ * (b * w) ^ 2) / 2) *
        (if d then |Real.cos (b * w)| else 1) := by
  have hs := Real.sqrt_pos.2 ha
  have hs2 := Real.sq_sqrt ha.le
  have he :
      ((1 - b ^ 2 * θ) * ((Real.sqrt a)⁻¹ * w) ^ 2 / 2) * a =
        (w ^ 2 - θ * (b * w) ^ 2) / 2 := by
    rw [mul_pow, inv_pow, hs2]
    field_simp <;> ring
  have hw : b * Real.sqrt a * ((Real.sqrt a)⁻¹ * w) = b * w := by
    field_simp
  unfold blFactor
  rw [Real.mul_rpow (Real.exp_pos _).le (by split_ifs <;> positivity),
    ← Real.exp_mul, he, hw]
  split_ifs
  · rw [← Real.rpow_mul (abs_nonneg _), one_div, inv_mul_cancel₀ ha.ne',
      Real.rpow_one]
  · rw [Real.one_rpow]

private lemma blFactor_product_identity {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1)
    (θ : Fin n → ℝ) (b : ℝ) (D : Finset (Fin n)) (x : Fin l → ℝ) :
    let a := fun j => euclidNormSq (col V j)
    let J := Finset.univ.filter (fun j => 0 < a j)
    (1 / Real.sqrt (2 * Real.pi)) ^ l *
      Real.exp (-(euclidNormSq x) / 2) *
        (∏ j ∈ J,
          (blFactor (a j) (θ j) b (j ∈ D) (dotProduct (unitCol V j) x)) ^ a j) =
      gaussianKernel V θ b x *
        ∏ j ∈ D, |Real.cos (b * dotProduct (col V j) x)| := by
  intro a J
  let w := fun j => dotProduct (col V j) x
  let e := fun j => ((w j) ^ 2 - θ j * (b * w j) ^ 2) / 2
  let c := fun j => if j ∈ D then |Real.cos (b * w j)| else 1
  have hp :
      (∏ j ∈ J,
        (blFactor (a j) (θ j) b (j ∈ D) (dotProduct (unitCol V j) x)) ^ a j) =
        ∏ j : Fin n, Real.exp (e j) * c j := by
    unfold J
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : 0 < a j
    · rw [if_pos hj]
      have hd : dotProduct (unitCol V j) x = (Real.sqrt (a j))⁻¹ * w j := by
        simp only [unitCol, a, w, dotProduct, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, mul_assoc]
      rw [hd]
      exact blFactor_power (a j) (θ j) b (w j) (j ∈ D) hj
    · rw [if_neg hj]
      have hz : col V j = 0 := normSq_zero
        (le_antisymm (le_of_not_gt hj) (normSq_nonneg _))
      have hw : w j = 0 := by simp [w, hz, dotProduct]
      simp [e, c, hw]
  have he : ∑ j, e j =
      (euclidNormSq x - ∑ j, θ j * (b * w j) ^ 2) / 2 := by
    unfold e
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    rw [show ∑ j, w j ^ 2 = euclidNormSq x from frame_quadratic V hV x]
  have hc : ∏ j, c j = ∏ j ∈ D, |Real.cos (b * w j)| := by
    unfold c
    rw [← Finset.prod_filter]
    simp
  rw [hp, Finset.prod_mul_distrib, ← Real.exp_sum, he, hc]
  unfold gaussianKernel
  change _ = (1 / Real.sqrt (2 * Real.pi)) ^ l *
    Real.exp (-(∑ j, θ j * (b * w j) ^ 2) / 2) *
      ∏ j ∈ D, |Real.cos (b * w j)|
  rw [← mul_assoc, mul_assoc ((1 / Real.sqrt (2 * Real.pi)) ^ l),
    ← Real.exp_add]
  congr 3
  ring

private lemma scaled_factor_bound (a θ b B : ℝ) (d : Prop) [Decidable d]
    (ha : 0 < a) (hθ : 0 < θ) (hb : 0 < b)
    (hB : stdGaussExpect (fun g =>
      |Real.cos (Real.sqrt (a / θ) * g)| ^ (1 / a)) ≤ B) :
    (stdGaussExpect (blFactor a θ b d)) ^ a ≤
      b ^ (-a) * θ ^ (-a / 2) * (if d then B ^ a else 1) := by
  have hB0 := (gaussian_cos_nonneg a θ).trans hB
  have he : ((b * Real.sqrt θ)⁻¹) ^ a = b ^ (-a) * θ ^ (-a / 2) := by
    rw [Real.inv_rpow (by positivity), Real.mul_rpow hb.le (by positivity),
      mul_inv, Real.rpow_neg hb.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hθ.le, ← Real.rpow_neg hθ.le]
    congr 2
    ring
  rw [blFactor_integral a θ b d ha hθ hb,
    Real.mul_rpow (by positivity) (by
      split_ifs
      · exact gaussian_cos_nonneg _ _
      · norm_num), he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split_ifs
  · exact Real.rpow_le_rpow (gaussian_cos_nonneg _ _) hB ha.le
  · simp

private lemma gaussian_product_bound {l n : ℕ} (hl : 1 ≤ l)
    (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1)
    (θ : Fin n → ℝ) (hθ : ∀ j, 0 < θ j)
    (B : Fin n → ℝ)
    (hB_pos : ∀ j, 0 < euclidNormSq (col V j) →
      stdGaussExpect (fun g =>
        |Real.cos (Real.sqrt (euclidNormSq (col V j) / θ j) * g)| ^
          (1 / euclidNormSq (col V j))) ≤ B j)
    (D : Finset (Fin n)) (b : ℝ) (hb : 0 < b)
    (hbθ : ∀ j, 1 ≤ b ^ 2 * θ j) :
    let a := fun j => euclidNormSq (col V j)
    let J := Finset.univ.filter (fun j => 0 < a j)
    b ^ l * (∫ x : Fin l → ℝ, gaussianKernel V θ b x *
      ∏ j ∈ D, |Real.cos (b * dotProduct (col V j) x)|) ≤
      (∏ j ∈ J, θ j ^ (-(a j) / 2)) *
        (∏ j ∈ D.filter (fun j => 0 < a j), B j ^ a j) := by
  intro a J
  let f := fun j => blFactor (a j) (θ j) b (j ∈ D)
  have ha : ∀ j ∈ J, 0 < a j := fun _ hj => (Finset.mem_filter.mp hj).2
  have hbl := bl_finset hl J (unitCol V) a
    (fun j hj => unitCol_norm V j (ha j hj)) ha
    (unitCol_frame V hV) f
    (fun j hj => blFactor_continuous _ _ _ _ (ha j hj))
    (fun j _ => blFactor_nonneg _ _ _ _)
    (fun j hj => ⟨1, blFactor_le_one _ _ _ _ (ha j hj) (hbθ j)⟩)
  have hi :
      (∫ x : Fin l → ℝ, gaussianKernel V θ b x *
        ∏ j ∈ D, |Real.cos (b * dotProduct (col V j) x)|) =
        stdGaussExpectVec l (fun x =>
          ∏ j ∈ J, (f j (dotProduct (unitCol V j) x)) ^ a j) := by
    unfold stdGaussExpectVec
    apply integral_congr_ae
    filter_upwards with x
    exact (blFactor_product_identity V hV θ b D x).symm
  have hprod :
      (∏ j ∈ J, (stdGaussExpect (f j)) ^ a j) ≤
        ∏ j ∈ J, b ^ (-(a j)) * θ j ^ (-(a j) / 2) *
          (if j ∈ D then B j ^ a j else 1) := by
    apply prod_le_of_nonneg_pointwise
    · intro j hj
      apply Real.rpow_nonneg
      unfold stdGaussExpect
      apply integral_nonneg
      intro x
      exact mul_nonneg (by positivity) (blFactor_nonneg _ _ _ _ _)
    · intro j hj
      exact scaled_factor_bound _ _ _ _ _ (ha j hj) (hθ j) hb
        (hB_pos j (ha j hj))
  have hpow : ∏ j ∈ J, b ^ (-(a j)) = (b ^ l)⁻¹ := by
    rw [← Real.rpow_sum_of_pos hb, Finset.sum_neg_distrib,
      show ∑ j ∈ J, a j = (l : ℝ) from frame_trace V hV,
      Real.rpow_neg hb.le, Real.rpow_natCast]
  have hD :
      (∏ j ∈ J, if j ∈ D then B j ^ a j else 1) =
        ∏ j ∈ D.filter (fun j => 0 < a j), B j ^ a j := by
    rw [← Finset.prod_filter]
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext j
    simp [J, and_comm]
  rw [hi]
  refine (mul_le_mul_of_nonneg_left (hbl.trans hprod)
    (pow_nonneg hb.le l)).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpow, hD,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **Equation (4.1) (Per-flat repaired-word counting bound via Fourier inversion + Lemma 3.2).**
For a fixed flat `L` with `D = flatCols W L`, `S = flatComp W L`, `m = S.card`, and a fixed
restriction `p : S → Bool`, the fraction of sign words `b : Fin n → Bool` matching `p` on `S`
and satisfying `‖Q^{-1/2} (V b - P_U c)‖^2 ≤ M` is bounded by
`e^{M/2} √(det Q) (∏_{a_j > 0} θ_j^{-a_j/2}) (∏_{j ∈ D, a_j > 0} B_j^{a_j})`. -/
theorem fourier_gaussian_sign_count_bound {l n : ℕ} (hl : 1 ≤ l)
    (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1)
    (θ : Fin n → ℝ) (hθ : ∀ j, 0 < θ j)
    (B : Fin n → ℝ)
    (hB_pos : ∀ j, 0 < euclidNormSq (col V j) →
      stdGaussExpect (fun g =>
        |Real.cos (Real.sqrt (euclidNormSq (col V j) / θ j) * g)| ^
          (1 / euclidNormSq (col V j))) ≤ B j)
    (D : Finset (Fin n)) (shift : Fin l → ℝ) (Mval : ℝ) :
    let Q := weightedCovMatrix V θ
    let R := posDefInvSqrt Q * V
    let a : Fin n → ℝ := fun j => euclidNormSq (col V j)
    ((Finset.univ.filter (fun sD : D → Bool =>
      euclidNormSq (posDefInvSqrt Q *ᵥ
        ((∑ j : D, signOfBool (fun k => if hk : k ∈ D then sD ⟨k, hk⟩ else true) j.1 • col V j.1) + shift)) ≤ Mval)).card : ℝ) /
      (2 : ℝ) ^ D.card ≤
      Real.exp (Mval / 2) * Real.sqrt Q.det *
        (∏ j ∈ Finset.univ.filter (fun j => 0 < a j), (θ j) ^ (-(a j) / 2)) *
        (∏ j ∈ D.filter (fun j => 0 < a j), (B j) ^ (a j)) := by
  intro Q R a
  obtain ⟨b, hb, hbθ⟩ := exists_dilation θ hθ
  let E := fun s : D → Bool =>
    euclidNormSq (posDefInvSqrt Q *ᵥ (signSum V D s + shift))
  let I := ∫ x : Fin l → ℝ, gaussianKernel V θ b x *
    ∏ j ∈ D, |Real.cos (b * dotProduct (col V j) x)|
  let A := ∏ j ∈ Finset.univ.filter (fun j => 0 < a j), θ j ^ (-(a j) / 2)
  let C := ∏ j ∈ D.filter (fun j => 0 < a j), B j ^ a j
  have hav :
      (∑ s : D → Bool, Real.exp (-(E s) / 2)) ≤
        Real.sqrt Q.det * b ^ l * ((2 : ℝ) ^ D.card * I) :=
    fourier_average_le V hV θ hθ D shift b hb
  have hbl : b ^ l * I ≤ A * C :=
    gaussian_product_bound hl V hV θ hθ B hB_pos D b hb hbθ
  change ((Finset.univ.filter (fun s => E s ≤ Mval)).card : ℝ) /
    (2 : ℝ) ^ D.card ≤ Real.exp (Mval / 2) * Real.sqrt Q.det * A * C
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ D.card)).2
  calc
    _ ≤ Real.exp (Mval / 2) * ∑ s, Real.exp (-(E s) / 2) :=
      markov_finite E Mval
    _ ≤ Real.exp (Mval / 2) *
        (Real.sqrt Q.det * b ^ l * ((2 : ℝ) ^ D.card * I)) :=
      mul_le_mul_of_nonneg_left hav (Real.exp_pos _).le
    _ = (Real.exp (Mval / 2) * Real.sqrt Q.det * (2 : ℝ) ^ D.card) *
        (b ^ l * I) := by ring
    _ ≤ (Real.exp (Mval / 2) * Real.sqrt Q.det * (2 : ℝ) ^ D.card) *
        (A * C) := mul_le_mul_of_nonneg_left hbl (by positivity)
    _ = _ := by ring

private lemma positive_B {l n : ℕ} (hl : 1 ≤ l)
    (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1)
    (θ : Fin n → ℝ) (hθ : ∀ j, 0 < θ j)
    (B : Fin n → ℝ)
    (hB_pos : ∀ j, 0 < euclidNormSq (col V j) →
      stdGaussExpect (fun g =>
        |Real.cos (Real.sqrt (euclidNormSq (col V j) / θ j) * g)| ^
          (1 / euclidNormSq (col V j))) ≤ B j)
    (hB_zero : ∀ j, euclidNormSq (col V j) = 0 → B j = 1) :
    ∀ j, 0 < B j := by
  intro j
  rcases (normSq_nonneg (col V j)).eq_or_lt with hj | hj
  · rw [hB_zero j hj.symm]
    norm_num
  have hB0 := (gaussian_cos_nonneg _ _).trans (hB_pos j hj)
  by_contra h
  have hzero : B j = 0 := le_antisymm (not_lt.mp h) hB0
  let D : Finset (Fin n) := {j}
  let s : D → Bool := fun _ => true
  let shift := -signSum V D s
  let Q := weightedCovMatrix V θ
  let F := Finset.univ.filter (fun t : D → Bool =>
    euclidNormSq (posDefInvSqrt Q *ᵥ (signSum V D t + shift)) ≤ 0)
  have hs : s ∈ F := by
    simp [F, shift, euclidNormSq]
  have hc : 0 < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨s, hs⟩
  have hh := fourier_gaussian_sign_count_bound hl V hV θ hθ B hB_pos D shift 0
  change (F.card : ℝ) / (2 : ℝ) ^ D.card ≤
    Real.exp (0 / 2) * Real.sqrt Q.det *
      (∏ k ∈ Finset.univ.filter (fun k => 0 < euclidNormSq (col V k)),
        θ k ^ (-(euclidNormSq (col V k)) / 2)) *
      (∏ k ∈ D.filter (fun k => 0 < euclidNormSq (col V k)),
        B k ^ euclidNormSq (col V k)) at hh
  have hp : (∏ k ∈ D.filter (fun k => 0 < euclidNormSq (col V k)),
      B k ^ euclidNormSq (col V k)) = 0 := by
    apply Finset.prod_eq_zero (i := j)
    · exact Finset.mem_filter.mpr ⟨by simp [D], hj⟩
    · rw [hzero, Real.zero_rpow hj.ne']
  rw [hp, mul_zero] at hh
  exact (not_lt_of_ge hh) (by positivity)

private noncomputable def columnSpan {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (D : Finset (Fin n)) :
    Submodule ℝ (Fin r → ℝ) :=
  Submodule.span ℝ (Set.image (col W) (D : Set (Fin n)))

private noncomputable def allFlats {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) : Finset (Submodule ℝ (Fin r → ℝ)) :=
  Finset.univ.image (columnSpan W)

private lemma mem_columns_span {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (D : Finset (Fin n))
    {j : Fin n} (hj : j ∈ D) :
    col W j ∈ columnSpan W D := by
  exact Submodule.subset_span ⟨j, hj, rfl⟩

private lemma columnSpan_mono {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) {D E : Finset (Fin n)}
    (h : D ⊆ E) : columnSpan W D ≤ columnSpan W E := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  exact mem_columns_span W E (h hj)

private lemma flat_span {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) (hL : L ∈ allFlats W) :
    columnSpan W (flatCols W L) = L := by
  obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hL
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.mp hj).2
  · apply columnSpan_mono
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_columns_span W D hj⟩

private lemma flat_partition {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) :
    flatCols W L ∪ flatComp W L = Finset.univ ∧
      Disjoint (flatCols W L) (flatComp W L) := by
  constructor
  · ext j
    simp [flatCols, flatComp, em]
  · rw [Finset.disjoint_left]
    intro j hj hk
    exact (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hj).2

private lemma flat_card_add {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) :
    (flatCols W L).card + (flatComp W L).card = n := by
  obtain ⟨hu, hd⟩ := flat_partition W L
  rw [← Finset.card_union_of_disjoint hd, hu]
  simp

private noncomputable def flipSets {n : ℕ}
    (S : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.range (k + 1)).biUnion fun i => S.powersetCard i

private lemma flipSets_card {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    (flipSets S k).card ≤ Vmk S.card k := by
  unfold flipSets Vmk
  refine Finset.card_biUnion_le.trans ?_
  simp [Finset.card_powersetCard]

private lemma mem_flipSets {n : ℕ} {S E : Finset (Fin n)} {k : ℕ}
    (hE : E ⊆ S) (hk : E.card ≤ k) : E ∈ flipSets S k := by
  exact Finset.mem_biUnion.mpr ⟨E.card, Finset.mem_range.mpr (by omega),
    Finset.mem_powersetCard.mpr ⟨hE, rfl⟩⟩

private noncomputable def patterns {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) : Finset (flatComp W L → Bool) :=
  Finset.univ.filter fun p : flatComp W L → Bool =>
    ∃ b : Fin n → Bool, IsExposedOnFlat W L b ∧
      ∀ j : flatComp W L, b j.1 = p j

private noncomputable def goodSigns {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (θ : Fin n → ℝ)
    (D : Finset (Fin n)) (shift : Fin l → ℝ) (M : ℝ) :
    Finset (D → Bool) :=
  Finset.univ.filter fun s : D → Bool =>
    euclidNormSq (posDefInvSqrt (weightedCovMatrix V θ) *ᵥ
      (signSum V D s + shift)) ≤ M

private noncomputable def joinWord {n : ℕ}
    (D S : Finset (Fin n)) (p : S → Bool)
    (E : Finset (Fin n)) (s : D → Bool) (j : Fin n) : Bool :=
  if hj : j ∈ D then s ⟨j, hj⟩
  else if hk : j ∈ S then
    if j ∈ E then !(p ⟨j, hk⟩) else p ⟨j, hk⟩
  else true

private noncomputable def repairedWords {r l n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (V : Matrix (Fin l) (Fin n) ℝ) (θ : Fin n → ℝ)
    (u : Fin l → ℝ) (M : ℝ) (L : Submodule ℝ (Fin r → ℝ)) :
    Finset (Fin n → Bool) :=
  let D := flatCols W L
  let S := flatComp W L
  let k := r - Module.finrank ℝ L
  (patterns W L).biUnion fun p =>
    (flipSets S k).biUnion fun E =>
      (goodSigns V θ D (signSum V S p - u) M).image (joinWord D S p E)

private lemma mulVec_columns {l n : ℕ}
    (V : Matrix (Fin l) (Fin n) ℝ) (s : Fin n → ℝ) :
    V *ᵥ s = ∑ j, s j • col V j := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, col, mul_comm]

private lemma repairedWords_mem {r l n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (V : Matrix (Fin l) (Fin n) ℝ) (θ : Fin n → ℝ)
    (u : Fin l → ℝ) (M : ℝ) (L : Submodule ℝ (Fin r → ℝ))
    (b t : Fin n → Bool) (hexp : IsExposedOnFlat W L b)
    (hagree : ∀ j ∈ flatCols W L, t j = b j)
    (hflip : (Finset.univ.filter (fun j => t j ≠ b j)).card ≤
      r - Module.finrank ℝ L)
    (hcost : euclidNormSq (posDefInvSqrt (weightedCovMatrix V θ) *ᵥ
      (V *ᵥ signOfBool b - u)) ≤ M) :
    t ∈ repairedWords W V θ u M L := by
  let D := flatCols W L
  let S := flatComp W L
  let p : S → Bool := fun j => b j.1
  let s : D → Bool := fun j => b j.1
  let E := Finset.univ.filter (fun j => t j ≠ b j)
  have hE : E ⊆ S := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hjL
    exact (Finset.mem_filter.mp hj).2
      (hagree j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjL⟩))
  have hp : p ∈ patterns W L :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hexp, fun _ => rfl⟩
  have heq : signSum V D s + (signSum V S p - u) =
      V *ᵥ signOfBool b - u := by
    obtain ⟨hu, hd⟩ := flat_partition W L
    unfold s p D S
    rw [signSum_restrict, signSum_restrict, ← add_sub_assoc,
      ← Finset.sum_union hd, hu, mulVec_columns]
  have hs : s ∈ goodSigns V θ D (signSum V S p - u) M := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [heq]
    exact hcost
  have ht : joinWord D S p E s = t := by
    funext j
    by_cases hj : j ∈ D
    · simp [joinWord, hj, s, hagree j hj]
    · have hk : j ∈ S := by
        have hu : j ∈ D ∪ S := by
          rw [show D ∪ S = Finset.univ from (flat_partition W L).1]
          exact Finset.mem_univ _
        exact (Finset.mem_union.mp hu).resolve_left hj
      cases hbj : b j <;> cases htj : t j <;>
        simp [joinWord, hj, hk, E, p, hbj, htj]
  exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr
    ⟨E, mem_flipSets hE hflip, Finset.mem_image.mpr ⟨s, hs, ht⟩⟩⟩

private noncomputable def wordDirection {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (t : Fin n → Bool) : Fin n → ℝ :=
  if h : ∃ v : Fin n → ℝ, W *ᵥ v = 0 ∧
      ∀ j, IsNonconstantCoord W j → signOfBool t j * v j < 0 then
    h.choose
  else 0

private lemma wordDirection_spec {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (t : Fin n → Bool)
    (h : ∃ v : Fin n → ℝ, W *ᵥ v = 0 ∧
      ∀ j, IsNonconstantCoord W j → signOfBool t j * v j < 0) :
    W *ᵥ wordDirection W t = 0 ∧
      ∀ j, IsNonconstantCoord W j → signOfBool t j * wordDirection W t j < 0 := by
  rw [wordDirection, dif_pos h]
  exact h.choose_spec

private lemma illumination_le_words {r n l : ℕ}
    (hr : 1 ≤ r) (hrn : r < n) (hl : 1 ≤ l)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (U : Matrix (Fin l) (Fin r) ℝ) (hU : U * Uᵀ = 1)
    (θ γ : Fin n → ℝ) (hθ : ∀ j, 0 < θ j) (hγ : ∀ j, 0 < γ j) :
    let V := U * W
    let Q := weightedCovMatrix V θ
    let R := posDefInvSqrt Q * V
    let M := nestedRoundingCost R γ
    illuminationNumber (cubeSection W c) ≤
      ∑ L ∈ allFlats W, (repairedWords W V θ (U *ᵥ c) M L).card := by
  intro V Q R M
  let words := (allFlats W).biUnion (repairedWords W V θ (U *ᵥ c) M)
  let dirs := words.image (wordDirection W)
  have hV : V * Vᵀ = 1 := orthogonal_product W U hW hU
  have hQ : Q.PosDef := weightedCovMatrix_posDef V θ hV hθ
  have hR : R.rank = l := rank_posDefInvSqrt_mul hQ V hV
  have hcover : ∀ x ∈ (cubeSection W c).extremePoints ℝ,
      ∃ v ∈ dirs, IlluminatesBy (cubeSection W c) v x := by
    intro x hx
    have hxK : x ∈ cubeSection W c := hx.1
    obtain ⟨s, hs, hagree, hcost⟩ := lem_rounding hl R hR γ hγ x hxK.1
    let b : Fin n → Bool := fun j => decide (s j = 1)
    have hb : signOfBool b = s := by
      funext j
      rcases hs j with hj | hj <;> norm_num [signOfBool, b, hj]
    obtain ⟨L, hexp⟩ := exists_exposed_flat W hW b
    have hL : L ∈ allFlats W :=
      Finset.mem_image.mpr ⟨flatCols W L, Finset.mem_univ _, hexp.1⟩
    obtain ⟨t, v, ht, hflip, htx, hv, hsign⟩ :=
      lem_repair_exists W c hW hopen x hx L b hexp
        (by rw [hb]; exact hagree)
    have hxV : V *ᵥ x = U *ᵥ c := by
      unfold V
      rw [← Matrix.mulVec_mulVec, hxK.2]
    have hc : euclidNormSq (posDefInvSqrt Q *ᵥ
        (V *ᵥ signOfBool b - U *ᵥ c)) ≤ M := by
      rw [hb, ← hxV, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      exact hcost
    have hmem : t ∈ words :=
      Finset.mem_biUnion.mpr ⟨L, hL,
        repairedWords_mem W V θ (U *ᵥ c) M L b t hexp ht hflip hc⟩
    obtain ⟨hk, hsg⟩ := wordDirection_spec W t ⟨v, hv, hsign⟩
    exact ⟨wordDirection W t, Finset.mem_image.mpr ⟨t, hmem, rfl⟩,
      illuminatesBy_of_repaired_dir hrn W c hW hopen t (wordDirection W t)
        hk hsg x hxK htx⟩
  exact (illuminationNumber_cubeSection_le_of_vertices hr hrn W c hW hopen hcover).trans
    (Finset.card_image_le.trans Finset.card_biUnion_le)

private lemma union_real_bound {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (A : ℝ)
    (h : ∀ i ∈ s, ((f i).card : ℝ) ≤ A) :
    ((s.biUnion f).card : ℝ) ≤ (s.card : ℝ) * A := by
  calc
    _ ≤ ((∑ i ∈ s, (f i).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i ∈ s, ((f i).card : ℝ) := by simp
    _ ≤ ∑ _i ∈ s, A := Finset.sum_le_sum h
    _ = _ := by simp

private lemma remove_zero_factors {n : ℕ}
    (a B : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (D : Finset (Fin n)) :
    (∏ j ∈ D.filter (fun j => 0 < a j), B j ^ a j) =
      ∏ j ∈ D, B j ^ a j := by
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs with hj
  · rfl
  · rw [show a j = 0 from le_antisymm (le_of_not_gt hj) (ha j),
      Real.rpow_zero]

private noncomputable def flatWeight {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) : ℝ :=
  (Vmk (flatComp W L).card (r - Module.finrank ℝ L) : ℝ) ^ 2 /
    (2 : ℝ) ^ (flatComp W L).card

private lemma flatWeight_nonneg {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) : 0 ≤ flatWeight W L := by
  unfold flatWeight
  positivity

private lemma flat_repaired_count_bound {r l n : ℕ} (hl : 1 ≤ l)
    (W : Matrix (Fin r) (Fin n) ℝ)
    (V : Matrix (Fin l) (Fin n) ℝ) (hV : V * Vᵀ = 1)
    (θ : Fin n → ℝ) (hθ : ∀ j, 0 < θ j)
    (B : Fin n → ℝ) (hB : ∀ j, 0 < B j)
    (hB_pos : ∀ j, 0 < euclidNormSq (col V j) →
      stdGaussExpect (fun g =>
        |Real.cos (Real.sqrt (euclidNormSq (col V j) / θ j) * g)| ^
          (1 / euclidNormSq (col V j))) ≤ B j)
    (u : Fin l → ℝ) (M : ℝ) (L : Submodule ℝ (Fin r → ℝ)) :
    let a := fun j => euclidNormSq (col V j)
    let Q := weightedCovMatrix V θ
    ((repairedWords W V θ u M L).card : ℝ) / (2 : ℝ) ^ n ≤
      (Real.exp (M / 2) * Real.sqrt Q.det *
        ∏ j ∈ Finset.univ.filter (fun j => 0 < a j), θ j ^ (-(a j) / 2)) *
      (flatWeight W L * ∏ j ∈ flatCols W L, B j ^ a j) := by
  intro a Q
  let D := flatCols W L
  let S := flatComp W L
  let k := r - Module.finrank ℝ L
  let N := (Vmk S.card k : ℝ)
  let A := Real.exp (M / 2) * Real.sqrt Q.det *
    ∏ j ∈ Finset.univ.filter (fun j => 0 < a j), θ j ^ (-(a j) / 2)
  let C := ∏ j ∈ D, B j ^ a j
  let H := A * C * (2 : ℝ) ^ D.card
  have hA : 0 ≤ A := by
    unfold A
    apply mul_nonneg (by positivity)
    exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hθ j).le _
  have hC : 0 ≤ C :=
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hB j).le _
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg hA hC) (by positivity)
  have hN : 0 ≤ N := by unfold N; positivity
  have hgood (p : S → Bool) :
      ((goodSigns V θ D (signSum V S p - u) M).card : ℝ) ≤ H := by
    have hh := fourier_gaussian_sign_count_bound hl V hV θ hθ B hB_pos D
      (signSum V S p - u) M
    change ((goodSigns V θ D (signSum V S p - u) M).card : ℝ) /
      (2 : ℝ) ^ D.card ≤
      A * (∏ j ∈ D.filter (fun j => 0 < a j), B j ^ a j) at hh
    rw [remove_zero_factors a B (fun j => normSq_nonneg _) D] at hh
    exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ D.card)).mp hh
  have hcard : ((repairedWords W V θ u M L).card : ℝ) ≤ N * (N * H) := by
    unfold repairedWords
    refine (union_real_bound _ _ (N * H) ?_).trans ?_
    · intro p _
      refine (union_real_bound _ _ H ?_).trans ?_
      · intro E _
        exact le_trans (by exact_mod_cast Finset.card_image_le) (hgood p)
      · apply mul_le_mul_of_nonneg_right _ hH
        change ((flipSets S k).card : ℝ) ≤ (Vmk S.card k : ℝ)
        exact_mod_cast flipSets_card S k
    · apply mul_le_mul_of_nonneg_right _ (mul_nonneg hN hH)
      change ((patterns W L).card : ℝ) ≤ (Vmk S.card k : ℝ)
      have hp : (patterns W L).card ≤ Vmk S.card k :=
        card_exposed_sign_patterns_le W L
      exact_mod_cast hp
  change ((repairedWords W V θ u M L).card : ℝ) / (2 : ℝ) ^ n ≤
    A * (N ^ 2 / (2 : ℝ) ^ S.card * C)
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).2
  refine hcard.trans (le_of_eq ?_)
  have hn : D.card + S.card = n := flat_card_add W L
  have hp : (2 : ℝ) ^ n = (2 : ℝ) ^ D.card * (2 : ℝ) ^ S.card := by
    rw [← pow_add, hn]
  rw [hp]
  unfold H
  field_simp <;> ring

private lemma illumination_flat_sum {r n l : ℕ}
    (hr : 1 ≤ r) (hrn : r < n) (hl : 1 ≤ l)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    (U : Matrix (Fin l) (Fin r) ℝ) (hU : U * Uᵀ = 1)
    (θ γ : Fin n → ℝ) (hθ : ∀ j, 0 < θ j) (hγ : ∀ j, 0 < γ j)
    (B : Fin n → ℝ) (hB : ∀ j, 0 < B j)
    (hB_pos : ∀ j, 0 < euclidNormSq (col (U * W) j) →
      stdGaussExpect (fun g =>
        |Real.cos (Real.sqrt (euclidNormSq (col (U * W) j) / θ j) * g)| ^
          (1 / euclidNormSq (col (U * W) j))) ≤ B j) :
    let V := U * W
    let Q := weightedCovMatrix V θ
    let R := posDefInvSqrt Q * V
    let a := fun j => euclidNormSq (col V j)
    (illuminationNumber (cubeSection W c) : ℝ) / (2 : ℝ) ^ n ≤
      (Real.exp (nestedRoundingCost R γ / 2) * Real.sqrt Q.det *
        ∏ j ∈ Finset.univ.filter (fun j => 0 < a j), θ j ^ (-(a j) / 2)) *
      ∑ L ∈ allFlats W, flatWeight W L * ∏ j ∈ flatCols W L, B j ^ a j := by
  intro V Q R a
  have hV : V * Vᵀ = 1 := orthogonal_product W U hW hU
  have h := illumination_le_words hr hrn hl W c hW hopen U hU θ γ hθ hγ
  let M := nestedRoundingCost R γ
  have hc : (illuminationNumber (cubeSection W c) : ℝ) ≤
      ∑ L ∈ allFlats W, ((repairedWords W V θ (U *ᵥ c) M L).card : ℝ) := by
    exact_mod_cast h
  refine (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (2 : ℝ) ^ n)).trans ?_
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro L _
  exact flat_repaired_count_bound hl W V hV θ hθ B hB hB_pos (U *ᵥ c) M L

private noncomputable def marginal {n : ℕ} (μ : Finset (Fin n) → ℝ)
    (j : Fin n) : ℝ :=
  ∑ F ∈ Finset.univ.filter (fun F : Finset (Fin n) => j ∈ F), μ F

private lemma marginal_nonneg {n : ℕ} (μ : Finset (Fin n) → ℝ)
    (hμ : ∀ F, 0 ≤ μ F) (j : Fin n) :
    0 ≤ marginal μ j :=
  Finset.sum_nonneg fun F _ => hμ F

private lemma marginal_sum {n : ℕ} (μ : Finset (Fin n) → ℝ)
    (f : Fin n → ℝ) :
    ∑ j, marginal μ j * f j =
      ∑ T : Finset (Fin n), μ T * ∑ j ∈ T, f j := by
  unfold marginal
  simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.mul_sum, ← Finset.sum_filter]
  simp

private lemma finite_exp_jensen {ι : Type*} [Fintype ι]
    (μ f : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) :
    Real.exp (∑ i, μ i * f i) ≤ ∑ i, μ i * Real.exp (f i) := by
  let a := ∑ i, μ i * f i
  have ht (i : ι) : Real.exp a * (f i - a + 1) ≤ Real.exp (f i) := by
    calc
      _ ≤ Real.exp a * Real.exp (f i - a) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have he : ∑ i, μ i * (f i - a + 1) = 1 := by
    simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    change a - a + 1 = 1
    ring
  calc
    _ = ∑ i, μ i * (Real.exp a * (f i - a + 1)) := by
      simp_rw [mul_left_comm (μ _) (Real.exp a)]
      rw [← Finset.mul_sum, he, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (ht i) (hμ i)

private lemma marginal_prod_jensen {n : ℕ}
    (μ : Finset (Fin n) → ℝ)
    (hμ : ∀ F, 0 ≤ μ F) (hs : ∑ F, μ F = 1)
    (f : Fin n → ℝ) (hf : ∀ j, 0 < f j) :
    (∏ j, f j ^ marginal μ j) ≤
      ∑ T : Finset (Fin n), μ T * ∏ j ∈ T, f j := by
  have h := finite_exp_jensen μ
    (fun T => ∑ j ∈ T, Real.log (f j)) hμ hs
  rw [← marginal_sum μ (fun j => Real.log (f j))] at h
  simp_rw [Real.exp_sum, Real.exp_log (hf _)] at h
  have he (j : Fin n) :
      f j ^ marginal μ j = Real.exp (marginal μ j * Real.log (f j)) := by
    rw [Real.rpow_def_of_pos (hf j), mul_comm]
  simp_rw [he]
  exact h

private noncomputable def inclusionRatio {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (q : ℝ) (p : Fin n → ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) (j : Fin n) : ℝ :=
  if j ∈ flatCols W L then 1 - p j else p j * q / (1 - q)

private lemma inclusionRatio_pos {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j ∧ p j < 1)
    (L : Submodule ℝ (Fin r → ℝ)) (j : Fin n) :
    0 < inclusionRatio W q p L j := by
  unfold inclusionRatio
  split_ifs
  · exact sub_pos.mpr (hp j).2
  · exact div_pos (mul_pos (hp j).1 hq) (sub_pos.mpr hq1)

private noncomputable def samplingBase {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) (q : ℝ) (l : ℕ)
    (L : Submodule ℝ (Fin r → ℝ)) : ℝ :=
  q ^ Module.finrank ℝ L * (1 - q) ^ (flatComp W L).card / q ^ l

private lemma samplingBase_nonneg {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ) {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (l : ℕ)
    (L : Submodule ℝ (Fin r → ℝ)) :
    0 ≤ samplingBase W q l L := by
  have h := sub_pos.mpr hq1
  unfold samplingBase
  positivity

private noncomputable def subsetMass {n : ℕ}
    (p : Fin n → ℝ) (R : Finset (Fin n)) : ℝ :=
  (∏ j ∈ R, p j) * ∏ j ∈ Finset.univ \ R, (1 - p j)

private lemma subsetMass_nonneg {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (R : Finset (Fin n)) : 0 ≤ subsetMass p R := by
  exact mul_nonneg (Finset.prod_nonneg fun j _ => (hp j).1)
    (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hp j).2)

private lemma subsetMass_sum {n : ℕ} (p : Fin n → ℝ) :
    ∑ R ∈ (Finset.univ : Finset (Fin n)).powerset, subsetMass p R = 1 := by
  unfold subsetMass
  rw [← Finset.prod_add]
  simp

private lemma forced_mass {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) (F : Finset (Fin n))
    (hF : F ⊆ flatCols W L) (hspan : columnSpan W F = L)
    (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    (∏ j ∈ F, p j) * (∏ j ∈ flatComp W L, (1 - p j)) ≤
      ∑ R ∈ (Finset.univ : Finset (Fin n)).powerset,
        if columnSpan W R = L then subsetMass p R else 0 := by
  let D := flatCols W L
  let S := flatComp W L
  let a := fun j => if j ∈ D then p j else 0
  let b := fun j => if j ∈ F then 0 else 1 - p j
  have he (j : Fin n) :
      a j + b j =
        (if j ∈ F then p j else 1) * (if j ∈ S then 1 - p j else 1) := by
    have hcomp : j ∈ S ↔ j ∉ D := by simp [S, D, flatComp, flatCols]
    by_cases hj : j ∈ F
    · have hd : j ∈ D := hF hj
      simp [a, b, hj, hd, hcomp]
    · by_cases hd : j ∈ D <;> simp [a, b, hj, hd, hcomp]
  have hprod : (∏ j, (a j + b j)) =
      (∏ j ∈ F, p j) * ∏ j ∈ S, (1 - p j) := by
    simp_rw [he]
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
    simp
  change (∏ j ∈ F, p j) * (∏ j ∈ S, (1 - p j)) ≤ _
  rw [← hprod, Finset.prod_add]
  apply Finset.sum_le_sum
  intro R _
  have hnn : 0 ≤ if columnSpan W R = L then subsetMass p R else 0 := by
    split_ifs
    · exact subsetMass_nonneg p hp R
    · exact le_rfl
  by_cases hRD : R ⊆ D
  · by_cases hFR : F ⊆ R
    · have heq : columnSpan W R = L := by
        apply le_antisymm
        · apply Submodule.span_le.mpr
          rintro _ ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.mp (hRD hj)).2
        · rw [← hspan]
          exact columnSpan_mono W hFR
      rw [if_pos heq]
      apply le_of_eq
      unfold subsetMass
      congr 1
      · apply Finset.prod_congr rfl
        intro j hj
        exact if_pos (hRD hj)
      · apply Finset.prod_congr rfl
        intro j hj
        exact if_neg (fun h => (Finset.mem_sdiff.mp hj).2 (hFR h))
    · obtain ⟨j, hj, hjR⟩ := Finset.not_subset.mp hFR
      have hz : (∏ i ∈ Finset.univ \ R, b i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjR⟩)
          (by simp [b, hj])
      rw [hz, mul_zero]
      exact hnn
  · obtain ⟨j, hj, hjD⟩ := Finset.not_subset.mp hRD
    have hz : (∏ i ∈ R, a i) = 0 :=
      Finset.prod_eq_zero hj (by simp [a, hjD])
    rw [hz, zero_mul]
    exact hnn

private lemma extend_independent_columns {r n l : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) (hL : L ∈ allFlats W)
    (T : Finset (Fin n)) (hT : T.card = l)
    (hRank : (W.submatrix id (fun x : T => x.1)).rank = l) :
    ∃ F : Finset (Fin n), T ∩ flatCols W L ⊆ F ∧
      F ⊆ flatCols W L ∧ columnSpan W F = L ∧
      F.card ≤ Module.finrank ℝ L := by
  let D := flatCols W L
  let E := T ∩ D
  have hED : E ⊆ D := Finset.inter_subset_right
  have hET : E ⊆ T := Finset.inter_subset_left
  have hli : LinearIndependent ℝ (fun j : T => col W j.1) := by
    rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_coe, hT]
    have hcols := Matrix.rank_eq_finrank_span_cols
      (W.submatrix id (fun x : T => x.1))
    rw [hRank] at hcols
    first
    | exact hcols.le
    | exact hcols.ge
  let e : E → T := fun j => ⟨j.1, hET j.2⟩
  have he : Function.Injective e := by
    intro i j hij
    exact Subtype.ext (congrArg (fun x : T => x.1) hij)
  have hliE : LinearIndependent ℝ (fun j : E => col W j.1) :=
    hli.comp e he
  have hrange : Set.range (fun j : E => col W j.1) =
      Set.image (col W) (E : Set (Fin n)) := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.1, j.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  have hcE : E.card ≤ Module.finrank ℝ (columnSpan W E) := by
    have hh := linearIndependent_iff_card_le_finrank_span.mp hliE
    rw [Fintype.card_coe, hrange] at hh
    exact hh
  let P := D.powerset.filter fun F =>
    E ⊆ F ∧ F.card ≤ Module.finrank ℝ (columnSpan W F)
  have hEP : E ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hED, Finset.Subset.refl _, hcE⟩
  obtain ⟨F, hFP, hmax⟩ :=
    Finset.exists_max_image P (fun F => F.card) ⟨E, hEP⟩
  obtain ⟨hFD', hEF, hcF⟩ := Finset.mem_filter.mp hFP
  have hFD : F ⊆ D := Finset.mem_powerset.mp hFD'
  have hD : columnSpan W D = L := flat_span W L hL
  have hspan : columnSpan W F = L := by
    apply le_antisymm
    · exact (columnSpan_mono W hFD).trans hD.le
    · refine hD.ge.trans ?_
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      by_contra hnot
      have hjF : j ∉ F := fun h => hnot (mem_columns_span W F h)
      have hsub : F ⊆ insert j F := Finset.subset_insert _ _
      have hlt : columnSpan W F < columnSpan W (insert j F) := by
        refine lt_of_le_not_ge (columnSpan_mono W hsub) ?_
        intro hle
        exact hnot (hle (mem_columns_span W (insert j F)
          (Finset.mem_insert_self _ _)))
      have hdim := Submodule.finrank_lt_finrank_of_lt hlt
      have hmem : insert j F ∈ P := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, hEF.trans hsub, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hj
          · exact hFD hi
        · rw [Finset.card_insert_of_notMem hjF]
          omega
      have hc := hmax (insert j F) hmem
      rw [Finset.card_insert_of_notMem hjF] at hc
      omega
  refine ⟨F, hEF, hFD, hspan, ?_⟩
  rw [hspan] at hcF
  exact hcF

private lemma conditional_flat_mass {r n l : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ)) (hL : L ∈ allFlats W)
    (T : Finset (Fin n)) (hT : T.card = l)
    (hRank : (W.submatrix id (fun x : T => x.1)).rank = l)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j ∧ p j < 1) :
    let c := fun j => if j ∈ T then 1 - p j else q
    samplingBase W q l L * (∏ j ∈ T, inclusionRatio W q p L j) ≤
      ∑ R ∈ (Finset.univ : Finset (Fin n)).powerset,
        if columnSpan W R = L then subsetMass c R else 0 := by
  intro c
  let D := flatCols W L
  let S := flatComp W L
  let f := inclusionRatio W q p L
  obtain ⟨F, hTF, hFD, hspan, hcard⟩ :=
    extend_independent_columns W L hL T hT hRank
  have hc (j : Fin n) : 0 ≤ c j ∧ c j ≤ 1 := by
    unfold c
    split_ifs
    · constructor <;> linarith [(hp j).1, (hp j).2]
    · exact ⟨hq.le, hq1.le⟩
  have he (j : Fin n) :
      (if j ∈ F then c j else 1) * (if j ∈ S then 1 - c j else 1) =
        (if j ∈ F then q else 1) * (if j ∈ S then 1 - q else 1) *
          (if j ∈ T then f j / q else 1) := by
    have hs : j ∈ S ↔ j ∉ D := by simp [S, D, flatComp, flatCols]
    have hqne : q ≠ 0 := hq.ne'
    have hq1ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
    by_cases hj : j ∈ D
    · by_cases ht : j ∈ T
      · have hf : j ∈ F := hTF (Finset.mem_inter.mpr ⟨ht, hj⟩)
        have hfj : f j = 1 - p j := if_pos hj
        simp [c, hs, hj, ht, hf, hfj] <;> field_simp
      · simp [c, hs, hj, ht]
    · have hf : j ∉ F := fun h => hj (hFD h)
      by_cases ht : j ∈ T
      · have hfj : f j = p j * q / (1 - q) := if_neg hj
        simp [c, hs, hj, hf, ht, hfj]
        field_simp
      · simp [c, hs, hj, hf, ht]
  have hprod :
      (∏ j ∈ F, c j) * (∏ j ∈ S, (1 - c j)) =
        q ^ F.card * (1 - q) ^ S.card * ((∏ j ∈ T, f j) / q ^ l) := by
    have hh := Finset.prod_congr (s₁ := Finset.univ) rfl (fun j _ => he j)
    simp only [Finset.prod_mul_distrib] at hh
    simp only [← Finset.prod_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.prod_const, Finset.prod_div_distrib, hT] at hh
    exact hh
  have hqpow : q ^ Module.finrank ℝ L ≤ q ^ F.card :=
    pow_le_pow_of_le_one hq.le hq1.le hcard
  have hf0 : 0 ≤ ∏ j ∈ T, f j :=
    Finset.prod_nonneg fun j _ => (inclusionRatio_pos W hq hq1 p hp L j).le
  refine le_trans ?_ (forced_mass W L F hFD hspan c hc)
  change q ^ Module.finrank ℝ L * (1 - q) ^ S.card / q ^ l *
    (∏ j ∈ T, f j) ≤ (∏ j ∈ F, c j) * (∏ j ∈ S, (1 - c j))
  rw [hprod, div_mul_eq_mul_div, mul_div_assoc]
  have h1 : 0 < 1 - q := sub_pos.mpr hq1
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hqpow (pow_nonneg h1.le S.card))
    (div_nonneg hf0 (pow_nonneg hq.le l))

private lemma conditional_flat_sum {r n l : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (T : Finset (Fin n)) (hT : T.card = l)
    (hRank : (W.submatrix id (fun x : T => x.1)).rank = l)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j ∧ p j < 1) :
    (∑ L ∈ allFlats W, samplingBase W q l L *
      ∏ j ∈ T, inclusionRatio W q p L j) ≤ 1 := by
  let c := fun j => if j ∈ T then 1 - p j else q
  calc
    _ ≤ ∑ L ∈ allFlats W, ∑ R ∈ (Finset.univ : Finset (Fin n)).powerset,
        if columnSpan W R = L then subsetMass c R else 0 := by
      apply Finset.sum_le_sum
      intro L hL
      exact conditional_flat_mass W L hL T hT hRank q hq hq1 p hp
    _ = ∑ R ∈ (Finset.univ : Finset (Fin n)).powerset, subsetMass c R := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro R _
      have hmem : columnSpan W R ∈ allFlats W :=
        Finset.mem_image.mpr ⟨R, Finset.mem_univ _, rfl⟩
      simp [hmem]
    _ = 1 := subsetMass_sum c

private lemma sampling_sum {r n l : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (μ : Finset (Fin n) → ℝ)
    (hμ_nonneg : ∀ F, 0 ≤ μ F)
    (hμ_sum : ∑ F : Finset (Fin n), μ F = 1)
    (hμ_supp : ∀ F, 0 < μ F →
      F.card = l ∧ (W.submatrix id (fun x : F => x.1)).rank = l)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j ∧ p j < 1) :
    (∑ L ∈ allFlats W, samplingBase W q l L *
      ∏ j, (inclusionRatio W q p L j) ^ marginal μ j) ≤ 1 := by
  calc
    _ ≤ ∑ L ∈ allFlats W, samplingBase W q l L *
        ∑ T : Finset (Fin n), μ T * ∏ j ∈ T, inclusionRatio W q p L j := by
      apply Finset.sum_le_sum
      intro L _
      exact mul_le_mul_of_nonneg_left
        (marginal_prod_jensen μ hμ_nonneg hμ_sum _
          (inclusionRatio_pos W hq hq1 p hp L))
        (samplingBase_nonneg W hq hq1 l L)
    _ = ∑ T : Finset (Fin n), μ T *
        ∑ L ∈ allFlats W, samplingBase W q l L *
          ∏ j ∈ T, inclusionRatio W q p L j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intro L _
      ring
    _ ≤ ∑ T : Finset (Fin n), μ T := by
      apply Finset.sum_le_sum
      intro T _
      rcases (hμ_nonneg T).eq_or_lt with ht | ht
      · rw [← ht, zero_mul]
      · obtain ⟨hc, hr⟩ := hμ_supp T ht
        exact mul_le_of_le_one_right ht.le
          (conditional_flat_sum W T hc hr q hq hq1 p hp)
    _ = 1 := hμ_sum

private noncomputable def balancedFactor (a b B q C : ℝ) : ℝ :=
  if 0 < b then (B ^ (a / b) + (1 - q) * C ^ (1 / b) / q) ^ b
  else max (B ^ a) C

private lemma balancedFactor_nonneg (a b B q C : ℝ)
    (hB : 0 < B) (hq : 0 < q) (hq1 : q < 1) (hC : 0 < C) :
    0 ≤ balancedFactor a b B q C := by
  have h := sub_pos.mpr hq1
  unfold balancedFactor
  split_ifs
  · positivity
  · exact le_trans (Real.rpow_nonneg hB.le _) (le_max_left _ _)

private lemma balance_coordinate (a b B q C : ℝ)
    (hb : 0 ≤ b) (hB : 0 < B)
    (hq : 0 < q) (hq1 : q < 1) (hC : 0 < C) :
    ∃ p : ℝ, (0 < p ∧ p < 1) ∧
      B ^ a ≤ balancedFactor a b B q C * (1 - p) ^ b ∧
      C ≤ balancedFactor a b B q C * (p * q / (1 - q)) ^ b := by
  rcases hb.eq_or_lt with hb | hb
  · subst b
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · simp [balancedFactor]
    · simp [balancedFactor]
  let x := B ^ (a / b)
  let y := (1 - q) * C ^ (1 / b) / q
  have hx : 0 < x := Real.rpow_pos_of_pos hB _
  have hy : 0 < y := div_pos (mul_pos (sub_pos.mpr hq1)
    (Real.rpow_pos_of_pos hC _)) hq
  have hs : 0 < x + y := add_pos hx hy
  let p := y / (x + y)
  have hp : 0 < p := div_pos hy hs
  have hp1 : p < 1 := (div_lt_one hs).mpr (by linarith)
  have h1 : (x + y) * (1 - p) = x := by
    unfold p
    field_simp
    ring
  have h2 : (x + y) * (p * q / (1 - q)) = C ^ (1 / b) := by
    have hn : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
    calc
      _ = y * q / (1 - q) := by unfold p; field_simp
      _ = _ := by unfold y; field_simp
  have hxpow : x ^ b = B ^ a := by
    unfold x
    rw [← Real.rpow_mul hB.le, div_mul_cancel₀ _ hb.ne']
  have hcpow : (C ^ (1 / b)) ^ b = C := by
    rw [← Real.rpow_mul hC.le, div_mul_cancel₀ _ hb.ne', Real.rpow_one]
  have hf : balancedFactor a b B q C = (x + y) ^ b := if_pos hb
  refine ⟨p, ⟨hp, hp1⟩, ?_, ?_⟩
  · rw [hf, ← Real.mul_rpow hs.le (sub_pos.mpr hp1).le, h1, hxpow]
  · rw [hf, ← Real.mul_rpow hs.le
      (div_pos (mul_pos hp hq) (sub_pos.mpr hq1)).le, h2, hcpow]

private lemma flatWeight_estimate {r n t l : ℕ}
    (htr : t < r) (hl : l = r - t)
    (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ))
    (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1 / 3) :
    flatWeight W L ≤
      ((z ^ 2) ^ t)⁻¹ * samplingBase W (z ^ 2) l L *
        czConst z ^ (flatComp W L).card := by
  let m := (flatComp W L).card
  let d := Module.finrank ℝ L
  let k := r - d
  let q := z ^ 2
  have hd : d ≤ r := by
    simpa [d] using L.finrank_le
  have hdk : d + k = r := by unfold k; omega
  have hlt : l + t = r := by omega
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := by unfold q; nlinarith
  have hcz : (1 - q) * czConst z = (1 + z) ^ 2 / 2 := by
    have hn : 1 - z ≠ 0 := by linarith
    unfold q czConst
    field_simp
    ring
  have hratio : (q ^ t)⁻¹ * (q ^ d / q ^ l) = (q ^ k)⁻¹ := by
    have he : q ^ d * q ^ k = q ^ l * q ^ t := by
      rw [← pow_add, ← pow_add, hdk, hlt]
    field_simp
    nlinarith
  have hvm := Vmk_le_bound m k hz0 (by linarith : z ≤ 1)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (Vmk m k)) hvm 2
  change (Vmk m k : ℝ) ^ 2 / (2 : ℝ) ^ m ≤
    (q ^ t)⁻¹ * (q ^ d * (1 - q) ^ m / q ^ l) * czConst z ^ m
  calc
    _ ≤ ((z ^ k)⁻¹ * (1 + z) ^ m) ^ 2 / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right hsq (by positivity)
    _ = (q ^ k)⁻¹ * ((1 + z) ^ 2 / 2) ^ m := by
      unfold q
      rw [mul_pow, inv_pow, div_pow, ← pow_mul, ← pow_mul,
        ← pow_mul, ← pow_mul]
      rw [Nat.mul_comm k 2, Nat.mul_comm m 2]
      ring
    _ = _ := by
      rw [← hcz, mul_pow, ← hratio]
      ring

private lemma flat_coordinate_product {r n : ℕ}
    (W : Matrix (Fin r) (Fin n) ℝ)
    (L : Submodule ℝ (Fin r → ℝ))
    (a b B p : Fin n → ℝ) (q C : ℝ)
    (hB : ∀ j, 0 < B j) (hC : 0 < C)
    (hp : ∀ j, B j ^ a j ≤
      balancedFactor (a j) (b j) (B j) q C * (1 - p j) ^ b j ∧
      C ≤ balancedFactor (a j) (b j) (B j) q C *
        (p j * q / (1 - q)) ^ b j) :
    C ^ (flatComp W L).card * (∏ j ∈ flatCols W L, B j ^ a j) ≤
      (∏ j, balancedFactor (a j) (b j) (B j) q C) *
        ∏ j, (inclusionRatio W q p L j) ^ b j := by
  let F := fun j => if j ∈ flatCols W L then B j ^ a j else C
  have he : (∏ j, F j) =
      C ^ (flatComp W L).card * (∏ j ∈ flatCols W L, B j ^ a j) := by
    have he' (j : Fin n) :
        F j = (if j ∈ flatComp W L then C else 1) *
          (if j ∈ flatCols W L then B j ^ a j else 1) := by
      by_cases hj : col W j ∈ L <;> simp [F, flatCols, flatComp, hj]
    simp_rw [he']
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
    simp
  rw [← he, ← Finset.prod_mul_distrib]
  apply prod_le_of_nonneg_pointwise
  · intro j _
    unfold F
    split_ifs
    · exact Real.rpow_nonneg (hB j).le _
    · exact hC.le
  · intro j _
    unfold F inclusionRatio
    split_ifs
    · exact (hp j).1
    · exact (hp j).2

private lemma balancedFactor_product {n : ℕ}
    (a b B : Fin n → ℝ) (q C : ℝ) (hb : ∀ j, 0 ≤ b j) :
    (∏ j, balancedFactor (a j) (b j) (B j) q C) =
      (∏ j ∈ Finset.univ.filter (fun j => 0 < b j),
        (B j ^ (a j / b j) + (1 - q) * C ^ (1 / b j) / q) ^ b j) *
      (∏ j ∈ Finset.univ.filter (fun j => b j = 0), max (B j ^ a j) C) := by
  rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rcases (hb j).eq_or_lt with hj | hj
  · simp [balancedFactor, ← hj]
  · simp [balancedFactor, hj, hj.ne']

private lemma flat_sum_bound {r n t l : ℕ}
    (htr : t < r) (hl : l = r - t)
    (W : Matrix (Fin r) (Fin n) ℝ)
    (μ : Finset (Fin n) → ℝ)
    (hμ_nonneg : ∀ F, 0 ≤ μ F)
    (hμ_sum : ∑ F : Finset (Fin n), μ F = 1)
    (hμ_supp : ∀ F, 0 < μ F →
      F.card = l ∧ (W.submatrix id (fun x : F => x.1)).rank = l)
    (a B : Fin n → ℝ) (hB : ∀ j, 0 < B j)
    (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1 / 3) :
    let q := z ^ 2
    let C := czConst z
    let b := marginal μ
    (∑ L ∈ allFlats W, flatWeight W L * ∏ j ∈ flatCols W L, B j ^ a j) ≤
      (q ^ t)⁻¹ *
      (∏ j ∈ Finset.univ.filter (fun j => 0 < b j),
        (B j ^ (a j / b j) + (1 - q) * C ^ (1 / b j) / q) ^ b j) *
      (∏ j ∈ Finset.univ.filter (fun j => b j = 0), max (B j ^ a j) C) := by
  intro q C b
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := by unfold q; nlinarith
  have hC : 0 < C := cz_positive hz0 hz1
  have hb : ∀ j, 0 ≤ b j := marginal_nonneg μ hμ_nonneg
  choose p hp hbal using fun j =>
    balance_coordinate (a j) (b j) (B j) q C (hb j) (hB j) hq hq1 hC
  let H := ∏ j, balancedFactor (a j) (b j) (B j) q C
  have hH : 0 ≤ H := Finset.prod_nonneg fun j _ =>
    balancedFactor_nonneg _ _ _ _ _ (hB j) hq hq1 hC
  have hsum := sampling_sum W μ hμ_nonneg hμ_sum hμ_supp q hq hq1 p hp
  rw [mul_assoc, ← balancedFactor_product a b B q C hb]
  change _ ≤ (q ^ t)⁻¹ * H
  calc
    _ ≤ ∑ L ∈ allFlats W, ((q ^ t)⁻¹ * H) *
        (samplingBase W q l L * ∏ j, (inclusionRatio W q p L j) ^ b j) := by
      apply Finset.sum_le_sum
      intro L _
      let m := (flatComp W L).card
      let G := ∏ j ∈ flatCols W L, B j ^ a j
      let Z := ∏ j, (inclusionRatio W q p L j) ^ b j
      have hG : 0 ≤ G := Finset.prod_nonneg fun j _ =>
        Real.rpow_nonneg (hB j).le _
      have hbase := samplingBase_nonneg W hq hq1 l L
      have hw : flatWeight W L ≤ (q ^ t)⁻¹ * samplingBase W q l L * C ^ m :=
        flatWeight_estimate htr hl W L z hz0 hz1
      have hcoord : C ^ m * G ≤ H * Z :=
        flat_coordinate_product W L a b B p q C hB hC hbal
      change flatWeight W L * G ≤
        ((q ^ t)⁻¹ * H) * (samplingBase W q l L * Z)
      calc
        _ ≤ ((q ^ t)⁻¹ * samplingBase W q l L * C ^ m) * G :=
          mul_le_mul_of_nonneg_right hw hG
        _ = ((q ^ t)⁻¹ * samplingBase W q l L) * (C ^ m * G) := by ring
        _ ≤ ((q ^ t)⁻¹ * samplingBase W q l L) * (H * Z) :=
          mul_le_mul_of_nonneg_left hcoord
            (mul_nonneg (by positivity) hbase)
        _ = _ := by ring
    _ ≤ (q ^ t)⁻¹ * H := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) hH) hsum

/-- **Theorem 1.3, equation (1.4) (General basis-sampling anisotropic bound).** -/
theorem theorem_1_3_general_proof {r n t l : ℕ} (hr : 1 ≤ r) (hrn : r < n) (htr : t < r)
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
  intro V Q R q Cz a b
  have hl1 : 1 ≤ l := by omega
  have hV : V * Vᵀ = 1 := orthogonal_product W U hW hU
  have hB : ∀ j, 0 < B j := positive_B hl1 V hV θ hθ B hB_pos hB_zero
  have hI := illumination_flat_sum hr hrn hl1 W c hW hopen U hU θ γ hθ hγ
    B hB hB_pos
  have hS := flat_sum_bound htr hl W μ hμ_nonneg hμ_sum hμ_supp a B hB
    z hz0 hz1
  let A := ∏ j ∈ Finset.univ.filter (fun j => 0 < a j), θ j ^ (-(a j) / 2)
  let H := ∏ j ∈ Finset.univ.filter (fun j => 0 < b j),
    (B j ^ (a j / b j) + (1 - q) * Cz ^ (1 / b j) / q) ^ b j
  let Z := ∏ j ∈ Finset.univ.filter (fun j => b j = 0), max (B j ^ a j) Cz
  let E := Real.exp (nestedRoundingCost R γ / 2)
  let G := ∑ L ∈ allFlats W, flatWeight W L * ∏ j ∈ flatCols W L, B j ^ a j
  have hA : 0 ≤ A := Finset.prod_nonneg fun j _ =>
    Real.rpow_nonneg (hθ j).le _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  change (illuminationNumber (cubeSection W c) : ℝ) / (2 : ℝ) ^ n ≤
    E * Real.sqrt Q.det * A * G at hI
  change G ≤ (q ^ t)⁻¹ * H * Z at hS
  change (illuminationNumber (cubeSection W c) : ℝ) / (2 : ℝ) ^ n ≤
    E * (q ^ t)⁻¹ * Real.sqrt Q.det * A * H * Z
  refine hI.trans ((mul_le_mul_of_nonneg_left hS
    (mul_nonneg (mul_nonneg hE (Real.sqrt_nonneg _)) hA)).trans (le_of_eq ?_))
  ring

private lemma determinant_factor_identity (a θ B D : ℝ)
    (ha : 0 < a) (hθ : 0 < θ) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    θ ^ (-a / 2) * (B ^ (a / a) + D) ^ a =
      ((B + D) / Real.sqrt θ) ^ a := by
  rw [div_self ha.ne', Real.rpow_one,
    Real.div_rpow (add_nonneg hB hD) (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hθ.le]
  have he : -a / 2 = -(1 / 2 * a) := by ring
  rw [he, Real.rpow_neg hθ.le, mul_comm]
  exact (div_eq_mul_inv _ _).symm

private lemma determinant_product_identity {n : ℕ}
    (a θ B : Fin n → ℝ) (hθ : ∀ j, 0 < θ j)
    (hB : ∀ j, 0 < a j → 0 ≤ B j)
    (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1 / 3) :
    let q := z ^ 2
    let C := czConst z
    (∏ j ∈ Finset.univ.filter (fun j => 0 < a j), θ j ^ (-(a j) / 2)) *
      (∏ j ∈ Finset.univ.filter (fun j => 0 < a j),
        (B j ^ (a j / a j) + (1 - q) * C ^ (1 / a j) / q) ^ a j) *
      (∏ j ∈ Finset.univ.filter (fun j => a j = 0), max (B j ^ a j) C) =
      ∏ j ∈ Finset.univ.filter (fun j => 0 < a j),
        ((B j + (1 - q) * C ^ (1 / a j) / q) / Real.sqrt (θ j)) ^ a j := by
  intro q C
  have hq : 0 < q := by unfold q; positivity
  have hq1 : 0 < 1 - q := by unfold q; nlinarith
  have hC : 0 < C := cz_positive hz0 hz1
  have hC1 : C ≤ 1 := cz_le_one hz1
  have hzero :
      (∏ j ∈ Finset.univ.filter (fun j => a j = 0), max (B j ^ a j) C) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    rw [(Finset.mem_filter.mp hj).2, Real.rpow_zero, max_eq_left hC1]
  rw [hzero, mul_one, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have ha := (Finset.mem_filter.mp hj).2
  exact determinant_factor_identity _ _ _ _ ha (hθ j) (hB j ha)
    (div_nonneg (mul_nonneg hq1.le (Real.rpow_nonneg hC.le _)) hq.le)

/-- **Theorem 1.3, equation (1.5) (Determinantal basis-sampling specialization).** -/
theorem theorem_1_3_det_proof {r n t l : ℕ} (hr : 1 ≤ r) (hrn : r < n) (htr : t < r)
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
  intro V Q R
  have hV : V * Vᵀ = 1 := orthogonal_product W U hW hU
  let a := fun j => euclidNormSq (col V j)
  let q := z ^ 2
  let C := czConst z
  let A := ∏ j ∈ Finset.univ.filter (fun j => 0 < a j), θ j ^ (-(a j) / 2)
  let H := ∏ j ∈ Finset.univ.filter (fun j => 0 < a j),
    (B j ^ (a j / a j) + (1 - q) * C ^ (1 / a j) / q) ^ a j
  let Z := ∏ j ∈ Finset.univ.filter (fun j => a j = 0), max (B j ^ a j) C
  let E := Real.exp (nestedRoundingCost R γ / 2) * (q ^ t)⁻¹ * Real.sqrt Q.det
  have h := theorem_1_3_general_proof hr hrn htr hl W c hW hopen P U hU hUP
    θ γ hθ hγ z hz0 hz1 (detSamplingPMF V)
    (detSamplingPMF_nonneg V) (detSamplingPMF_sum V hV)
    (detSamplingPMF_support W U) B hB_pos hB_zero
  have hm : (fun j : Fin n =>
      ∑ F ∈ Finset.univ.filter (fun F : Finset (Fin n) => j ∈ F),
        detSamplingPMF V F) = a :=
    funext (detSamplingPMF_marginal V hV)
  dsimp only at h
  simp only [detSamplingPMF_marginal V hV] at h
  change (illuminationNumber (cubeSection W c) : ℝ) / (2 : ℝ) ^ n ≤
    E * A * H * Z at h
  have hB : ∀ j, 0 < a j → 0 ≤ B j := by
    intro j hj
    exact (gaussian_cos_nonneg _ _).trans (hB_pos j hj)
  have hprod := determinant_product_identity a θ B hθ hB z hz0 hz1
  change A * H * Z =
    ∏ j ∈ Finset.univ.filter (fun j => 0 < a j),
      ((B j + (1 - q) * C ^ (1 / a j) / q) / Real.sqrt (θ j)) ^ a j at hprod
  refine h.trans (le_of_eq ?_)
  change E * A * H * Z = E *
    ∏ j ∈ Finset.univ.filter (fun j => 0 < a j),
      ((B j + (1 - q) * C ^ (1 / a j) / q) / Real.sqrt (θ j)) ^ a j
  rw [← hprod]
  ring

end CubeSectionIllumination
