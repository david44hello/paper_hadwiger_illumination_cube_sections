-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSectionIllumination.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Lemma 4.1 (Cosine Moment Bounds) and Proposition 1.4 (Sufficient Inner-Ball Condition)
-/

open scoped BigOperators Matrix Classical Topology
open MeasureTheory Filter

@[expose] public section

namespace CubeSectionIllumination

private lemma cm_from_zero {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hd : ∀ t ∈ Set.Icc 0 x, ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
    f 0 ≤ f x := by
  have hf : DifferentiableOn ℝ f (Set.Icc 0 x) := by
    intro t ht
    obtain ⟨d, hd', _⟩ := hd t ht
    exact hd'.differentiableAt.differentiableWithinAt
  have hm : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hf.continuousOn
      (hf.mono interior_subset)
    intro t ht
    obtain ⟨d, hd', hnonneg⟩ := hd t (interior_subset ht)
    rw [hd'.deriv]
    exact hnonneg
  exact hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx

private lemma cm_sin_linear {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Real.pi / 2) :
    0 ≤ Real.sin x - x * Real.cos x := by
  have h := cm_from_zero (f := fun t => Real.sin t - t * Real.cos t) hx (by
    intro t ht
    refine ⟨_, (Real.hasDerivAt_sin t).sub
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)), ?_⟩
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1
      (by linarith [ht.2, Real.pi_pos])
    nlinarith [mul_nonneg ht.1 hs])
  simpa using h

private lemma cm_sin_cubic {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Real.pi / 2) :
    0 ≤ Real.sin x - (x + x ^ 3 / 3) * Real.cos x := by
  have h := cm_from_zero
    (f := fun t => Real.sin t - (t + t ^ 3 / 3) * Real.cos t) hx (by
      intro t ht
      have ht' := ht.2.trans hx'
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1
        (by linarith [Real.pi_pos])
      have h₁ := mul_nonneg ht.1 (cm_sin_linear ht.1 ht')
      have h₂ := mul_nonneg
        (show 0 ≤ t ^ 3 / 3 by have := ht.1; positivity) hs
      refine ⟨_, (Real.hasDerivAt_sin t).sub
        (((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 3).div_const 3)).mul
          (Real.hasDerivAt_cos t)), ?_⟩
      convert add_nonneg h₁ h₂ using 1 <;> norm_num <;> ring)
  simpa using h

private lemma cm_cos_local_nonneg {x : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2) / 2 - x ^ 4 / 12) := by
  have h := cm_from_zero
    (f := fun t => -(Real.cos t * Real.exp (t ^ 2 / 2 + t ^ 4 / 12))) hx (by
      intro t ht
      have h₁ := cm_sin_cubic ht.1 (ht.2.trans hx')
      have h₂ := mul_nonneg h₁
        (Real.exp_pos (t ^ 2 / 2 + t ^ 4 / 12)).le
      refine ⟨_, ((Real.hasDerivAt_cos t).mul
        ((((hasDerivAt_id' t).pow 2).div_const 2).add
          (((hasDerivAt_id' t).pow 4).div_const 12)).exp).neg, ?_⟩
      convert h₂ using 1 <;> norm_num <;> ring)
  have h' : Real.cos x * Real.exp (x ^ 2 / 2 + x ^ 4 / 12) ≤ 1 := by
    simpa using h
  rw [show -(x ^ 2) / 2 - x ^ 4 / 12 = -(x ^ 2 / 2 + x ^ 4 / 12) by ring,
    Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact h'

private lemma cm_cos_local {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    |Real.cos x| ≤ Real.exp (-(x ^ 2) / 2 - x ^ 4 / 12) := by
  have hc : Real.cos |x| = Real.cos x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  have hn : 0 ≤ Real.cos |x| :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [abs_nonneg x, Real.pi_pos], hx⟩
  have h4 : |x| ^ 4 = x ^ 4 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [← hc, abs_of_nonneg hn]
  simpa only [sq_abs, h4] using cm_cos_local_nonneg (abs_nonneg x) hx

private lemma cm_nearest (x : ℝ) :
    ∃ k : ℤ, |x - (k : ℝ) * Real.pi| ≤ Real.pi / 2 ∧
      |Real.cos x| = |Real.cos (x - (k : ℝ) * Real.pi)| := by
  let k : ℤ := ⌊x / Real.pi + 1 / 2⌋
  have hl : (k : ℝ) ≤ x / Real.pi + 1 / 2 := Int.floor_le _
  have hu : x / Real.pi + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hl' := (le_div_iff₀ Real.pi_pos).mp
    (show (k : ℝ) - 1 / 2 ≤ x / Real.pi by linarith)
  have hu' := (div_lt_iff₀ Real.pi_pos).mp
    (show x / Real.pi < (k : ℝ) + 1 / 2 by linarith)
  refine ⟨k, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have hp : Function.Periodic (fun t : ℝ => |Real.cos t|) Real.pi := by
    intro t
    simp [Real.cos_add_pi]
  simpa only [zsmul_eq_mul, sub_add_cancel] using
    (hp.zsmul k) (x - (k : ℝ) * Real.pi)

private lemma cm_cos_power {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∃ k : ℤ, |Real.cos x| ^ (1 / a) ≤
      Real.exp (-((x - (k : ℝ) * Real.pi) ^ 2) / (2 * a)) *
        Real.exp (-((x - (k : ℝ) * Real.pi) ^ 4) / (12 * a)) := by
  obtain ⟨k, hk, he⟩ := cm_nearest x
  refine ⟨k, ?_⟩
  rw [he]
  refine (Real.rpow_le_rpow (abs_nonneg _) (cm_cos_local hk)
    (by positivity : (0 : ℝ) ≤ 1 / a)).trans_eq ?_
  rw [← Real.exp_mul, ← Real.exp_add]
  congr 1
  field_simp
  <;> ring

private lemma cm_exp_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have h := cm_from_zero
    (f := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)) hu (by
      intro t ht
      refine ⟨_, (((hasDerivAt_id' t).const_sub 1).add
        (((hasDerivAt_id' t).pow 2).div_const 2)).sub
          (hasDerivAt_id' t).neg.exp, ?_⟩
      norm_num
      linarith [Real.add_one_le_exp (-t)])
  have h' : 0 ≤ 1 - u + u ^ 2 / 2 - Real.exp (-u) := by
    simpa using h
  exact sub_nonneg.mp h'

private noncomputable def cmBell (b x : ℝ) : ℝ :=
  Real.exp (-b * x ^ 2)

private noncomputable def cmRate (σ : ℝ) : ℝ :=
  (1 + σ ^ 2) / (2 * σ ^ 2)

private noncomputable def cmMass (σ : ℝ) : ℝ :=
  Real.sqrt (Real.pi / cmRate σ)

private noncomputable def cmFreq (a σ : ℝ) : ℝ :=
  Real.pi ^ 2 * σ ^ 2 / (2 * a * (1 + σ ^ 2))

private noncomputable def cmTerm (u : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-u * (k : ℝ) ^ 2)

private noncomputable def cmTail (u : ℝ) : ℝ :=
  ∑' n : ℕ, cmTerm u ((n + 1 : ℕ) : ℤ)

private noncomputable def cmPeak (a σ : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  cmTerm (cmFreq a σ) k *
    cmBell (cmRate σ)
      (x - σ * (k : ℝ) * Real.pi / (Real.sqrt a * (1 + σ ^ 2)))

private lemma cm_rate_pos {σ : ℝ} (hσ : 0 < σ) : 0 < cmRate σ := by
  unfold cmRate
  positivity

private lemma cm_mass_pos {σ : ℝ} (hσ : 0 < σ) : 0 < cmMass σ := by
  have hb := cm_rate_pos hσ
  unfold cmMass
  positivity

private lemma cm_freq_pos {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    0 < cmFreq a σ := by
  unfold cmFreq
  positivity

private lemma cm_bell_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (cmBell b) := by
  exact integrable_exp_neg_mul_sq hb

private lemma cm_bell_integral (σ : ℝ) :
    (∫ x : ℝ, cmBell (cmRate σ) x) = cmMass σ := by
  unfold cmBell cmMass
  exact integral_gaussian _

private lemma cm_mass_scale {σ : ℝ} (hσ : 0 < σ) :
    (1 / Real.sqrt (2 * Real.pi)) * cmMass σ =
      σ / Real.sqrt (1 + σ ^ 2) := by
  have hb := cm_rate_pos hσ
  have hm := cm_mass_pos hσ
  have he :
      ((1 / Real.sqrt (2 * Real.pi)) * cmMass σ) ^ 2 =
        (σ / Real.sqrt (1 + σ ^ 2)) ^ 2 := by
    unfold cmMass
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi),
      Real.sq_sqrt (by positivity : 0 ≤ Real.pi / cmRate σ),
      div_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + σ ^ 2)]
    unfold cmRate
    field_simp
    <;> ring
  exact le_antisymm (le_of_sq_le_sq he.le (by positivity))
    (le_of_sq_le_sq he.ge (by positivity))

private lemma cm_complete_square {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (x p : ℝ) :
    -(x ^ 2) / 2 + -((s * x / σ - p * Real.pi) ^ 2) / (2 * s ^ 2) =
      -(cmFreq (s ^ 2) σ) * p ^ 2 +
        -(cmRate σ) * (x - σ * p * Real.pi / (s * (1 + σ ^ 2))) ^ 2 := by
  unfold cmFreq cmRate
  field_simp
  <;> ring

private lemma cm_peak_eq {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (k : ℤ) (x : ℝ) :
    Real.exp (-(x ^ 2) / 2) *
      Real.exp (-((Real.sqrt a * x / σ - (k : ℝ) * Real.pi) ^ 2) / (2 * a)) =
        cmPeak a σ k x := by
  have h := cm_complete_square (Real.sqrt_pos.mpr ha) hσ x (k : ℝ)
  rw [Real.sq_sqrt ha.le] at h
  unfold cmPeak cmTerm cmBell
  rw [← Real.exp_add, ← Real.exp_add, h]

private lemma cm_peak_zero (a σ x : ℝ) :
    cmPeak a σ 0 x = cmBell (cmRate σ) x := by
  simp [cmPeak, cmTerm]

private lemma cm_peak_pos (a σ : ℝ) (k : ℤ) (x : ℝ) :
    0 < cmPeak a σ k x := by
  unfold cmPeak cmBell cmTerm
  positivity

private lemma cm_peak_integral (a σ : ℝ) (k : ℤ) :
    (∫ x : ℝ, cmPeak a σ k x) =
      cmMass σ * cmTerm (cmFreq a σ) k := by
  unfold cmPeak
  rw [integral_const_mul, integral_sub_right_eq_self, cm_bell_integral, mul_comm]

private lemma cm_peak_integrable (a : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℤ) :
    Integrable (cmPeak a σ k) := by
  by_contra h
  have hz := integral_undef h
  rw [cm_peak_integral] at hz
  exact (mul_pos (cm_mass_pos hσ) (Real.exp_pos _)).ne' hz

private lemma cm_tail_summable {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℕ => cmTerm u ((n + 1 : ℕ) : ℤ)) := by
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-u)).le
    (Real.exp_lt_one_iff.mpr (by linarith : -u < 0))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_ hg
  intro n
  unfold cmTerm
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have hn : 0 ≤ (n : ℝ) := by positivity
  have h : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hu.le]

private lemma cm_lattice_sum {u : ℝ} (hu : 0 < u) (M : ℝ) (F : ℤ → ℝ)
    (hF : ∀ k : ℤ, k ≠ 0 → F k = M * cmTerm u k) :
    HasSum F (F 0 + 2 * (M * cmTail u)) := by
  have ht : HasSum (fun n : ℕ => F ((n + 1 : ℕ) : ℤ)) (M * cmTail u) := by
    have he : (fun n : ℕ => F ((n + 1 : ℕ) : ℤ)) =
        (fun n : ℕ => M * cmTerm u ((n + 1 : ℕ) : ℤ)) := by
      funext n
      exact hF _ (by omega)
    rw [he]
    exact (cm_tail_summable hu).hasSum.mul_left M
  let P : ℤ → ℝ := fun k => if 0 ≤ k then F k else 0
  let N : ℤ → ℝ := fun k => if k < 0 then F k else 0
  have hp : HasSum P (F 0 + M * cmTail u) := by
    have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
    have hz : ∀ k : ℤ, k ∉ Set.range (fun n : ℕ => (n : ℤ)) → P k = 0 := by
      rintro (n | n) hk
      · exact (hk ⟨n, rfl⟩).elim
      · simp [P]
    apply (hi.hasSum_iff hz).mp
    have hs : Summable (fun n : ℕ => F (n : ℤ)) :=
      (summable_nat_add_iff 1).mp ht.summable
    have hh := hs.hasSum
    rw [hs.tsum_eq_zero_add, ht.tsum_eq] at hh
    simpa [Function.comp_def, P] using hh
  have hn : HasSum N (M * cmTail u) := by
    have hi : Function.Injective Int.negSucc := by
      intro i j hij
      cases hij
      rfl
    have hz : ∀ k : ℤ, k ∉ Set.range Int.negSucc → N k = 0 := by
      rintro (n | n) hk
      · simp [N]
      · exact (hk ⟨n, rfl⟩).elim
    apply (hi.hasSum_iff hz).mp
    have he : N ∘ Int.negSucc = (fun n : ℕ => F ((n + 1 : ℕ) : ℤ)) := by
      funext n
      have hk : Int.negSucc n < 0 := by omega
      have he' : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      change N (Int.negSucc n) = _
      rw [show N (Int.negSucc n) = F (Int.negSucc n) from if_pos hk,
        hF _ hk.ne, hF _ (by omega)]
      unfold cmTerm
      rw [he', Int.cast_neg, neg_sq]
    rw [he]
    exact ht
  convert hp.add hn using 1
  · funext k
    by_cases hk : 0 ≤ k
    · simp [P, N, hk, not_lt.mpr hk]
    · simp [P, N, hk, lt_of_not_ge hk]
  · ring

private lemma cm_theta_eq {u : ℝ} (hu : 0 < u) :
    thetaSum u = 1 + 2 * cmTail u := by
  have hs := (cm_lattice_sum hu 1 (cmTerm u) (by
    intro k hk
    simp)).tsum_eq
  change (∑' k : ℤ, cmTerm u k) = _
  rw [hs]
  simp [cmTerm]

private lemma cm_integral_majorant {f : ℝ → ℝ} {g : ℤ → ℝ → ℝ} {S : ℝ}
    (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ k x, 0 ≤ g k x)
    (hi : ∀ k, Integrable (g k))
    (hd : ∀ x, ∃ k, f x ≤ g k x)
    (hs : HasSum (fun k => ∫ x : ℝ, g k x) S) :
    (∫ x : ℝ, f x) ≤ S := by
  have hS : 0 ≤ S := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg (fun k => integral_nonneg (hg k))
  by_cases hfi : Integrable f
  · apply (ENNReal.ofReal_le_ofReal_iff hS).mp
    rw [ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf)]
    calc
      _ ≤ ∫⁻ x : ℝ, ∑' k : ℤ, ENNReal.ofReal (g k x) := by
        apply lintegral_mono
        intro x
        obtain ⟨k, hk⟩ := hd x
        have hle (G : ℤ → ENNReal) : G k ≤ ∑' j : ℤ, G j :=
          ENNReal.le_tsum k
        exact (ENNReal.ofReal_le_ofReal hk).trans
          (hle (fun j => ENNReal.ofReal (g j x)))
      _ = ∑' k : ℤ, ∫⁻ x : ℝ, ENNReal.ofReal (g k x) := by
        exact lintegral_tsum
          (fun k => (hi k).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ = ∑' k : ℤ, ENNReal.ofReal (∫ x : ℝ, g k x) := by
        apply tsum_congr
        intro k
        exact (ofReal_integral_eq_lintegral_ofReal (hi k)
          (Eventually.of_forall (hg k))).symm
      _ = ENNReal.ofReal S := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun k => integral_nonneg (hg k)) hs.summable, hs.tsum_eq]
  · rw [integral_undef hfi]
    exact hS

private noncomputable def cmMoment (b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n * cmBell b x

private lemma cm_pow_dom (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, |x| ^ n ≤ A * Real.exp (b * x ^ 2) := by
  induction n generalizing b with
  | zero =>
    refine ⟨1, by norm_num, fun x => ?_⟩
    rw [pow_zero, one_mul]
    exact Real.one_le_exp_iff.mpr (by positivity)
  | succ n ih =>
    let t := b / 2
    have ht : 0 < t := by unfold t; positivity
    obtain ⟨A, hA, h⟩ := ih ht
    refine ⟨A * (1 + 1 / t), by positivity, fun x => ?_⟩
    have he := Real.add_one_le_exp (t * x ^ 2)
    have he₁ : 1 ≤ Real.exp (t * x ^ 2) :=
      Real.one_le_exp_iff.mpr (by positivity)
    have he₂ : x ^ 2 ≤ 1 / t * Real.exp (t * x ^ 2) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ht]
      nlinarith
    have hlin : |x| ≤ (1 + 1 / t) * Real.exp (t * x ^ 2) := by
      rw [add_mul, one_mul]
      nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    rw [pow_succ]
    refine (mul_le_mul (h x) hlin (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [show b * x ^ 2 = t * x ^ 2 + t * x ^ 2 by unfold t; ring,
      Real.exp_add]
    ring

private lemma cm_moment_analytic {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (cmMoment b n) ∧
      Tendsto (cmMoment b n) atBot (𝓝 0) ∧
      Tendsto (cmMoment b n) atTop (𝓝 0) := by
  have hb' : 0 < b / 2 := by positivity
  obtain ⟨A, hA, h⟩ := cm_pow_dom n hb'
  have hbound : ∀ x : ℝ, ‖cmMoment b n x‖ ≤ A * cmBell (b / 2) x := by
    intro x
    unfold cmMoment cmBell
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right (h x) (Real.exp_pos (-b * x ^ 2)).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hi : Integrable (cmMoment b n) := by
    apply ((cm_bell_integrable hb').const_mul A).mono'
    · have hc : Continuous (cmMoment b n) := by
        unfold cmMoment cmBell
        fun_prop
      exact hc.aestronglyMeasurable
    · exact Eventually.of_forall hbound
  have hdecay (l : Filter ℝ) (hl : Tendsto (fun x : ℝ => x ^ 2) l atTop) :
      Tendsto (cmMoment b n) l (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ => -(b / 2) * x ^ 2) l atBot := by
      refine tendsto_atBot.2 (fun c => ?_)
      filter_upwards [hl.eventually (eventually_ge_atTop (-c / (b / 2)))] with x hx
      have h₁ := (div_le_iff₀ hb').mp hx
      nlinarith
    apply squeeze_zero_norm hbound
    simpa only [Function.comp_def, mul_zero, cmBell] using
      (Real.tendsto_exp_atBot.comp hneg).const_mul A
  have htop : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := by
    refine tendsto_atTop.2 (fun c => ?_)
    filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (1 : ℝ)] with x hc hx
    nlinarith
  have hbot : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
    simpa only [Function.comp_def, neg_sq] using htop.comp tendsto_neg_atBot_atTop
  exact ⟨hi, hdecay atBot hbot, hdecay atTop htop⟩

private lemma cm_moment_integrable {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (cmMoment b n) :=
  (cm_moment_analytic hb n).1

private lemma cm_moment_rec {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∫ x : ℝ, cmMoment b (n + 2) x) =
      ((n : ℝ) + 1) / (2 * b) * (∫ x : ℝ, cmMoment b n x) := by
  have hd : ∀ x : ℝ, HasDerivAt (cmMoment b (n + 1))
      (((n : ℝ) + 1) * cmMoment b n x - (2 * b) * cmMoment b (n + 2) x) x := by
    intro x
    unfold cmMoment cmBell
    convert ((hasDerivAt_id' x).pow (n + 1)).mul
      (((hasDerivAt_id' x).pow 2).const_mul (-b)).exp using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_add]
    norm_num
    <;> ring
  have hi₁ := (cm_moment_integrable hb n).const_mul ((n : ℝ) + 1)
  have hi₂ := (cm_moment_integrable hb (n + 2)).const_mul (2 * b)
  obtain ⟨_, hbot, htop⟩ := cm_moment_analytic hb (n + 1)
  have he := integral_of_hasDerivAt_of_tendsto hd (hi₁.sub hi₂) hbot htop
  rw [integral_sub hi₁ hi₂, integral_const_mul, integral_const_mul, sub_self] at he
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : 2 * b ≠ 0)]
  linarith

private noncomputable def cmCorrection (a σ x : ℝ) : ℝ :=
  cmBell (cmRate σ) x *
    (1 - a / (12 * σ ^ 4) * x ^ 4 + a ^ 2 / (288 * σ ^ 8) * x ^ 8)

private lemma cm_correction_bound {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (x : ℝ) :
    cmBell (cmRate σ) x * Real.exp (-(a * x ^ 4 / (12 * σ ^ 4))) ≤
      cmCorrection a σ x := by
  have hu : 0 ≤ a * x ^ 4 / (12 * σ ^ 4) := by positivity
  unfold cmCorrection
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (cm_exp_quadratic hu).trans_eq ?_
  ring

private lemma cm_correction_nonneg {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (x : ℝ) : 0 ≤ cmCorrection a σ x := by
  refine le_trans ?_ (cm_correction_bound ha hσ x)
  unfold cmBell
  positivity

private lemma cm_correction_eq (a σ : ℝ) :
    cmCorrection a σ = fun x =>
      cmMoment (cmRate σ) 0 x -
        (a / (12 * σ ^ 4)) * cmMoment (cmRate σ) 4 x +
        (a ^ 2 / (288 * σ ^ 8)) * cmMoment (cmRate σ) 8 x := by
  funext x
  unfold cmCorrection cmMoment
  ring

private lemma cm_correction_integrable (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (cmCorrection a σ) := by
  have hb := cm_rate_pos hσ
  rw [cm_correction_eq]
  exact ((cm_moment_integrable hb 0).sub
    ((cm_moment_integrable hb 4).const_mul (a / (12 * σ ^ 4)))).add
      ((cm_moment_integrable hb 8).const_mul (a ^ 2 / (288 * σ ^ 8)))

private lemma cm_correction_integral (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, cmCorrection a σ x) =
      cmMass σ *
        (1 - a / (4 * (1 + σ ^ 2) ^ 2) +
          105 * a ^ 2 / (288 * (1 + σ ^ 2) ^ 4)) := by
  have hb := cm_rate_pos hσ
  have hi₀ := cm_moment_integrable hb 0
  have hi₄ := (cm_moment_integrable hb 4).const_mul (a / (12 * σ ^ 4))
  have hi₈ := (cm_moment_integrable hb 8).const_mul (a ^ 2 / (288 * σ ^ 8))
  have h₀ : (∫ x : ℝ, cmMoment (cmRate σ) 0 x) = cmMass σ := by
    simpa only [cmMoment, pow_zero, one_mul] using cm_bell_integral σ
  have h₂ := cm_moment_rec hb 0
  have h₄ := cm_moment_rec hb 2
  have h₆ := cm_moment_rec hb 4
  have h₈ := cm_moment_rec hb 6
  norm_num at h₂ h₄ h₆ h₈
  have hi₀₄ : Integrable (fun x : ℝ =>
      cmMoment (cmRate σ) 0 x -
        (a / (12 * σ ^ 4)) * cmMoment (cmRate σ) 4 x) :=
    hi₀.sub hi₄
  simp only [cm_correction_eq, integral_add hi₀₄ hi₈,
    integral_sub hi₀ hi₄, integral_const_mul]
  rw [h₈, h₆, h₄, h₂, h₀]
  unfold cmRate
  field_simp
  <;> ring

private lemma cm_cos_estimate {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (Z : ℝ → ℝ) (B : ℝ)
    (hZ : ∀ x, 0 ≤ Z x) (hZi : Integrable Z)
    (hZv : (∫ x : ℝ, Z x) = cmMass σ * B)
    (hZd : ∀ x : ℝ, cmBell (cmRate σ) x *
      Real.exp (-(a * x ^ 4 / (12 * σ ^ 4))) ≤ Z x) :
    stdGaussExpect (fun g => |Real.cos (Real.sqrt a * g / σ)| ^ (1 / a)) ≤
      (σ / Real.sqrt (1 + σ ^ 2)) * (B + 2 * cmTail (cmFreq a σ)) := by
  let f : ℝ → ℝ := fun x =>
    Real.exp (-(x ^ 2) / 2) * |Real.cos (Real.sqrt a * x / σ)| ^ (1 / a)
  let g : ℤ → ℝ → ℝ := fun k => if k = 0 then Z else cmPeak a σ k
  have hf : ∀ x, 0 ≤ f x := by
    intro x
    unfold f
    positivity
  have hg : ∀ k x, 0 ≤ g k x := by
    intro k x
    by_cases hk : k = 0
    · simpa [g, hk] using hZ x
    · simpa [g, hk] using (cm_peak_pos a σ k x).le
  have hi : ∀ k, Integrable (g k) := by
    intro k
    by_cases hk : k = 0
    · simpa [g, hk] using hZi
    · simpa [g, hk] using cm_peak_integrable a hσ k
  have hd : ∀ x, ∃ k, f x ≤ g k x := by
    intro x
    obtain ⟨k, hk⟩ := cm_cos_power ha (Real.sqrt a * x / σ)
    refine ⟨k, ?_⟩
    have h := mul_le_mul_of_nonneg_left hk (Real.exp_pos (-(x ^ 2) / 2)).le
    rw [← mul_assoc, cm_peak_eq ha hσ k x] at h
    refine h.trans ?_
    by_cases hk₀ : k = 0
    · subst k
      rw [cm_peak_zero]
      simp only [Int.cast_zero, zero_mul, sub_zero, g, if_true]
      have he : -((Real.sqrt a * x / σ) ^ 4) / (12 * a) =
          -(a * x ^ 4 / (12 * σ ^ 4)) := by
        have h4 : Real.sqrt a ^ 4 = a ^ 2 := by
          rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt ha.le]
        rw [div_pow, mul_pow, h4]
        field_simp
        <;> ring
      rw [he]
      exact hZd x
    · have he : Real.exp
          (-((Real.sqrt a * x / σ - (k : ℝ) * Real.pi) ^ 4) / (12 * a)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
          (by positivity)
      simp only [g, if_neg hk₀]
      exact mul_le_of_le_one_right (cm_peak_pos a σ k x).le he
  have hs := cm_lattice_sum (cm_freq_pos ha hσ) (cmMass σ)
    (fun k => ∫ x : ℝ, g k x) (by
      intro k hk
      simpa only [g, if_neg hk] using cm_peak_integral a σ k)
  have hzero : (∫ x : ℝ, g 0 x) = cmMass σ * B := by
    simpa [g] using hZv
  rw [hzero] at hs
  have hmain := cm_integral_majorant hf hg hi hd hs
  calc
    stdGaussExpect (fun x => |Real.cos (Real.sqrt a * x / σ)| ^ (1 / a)) =
        (1 / Real.sqrt (2 * Real.pi)) * (∫ x : ℝ, f x) := by
          rw [← integral_const_mul]
          unfold stdGaussExpect f
          apply integral_congr_ae
          filter_upwards with x
          exact mul_assoc _ _ _
    _ ≤ (1 / Real.sqrt (2 * Real.pi)) *
        (cmMass σ * B + 2 * (cmMass σ * cmTail (cmFreq a σ))) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (σ / Real.sqrt (1 + σ ^ 2)) * (B + 2 * cmTail (cmFreq a σ)) := by
          rw [← cm_mass_scale hσ]
          ring

/-- **Lemma 4.1, equation (4.3) (Quadratic cosine moment bound).** -/
theorem lem_cos_quad {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    stdGaussExpect (fun g => |Real.cos (Real.sqrt a * g / σ)| ^ (1 / a)) ≤
      (σ / Real.sqrt (1 + σ ^ 2)) *
        thetaSum (Real.pi ^ 2 * σ ^ 2 / (2 * a * (1 + σ ^ 2))) := by
  change _ ≤ (σ / Real.sqrt (1 + σ ^ 2)) * thetaSum (cmFreq a σ)
  rw [cm_theta_eq (cm_freq_pos ha hσ)]
  apply cm_cos_estimate ha hσ (cmBell (cmRate σ)) 1
  · intro x
    exact (Real.exp_pos _).le
  · exact cm_bell_integrable (cm_rate_pos hσ)
  · rw [cm_bell_integral, mul_one]
  · intro x
    apply mul_le_of_le_one_right (Real.exp_pos _).le
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

/-- **Lemma 4.1, equation (4.4) (Quartic-corrected cosine moment bound).** -/
theorem lem_cos_quartic {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    stdGaussExpect (fun g => |Real.cos (Real.sqrt a * g / σ)| ^ (1 / a)) ≤
      (σ / Real.sqrt (1 + σ ^ 2)) *
        (1 - a / (4 * (1 + σ ^ 2) ^ 2) + 105 * a ^ 2 / (288 * (1 + σ ^ 2) ^ 4) +
          2 * ∑' k : ℕ, Real.exp (-(Real.pi ^ 2 * σ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) /
            (2 * a * (1 + σ ^ 2)))) := by
  have he : cmTail (cmFreq a σ) =
      ∑' k : ℕ, Real.exp (-(Real.pi ^ 2 * σ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) /
        (2 * a * (1 + σ ^ 2))) := by
    unfold cmTail
    apply tsum_congr
    intro k
    unfold cmTerm cmFreq
    rw [Int.cast_natCast]
    congr 1
    ring
  rw [← he]
  exact cm_cos_estimate ha hσ (cmCorrection a σ)
    (1 - a / (4 * (1 + σ ^ 2) ^ 2) + 105 * a ^ 2 / (288 * (1 + σ ^ 2) ^ 4))
    (cm_correction_nonneg ha hσ) (cm_correction_integrable a hσ)
    (cm_correction_integral a hσ) (cm_correction_bound ha hσ)

private lemma cm_dot_le {r : ℕ} (v w : Fin r → ℝ) :
    |dotProduct v w| ≤ euclidNorm v * euclidNorm w := by
  have hv : 0 ≤ euclidNormSq v := by
    unfold euclidNormSq
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hw : 0 ≤ euclidNormSq w := by
    unfold euclidNormSq
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (by unfold euclidNorm; positivity)
  rw [sq_abs, mul_pow]
  unfold euclidNorm
  rw [Real.sq_sqrt hv, Real.sq_sqrt hw]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w

private lemma cm_euclid_triangle {r : ℕ} (y c : Fin r → ℝ) :
    euclidNorm y ≤ euclidNorm c + euclidNorm (y - c) := by
  simp only [euclidNorm_eq_toLp_norm]
  calc
    _ = ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Fin r)) +
        WithLp.toLp 2 (y - c)‖ := by
          congr 1
          ext i
          change y i = c i + (y i - c i)
          ring
    _ ≤ _ := norm_add_le _ _

private lemma cm_euclid_continuous (r : ℕ) :
    Continuous (fun y : Fin r → ℝ => euclidNorm y) := by
  unfold euclidNorm euclidNormSq
  fun_prop

/-- **Proposition 1.4 (Sufficient ball condition).**
Whenever `W Wᵀ = 1` (`1 ≤ r < n`) and `‖c‖ + √r δ < 1 / δ` (where `δ = maxColNorm W`),
the closed Euclidean ball of radius `√r δ` around `c` lies inside `interior (zonotope W)`. -/
theorem proposition_1_4_sufficient_proof {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1)
    (hsuff : euclidNorm c + Real.sqrt (r : ℝ) * maxColNorm W < 1 / maxColNorm W) :
    euclidClosedBall c (Real.sqrt (r : ℝ) * maxColNorm W) ⊆ interior (zonotope W) := by
  have hδ₀ : 0 ≤ maxColNorm W := by
    let j : Fin n := ⟨0, by omega⟩
    exact (Real.sqrt_nonneg _).trans (euclidNorm_le_maxColNorm W j)
  have hδ : 0 < maxColNorm W := by
    rcases hδ₀.eq_or_lt with he | he
    · rw [← he, mul_zero, add_zero, div_zero] at hsuff
      exact False.elim ((not_lt_of_ge (Real.sqrt_nonneg _)) hsuff)
    · exact he
  let U := {y : Fin r → ℝ | euclidNorm y < 1 / maxColNorm W}
  have hopen : IsOpen U := by
    exact isOpen_lt (cm_euclid_continuous r) continuous_const
  have hsub : U ⊆ zonotope W := by
    intro y hy
    change euclidNorm y < 1 / maxColNorm W at hy
    refine ⟨Wᵀ *ᵥ y, ?_, ?_⟩
    · intro j
      change -1 ≤ (Wᵀ *ᵥ y) j ∧ (Wᵀ *ᵥ y) j ≤ 1
      apply abs_le.mp
      change |dotProduct (col W j) y| ≤ 1
      calc
        _ ≤ euclidNorm (col W j) * euclidNorm y := cm_dot_le _ _
        _ ≤ maxColNorm W * euclidNorm y :=
          mul_le_mul_of_nonneg_right (euclidNorm_le_maxColNorm W j)
            (Real.sqrt_nonneg _)
        _ ≤ maxColNorm W * (1 / maxColNorm W) :=
          mul_le_mul_of_nonneg_left hy.le hδ₀
        _ = 1 := by field_simp
    · change W *ᵥ (Wᵀ *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  have hint : U ⊆ interior (zonotope W) := interior_maximal hsub hopen
  intro y hy
  apply hint
  change euclidNorm (y - c) ≤ Real.sqrt (r : ℝ) * maxColNorm W at hy
  change euclidNorm y < 1 / maxColNorm W
  exact lt_of_le_of_lt
    ((cm_euclid_triangle y c).trans (add_le_add_right hy (euclidNorm c))) hsuff

end CubeSectionIllumination
