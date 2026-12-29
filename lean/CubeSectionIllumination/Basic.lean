-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSectionIllumination.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Shared Convexity, Polytope, Illumination, and Cube-Section Core

Provides the core geometric and analytical toolkit:
- Relative interior / boundary properties (`intrinsicFrontier_eq_sdiff`, step shortening,
  finite illuminating sets, `illuminationNumber_le_of_illuminates`),
- Affine invariance of `affineDim`, `intrinsicInterior`, `intrinsicFrontier`, `Illuminates`,
  `illuminationNumber`, and `IsParallelotope`,
- Vertex sufficiency for polytopes (`illuminates_of_convexHull`, `illuminationNumber_cubeSection_le_of_vertices`),
- Exact illumination number `2^d` for `signedCube d` and all parallelotopes,
- Cube-section geometry: when `cubeSection W c` is nonempty it is a convex compact polytope;
  when `(cubeSection W c ∩ openSignedCube n).Nonempty`, its `vectorSpan` is `ker W` and its
  `intrinsicInterior` is `cubeSection W c ∩ openSignedCube n`, and when also `W * Wᵀ = 1` its
  `affineDim` is `n - r`,
- Agreement theorems: `euclidNorm_eq_toLp_norm` and `stdGaussExpect_eq_gaussianReal`,
- Two compiled matrix witnesses: `witness_parallelotope_r1_n2` (`r = 1, n = 2`,
  `W = (1/√2, 1/√2)`, `W * Wᵀ = 1`, meeting `(-1, 1)^2`, `maxColNorm W = 1/√2`) and
  `witness_theorem_1_1_regime` (`r = 1, n = 16`, `W = (1/4, ..., 1/4)`, `W * Wᵀ = 1`,
  meeting `(-1, 1)^16`, `maxColNorm W ≤ 13/50`).
-/

open scoped BigOperators Matrix Classical

@[expose] public section

namespace CubeSectionIllumination

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem add_mem_affineSpan_of_mem_vectorSpan {K : Set E} {p v : E}
    (hp : p ∈ affineSpan ℝ K) (hv : v ∈ vectorSpan ℝ K) :
    p + v ∈ affineSpan ℝ K := by
  have hdir : v ∈ (affineSpan ℝ K).direction := by
    rwa [direction_affineSpan]
  have := AffineSubspace.vadd_mem_of_mem_direction hdir hp
  simpa [vadd_eq_add, add_comm] using this

theorem sub_mem_vectorSpan_of_mem_affineSpan {K : Set E} {x y : E}
    (hx : x ∈ affineSpan ℝ K) (hy : y ∈ affineSpan ℝ K) :
    x - y ∈ vectorSpan ℝ K := by
  simpa [vsub_eq_sub] using vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hx hy

/-- If `z ∈ intrinsicInterior ℝ K` and `v ∈ vectorSpan ℝ K`, then `z + t • v ∈ intrinsicInterior ℝ K`
for all sufficiently small `|t|`. -/
theorem exists_pos_forall_add_smul_mem_intrinsicInterior {K : Set E} {z v : E}
    (hz : z ∈ intrinsicInterior ℝ K) (hv : v ∈ vectorSpan ℝ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → z + t • v ∈ intrinsicInterior ℝ K := by
  rcases mem_intrinsicInterior.mp hz with ⟨⟨z', hz'_span⟩, hz'_int, rfl⟩
  let γ : ℝ → affineSpan ℝ K := fun t =>
    ⟨z' + t • v, add_mem_affineSpan_of_mem_vectorSpan hz'_span ((vectorSpan ℝ K).smul_mem t hv)⟩
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hγ0 : γ 0 ∈ interior ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := by
    convert hz'_int using 1
    ext; simp [γ]
  have hopen : IsOpen (γ ⁻¹' interior ((↑) ⁻¹' K : Set (affineSpan ℝ K))) :=
    isOpen_interior.preimage hγ_cont
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨δ, hδpos, hball⟩ := hopen 0 hγ0
  refine ⟨δ, hδpos, fun t ht => ?_⟩
  have ht' : dist t 0 < δ := by rwa [Real.dist_eq, sub_zero]
  exact mem_intrinsicInterior.mpr ⟨γ t, hball ht', rfl⟩

end Helpers

section BasicIntrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem intrinsicFrontier_eq_sdiff {K : Set E} (hK : IsClosed K) :
    intrinsicFrontier ℝ K = K \ intrinsicInterior ℝ K := by
  rw [← closure_sdiff_intrinsicInterior (𝕜 := ℝ) K, hK.closure_eq]

theorem illuminatesBy_of_mem_intrinsicFrontier {K : Set E} (hclosed : IsClosed K)
    {x v : E} (hx : x ∈ intrinsicFrontier ℝ K)
    {ε : ℝ} (hε : 0 < ε) (hmem : x + ε • v ∈ intrinsicInterior ℝ K) :
    IlluminatesBy K v x := by
  have hx_sdiff : x ∈ K \ intrinsicInterior ℝ K := intrinsicFrontier_eq_sdiff hclosed ▸ hx
  have hv_ne : v ≠ 0 := by
    intro h0; subst h0; rw [smul_zero, add_zero] at hmem; exact hx_sdiff.2 hmem
  have hx_span : x ∈ affineSpan ℝ K := subset_affineSpan ℝ K hx_sdiff.1
  have hmem_span : x + ε • v ∈ affineSpan ℝ K := subset_affineSpan ℝ K (intrinsicInterior_subset hmem)
  have hsub : ε • v ∈ vectorSpan ℝ K := by
    simpa using sub_mem_vectorSpan_of_mem_affineSpan hmem_span hx_span
  have hv_span : v ∈ vectorSpan ℝ K := by
    have := (vectorSpan ℝ K).smul_mem ε⁻¹ hsub
    rwa [smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at this
  exact ⟨hv_ne, hv_span, ε, hε, hmem⟩

theorem IsConvexBody.isClosed {K : Set E} (h : IsConvexBody K) : IsClosed K :=
  h.2.1.isClosed

theorem IsConvexBody.intrinsicInterior_nonempty {K : Set E} (h : IsConvexBody K) :
    (intrinsicInterior ℝ K).Nonempty :=
  Set.Nonempty.intrinsicInterior h.1 h.2.2

theorem IsConvexBody.intrinsicFrontier_nonempty {K : Set E} (h : IsConvexBody K)
    (hd : 1 ≤ affineDim K) : (intrinsicFrontier ℝ K).Nonempty := by
  obtain ⟨p, hp⟩ := h.intrinsicInterior_nonempty
  have hne_span : (vectorSpan ℝ K) ≠ ⊥ := by
    intro hbot
    have : affineDim K = 0 := by simp [affineDim, hbot]
    omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_span
  have hbdd : Bornology.IsBounded K := h.2.1.isBounded
  have hex : ∃ t : ℝ, 0 < t ∧ p + t • u ∉ K := by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall p
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    refine ⟨(|R| + 1) / ‖u‖, by positivity, fun hmem => ?_⟩
    have hle := mem_closedBall_iff_norm.mp (hR hmem)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (ne_of_gt hu_pos)] at hle
    linarith [le_abs_self R]
  obtain ⟨T, hTpos, hTout⟩ := hex
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ p + t • u ∈ K}
  have hSne : S.Nonempty := ⟨0, le_rfl, by simpa using intrinsicInterior_subset hp⟩
  have hSbdd : BddAbove S := by
    refine ⟨T, fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : p + T • u ∈ segment ℝ p (p + t • u) := by
      refine ⟨1 - T / t, T / t,
        sub_nonneg.mpr (le_of_lt ((div_lt_one (lt_trans hTpos hlt)).mpr hlt)),
        div_nonneg (le_of_lt hTpos) (le_of_lt (lt_trans hTpos hlt)), by ring, ?_⟩
      rw [smul_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt (lt_trans hTpos hlt))]
      module
    exact hTout (h.1.segment_subset (intrinsicInterior_subset hp) ht.2 hmem)
  let t₀ := sSup S
  have ht₀_mem : p + t₀ • u ∈ K := by
    have hclosed : IsClosed S :=
      isClosed_Ici.inter
        (h.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    exact (hclosed.csSup_mem hSne hSbdd).2
  have ht₀_not_int : p + t₀ • u ∉ intrinsicInterior ℝ K := by
    intro hint
    obtain ⟨δ, hδpos, hball⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hint hu_mem
    have hmem_δ : p + (t₀ + δ / 2) • u ∈ K := by
      have h1 : (p + t₀ • u) + (δ / 2) • u ∈ intrinsicInterior ℝ K :=
        hball (δ / 2) (by rw [abs_of_pos (half_pos hδpos)]; linarith)
      have heq : p + (t₀ + δ / 2) • u = (p + t₀ • u) + (δ / 2) • u := by module
      rw [heq]
      exact intrinsicInterior_subset h1
    have ht₀_nn : 0 ≤ t₀ := le_csSup hSbdd ⟨le_rfl, by simpa using intrinsicInterior_subset hp⟩
    have hle : t₀ + δ / 2 ≤ t₀ := le_csSup hSbdd ⟨by linarith, hmem_δ⟩
    linarith
  refine ⟨p + t₀ • u, ?_⟩
  rw [intrinsicFrontier_eq_sdiff h.isClosed]
  exact ⟨ht₀_mem, ht₀_not_int⟩

theorem IsConvexBody.exists_finset_illuminates {K : Set E} (h : IsConvexBody K) :
    ∃ V : Finset E, Illuminates K (V : Set E) := by
  obtain ⟨p, hp⟩ := h.intrinsicInterior_nonempty
  rcases mem_intrinsicInterior.mp hp with ⟨⟨p', hp'_span⟩, hp'_int, rfl⟩
  let F : Set (affineSpan ℝ K) := frontier ((↑) ⁻¹' K : Set (affineSpan ℝ K))
  have hKpre_comp : IsCompact ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := by
    have hsub : ((↑) : affineSpan ℝ K → E) '' ((↑) ⁻¹' K) = K := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨subset_affineSpan ℝ K hx, hx⟩⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (hsub.symm ▸ h.2.1)
  have hFsub : F ⊆ ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := fun x hx =>
    (h.isClosed.preimage continuous_subtype_val).frontier_subset hx
  have hFcomp : IsCompact F := hKpre_comp.of_isClosed_subset isClosed_frontier hFsub
  let shift (x : affineSpan ℝ K) : affineSpan ℝ K → affineSpan ℝ K := fun y =>
    ⟨(y : E) + ((p' : E) - (x : E)),
      add_mem_affineSpan_of_mem_vectorSpan y.2
        (sub_mem_vectorSpan_of_mem_affineSpan hp'_span x.2)⟩
  let U (x : affineSpan ℝ K) : Set (affineSpan ℝ K) :=
    shift x ⁻¹' interior ((↑) ⁻¹' K : Set (affineSpan ℝ K))
  have hUopen : ∀ x, IsOpen (U x) := fun x =>
    isOpen_interior.preimage
      (Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _)
  have hUcov : F ⊆ ⋃ x ∈ F, U x := by
    intro x hx
    refine Set.mem_biUnion hx ?_
    change shift x x ∈ interior ((↑) ⁻¹' K : Set (affineSpan ℝ K))
    convert hp'_int using 1
    ext; simp [shift]
  obtain ⟨t, _, htfin, htcov⟩ := hFcomp.elim_finite_subcover_image (fun x _ => hUopen x) hUcov
  refine ⟨htfin.toFinset.image (fun x : affineSpan ℝ K => (p' : E) - (x : E)), ?_⟩
  intro y hy
  rcases mem_intrinsicFrontier.mp hy with ⟨y', hy'F, rfl⟩
  have hy'U := htcov hy'F
  simp only [Set.mem_iUnion, exists_prop] at hy'U
  rcases hy'U with ⟨x, hxt, hy'_int⟩
  refine ⟨(p' : E) - (x : E),
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, htfin.mem_toFinset.mpr hxt, rfl⟩), ?_⟩
  refine illuminatesBy_of_mem_intrinsicFrontier h.isClosed hy zero_lt_one ?_
  rw [one_smul]
  exact mem_intrinsicInterior.mpr ⟨shift x y', hy'_int, rfl⟩

theorem illuminationNumber_le_of_illuminates {K : Set E} (hne : (intrinsicFrontier ℝ K).Nonempty)
    {V : Finset E} (hV : Illuminates K (V : Set E)) :
    illuminationNumber K ≤ V.card := by
  simp only [illuminationNumber, if_pos hne]
  exact Nat.sInf_le ⟨V, le_rfl, hV⟩

theorem exists_finset_illuminates_of_illuminationNumber {K : Set E} (h : IsConvexBody K)
    (hd : 1 ≤ affineDim K) :
    ∃ V : Finset E, V.card = illuminationNumber K ∧ Illuminates K (V : Set E) := by
  have hne := h.intrinsicFrontier_nonempty hd
  have hS : {n : ℕ | ∃ V : Finset E, V.card ≤ n ∧ Illuminates K (V : Set E)}.Nonempty := by
    obtain ⟨V, hV⟩ := h.exists_finset_illuminates
    exact ⟨V.card, V, le_rfl, hV⟩
  have hmem := Nat.sInf_mem hS
  simp only [Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨V, hVle, hVill⟩
  have hge : illuminationNumber K ≤ V.card := illuminationNumber_le_of_illuminates hne hVill
  have heq : illuminationNumber K =
      sInf {n : ℕ | ∃ V : Finset E, V.card ≤ n ∧ Illuminates K (V : Set E)} := by
    simp [illuminationNumber, if_pos hne]
  exact ⟨V, le_antisymm (heq ▸ hVle) hge, hVill⟩

theorem le_illuminationNumber_iff {K : Set E} (h : IsConvexBody K) (hd : 1 ≤ affineDim K)
    (n : ℕ) :
    n ≤ illuminationNumber K ↔ ∀ V : Finset E, Illuminates K (V : Set E) → n ≤ V.card := by
  constructor
  · intro hn V hV
    exact le_trans hn (illuminationNumber_le_of_illuminates (h.intrinsicFrontier_nonempty hd) hV)
  · intro hall
    obtain ⟨V, hVcard, hVill⟩ := exists_finset_illuminates_of_illuminationNumber h hd
    rw [← hVcard]
    exact hall V hVill

end BasicIntrinsic

section AffineInvariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

noncomputable def linearEquivVectorSpanOfInjOn {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) :
    vectorSpan ℝ K ≃ₗ[ℝ] vectorSpan ℝ (e '' K) := by
  have hdir : (vectorSpan ℝ K).map e.linear = vectorSpan ℝ (e '' K) := by
    rw [← AffineMap.map_vectorSpan]
  let f : vectorSpan ℝ K →ₗ[ℝ] vectorSpan ℝ (e '' K) :=
    e.linear.restrict (fun v hv => hdir ▸ Submodule.mem_map_of_mem hv)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    ext
    by_cases hK : K.Nonempty
    · obtain ⟨p, hp⟩ := hK
      have hp_span : p ∈ affineSpan ℝ K := subset_affineSpan ℝ K hp
      have h1 : p + v₁ ∈ affineSpan ℝ K := add_mem_affineSpan_of_mem_vectorSpan hp_span hv₁
      have h2 : p + v₂ ∈ affineSpan ℝ K := add_mem_affineSpan_of_mem_vectorSpan hp_span hv₂
      have hlin : e.linear v₁ = e.linear v₂ := congrArg Subtype.val heq
      have hev1 : e (p + v₁) = e p + e.linear v₁ := by
        simpa [vadd_eq_add, add_comm] using e.map_vadd p v₁
      have hev2 : e (p + v₂) = e p + e.linear v₂ := by
        simpa [vadd_eq_add, add_comm] using e.map_vadd p v₂
      exact add_left_cancel (hinj h1 h2 (by rw [hev1, hev2, hlin]))
    · rw [Set.not_nonempty_iff_eq_empty] at hK
      subst hK
      simp only [vectorSpan_empty, Submodule.mem_bot] at hv₁ hv₂
      exact hv₁.trans hv₂.symm
  · rintro ⟨w, hw⟩
    rw [← hdir] at hw
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩

theorem affineDim_image_of_injOn {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) :
    affineDim (e '' K) = affineDim K :=
  (linearEquivVectorSpanOfInjOn e hinj).finrank_eq.symm

private theorem homeomorph_affineSpan_of_injOn {K : Set E} (hK : K.Nonempty)
    (e : E →ᵃ[ℝ] F) (hinj : Set.InjOn e (affineSpan ℝ K)) :
    ∃ φ : affineSpan ℝ K ≃ₜ affineSpan ℝ (e '' K),
      ∀ x : affineSpan ℝ K, (φ x : F) = e (x : E) := by
  obtain ⟨p, hp⟩ := hK
  have hp_span : p ∈ affineSpan ℝ K := subset_affineSpan ℝ K hp
  have hep_span : e p ∈ affineSpan ℝ (e '' K) := subset_affineSpan ℝ (e '' K) ⟨p, hp, rfl⟩
  let L := (linearEquivVectorSpanOfInjOn e hinj).toContinuousLinearEquiv
  let toFun : affineSpan ℝ K → affineSpan ℝ (e '' K) := fun x =>
    ⟨e (x : E), by
      have hv : (x : E) - p ∈ vectorSpan ℝ K := sub_mem_vectorSpan_of_mem_affineSpan x.2 hp_span
      have hev : e (x : E) = e p + e.linear ((x : E) - p) := by
        have := e.map_vadd p ((x : E) - p)
        simp only [vadd_eq_add, sub_add_cancel] at this
        rw [this, add_comm]
      rw [hev]
      exact add_mem_affineSpan_of_mem_vectorSpan hep_span (L ⟨(x : E) - p, hv⟩).2⟩
  let invFun : affineSpan ℝ (e '' K) → affineSpan ℝ K := fun y =>
    ⟨p + (L.symm ⟨(y : F) - e p, sub_mem_vectorSpan_of_mem_affineSpan y.2 hep_span⟩ : E),
      add_mem_affineSpan_of_mem_vectorSpan hp_span
        (L.symm ⟨(y : F) - e p, sub_mem_vectorSpan_of_mem_affineSpan y.2 hep_span⟩).2⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x; ext; simp only [invFun, toFun]
    have hv : (x : E) - p ∈ vectorSpan ℝ K := sub_mem_vectorSpan_of_mem_affineSpan x.2 hp_span
    have hsub : e (x : E) - e p = (L ⟨(x : E) - p, hv⟩ : F) := by
      have := e.map_vadd p ((x : E) - p)
      simp only [vadd_eq_add, sub_add_cancel] at this
      rw [this, add_sub_cancel_right]; rfl
    have harg : (⟨e (x : E) - e p,
        sub_mem_vectorSpan_of_mem_affineSpan (toFun x).2 hep_span⟩ :
        vectorSpan ℝ (e '' K)) = L ⟨(x : E) - p, hv⟩ := Subtype.ext hsub
    rw [harg, L.symm_apply_apply]; simp
  have hright : Function.RightInverse invFun toFun := by
    intro y; ext; simp only [toFun, invFun]
    set v := L.symm ⟨(y : F) - e p, sub_mem_vectorSpan_of_mem_affineSpan y.2 hep_span⟩
    have h1 : e (p + (v : E)) = e p + e.linear (v : E) := by
      simpa [vadd_eq_add, add_comm] using e.map_vadd p (v : E)
    rw [h1]
    have h2 : e.linear (v : E) = (L v : F) := rfl
    rw [h2, L.apply_symm_apply]; simp
  have hcont_to : Continuous toFun :=
    Continuous.subtype_mk (e.continuous_of_finiteDimensional.comp continuous_subtype_val) _
  have hcont_inv : Continuous invFun := by
    refine Continuous.subtype_mk ?_ _
    have hsub_cont : Continuous (fun y : affineSpan ℝ (e '' K) =>
        (⟨(y : F) - e p, sub_mem_vectorSpan_of_mem_affineSpan y.2 hep_span⟩ :
          vectorSpan ℝ (e '' K))) :=
      Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _
    exact continuous_const.add (continuous_subtype_val.comp (L.symm.continuous.comp hsub_cont))
  exact ⟨⟨⟨toFun, invFun, hleft, hright⟩, hcont_to, hcont_inv⟩, fun _ => rfl⟩

theorem intrinsicInterior_image_of_injOn {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) :
    intrinsicInterior ℝ (e '' K) = e '' intrinsicInterior ℝ K := by
  by_cases hK : K.Nonempty
  · obtain ⟨φ, hφ⟩ := homeomorph_affineSpan_of_injOn hK e hinj
    have hpre : φ '' ((↑) ⁻¹' K : Set (affineSpan ℝ K)) =
        ((↑) ⁻¹' (e '' K) : Set (affineSpan ℝ (e '' K))) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [hφ x]; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, hxy⟩; refine ⟨⟨x, subset_affineSpan ℝ K hx⟩, hx, ?_⟩; ext; rw [hφ]; exact hxy
    ext y; simp only [mem_intrinsicInterior, Set.mem_image]
    constructor
    · rintro ⟨y', hy', rfl⟩
      rw [← hpre, ← φ.image_interior] at hy'
      rcases hy' with ⟨x', hx', rfl⟩
      exact ⟨x', ⟨x', hx', rfl⟩, (hφ x').symm⟩
    · rintro ⟨x, ⟨x', hx', rfl⟩, rfl⟩
      refine ⟨φ x', ?_, hφ x'⟩
      rw [← hpre, ← φ.image_interior]
      exact ⟨x', hx', rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hK; subst hK; simp

theorem intrinsicFrontier_image_of_injOn {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) :
    intrinsicFrontier ℝ (e '' K) = e '' intrinsicFrontier ℝ K := by
  by_cases hK : K.Nonempty
  · obtain ⟨φ, hφ⟩ := homeomorph_affineSpan_of_injOn hK e hinj
    have hpre : φ '' ((↑) ⁻¹' K : Set (affineSpan ℝ K)) =
        ((↑) ⁻¹' (e '' K) : Set (affineSpan ℝ (e '' K))) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [hφ x]; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, hxy⟩; refine ⟨⟨x, subset_affineSpan ℝ K hx⟩, hx, ?_⟩; ext; rw [hφ]; exact hxy
    ext y; simp only [mem_intrinsicFrontier, Set.mem_image]
    constructor
    · rintro ⟨y', hy', rfl⟩
      rw [← hpre, ← φ.image_frontier] at hy'
      rcases hy' with ⟨x', hx', rfl⟩
      exact ⟨x', ⟨x', hx', rfl⟩, (hφ x').symm⟩
    · rintro ⟨x, ⟨x', hx', rfl⟩, rfl⟩
      refine ⟨φ x', ?_, hφ x'⟩
      rw [← hpre, ← φ.image_frontier]
      exact ⟨x', hx', rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hK; subst hK; simp

theorem illuminatesBy_image_of_injOn_forward {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) {x v : E}
    (h : IlluminatesBy K v x) :
    IlluminatesBy (e '' K) (e.linear v) (e x) := by
  rcases h with ⟨hv_ne, hv_span, s, hs, hmem⟩
  let L := linearEquivVectorSpanOfInjOn e hinj
  have hLv : (L ⟨v, hv_span⟩ : F) = e.linear v := rfl
  refine ⟨?_, hLv ▸ (L ⟨v, hv_span⟩).2, s, hs, ?_⟩
  · intro h0
    have : L ⟨v, hv_span⟩ = 0 := Subtype.ext h0
    have hv0 : (⟨v, hv_span⟩ : vectorSpan ℝ K) = 0 := L.injective (by simpa using this)
    exact hv_ne (congrArg Subtype.val hv0)
  · rw [intrinsicInterior_image_of_injOn e hinj]
    refine ⟨x + s • v, hmem, ?_⟩
    have := e.map_vadd x (s • v)
    simp only [vadd_eq_add, map_smul] at this
    rw [add_comm, this, add_comm]

theorem illuminatesBy_image_of_injOn_backward {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) {x : E} {w : F}
    (hx : x ∈ affineSpan ℝ K) (h : IlluminatesBy (e '' K) w (e x)) :
    ∃ v ∈ vectorSpan ℝ K, e.linear v = w ∧ IlluminatesBy K v x := by
  rcases h with ⟨hw_ne, hw_span, s, hs, hmem⟩
  rw [intrinsicInterior_image_of_injOn e hinj] at hmem
  rcases hmem with ⟨z, hz, hez⟩
  have hz_span : z ∈ affineSpan ℝ K := subset_affineSpan ℝ K (intrinsicInterior_subset hz)
  have hzx : z - x ∈ vectorSpan ℝ K := sub_mem_vectorSpan_of_mem_affineSpan hz_span hx
  have hlin : e.linear (z - x) = e z - e x := by
    have := e.map_vadd x (z - x)
    simp only [vadd_eq_add, sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have hveq : e.linear (s⁻¹ • (z - x)) = w := by
    rw [map_smul, hlin, hez, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hs),
      one_smul]
  refine ⟨s⁻¹ • (z - x), (vectorSpan ℝ K).smul_mem _ hzx, hveq, ?_,
    (vectorSpan ℝ K).smul_mem _ hzx, s, hs, ?_⟩
  · intro h0; apply hw_ne; rw [← hveq, h0, map_zero]
  · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hs), one_smul, add_sub_cancel]; exact hz

theorem illuminationNumber_image_of_injOn {K : Set E} (e : E →ᵃ[ℝ] F)
    (hinj : Set.InjOn e (affineSpan ℝ K)) :
    illuminationNumber (e '' K) = illuminationNumber K := by
  have hfront : (intrinsicFrontier ℝ (e '' K)).Nonempty ↔ (intrinsicFrontier ℝ K).Nonempty := by
    rw [intrinsicFrontier_image_of_injOn e hinj, Set.image_nonempty]
  simp only [illuminationNumber]
  by_cases hne : (intrinsicFrontier ℝ K).Nonempty
  · rw [if_pos (hfront.mpr hne), if_pos hne]
    congr 1; ext n; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨W, hWcard, hWill⟩
      let L := linearEquivVectorSpanOfInjOn e hinj
      let lift : F → E := fun w =>
        if hw : w ∈ vectorSpan ℝ (e '' K) then (L.symm ⟨w, hw⟩ : E) else 0
      refine ⟨W.image lift, le_trans Finset.card_image_le hWcard, ?_⟩
      intro x hx
      have hx_span : x ∈ affineSpan ℝ K := by
        rcases mem_intrinsicFrontier.mp hx with ⟨x', _, rfl⟩; exact x'.2
      have hex : e x ∈ intrinsicFrontier ℝ (e '' K) := by
        rw [intrinsicFrontier_image_of_injOn e hinj]; exact ⟨x, hx, rfl⟩
      obtain ⟨w, hwW, hwx⟩ := hWill (e x) hex
      obtain ⟨v, hv_span, hv_eq, hv_ill⟩ :=
        illuminatesBy_image_of_injOn_backward e hinj hx_span hwx
      have hw_mem : w ∈ vectorSpan ℝ (e '' K) := by
        rw [← hv_eq]; exact (L ⟨v, hv_span⟩).2
      have hlift : lift w = v := by
        simp only [lift, dif_pos hw_mem]
        have : (⟨w, hw_mem⟩ : vectorSpan ℝ (e '' K)) = L ⟨v, hv_span⟩ := Subtype.ext hv_eq.symm
        rw [this, L.symm_apply_apply]
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, Finset.mem_coe.mp hwW, hlift⟩), hv_ill⟩
    · rintro ⟨V, hVcard, hVill⟩
      refine ⟨V.image e.linear, le_trans Finset.card_image_le hVcard, ?_⟩
      intro y hy
      rw [intrinsicFrontier_image_of_injOn e hinj] at hy
      rcases hy with ⟨x, hx, rfl⟩
      obtain ⟨v, hvV, hvx⟩ := hVill x hx
      exact ⟨e.linear v, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, Finset.mem_coe.mp hvV, rfl⟩),
        illuminatesBy_image_of_injOn_forward e hinj hvx⟩
  · rw [if_neg (mt hfront.mp hne), if_neg hne]

end AffineInvariance

section VerticesAndSignedCube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Vertex sufficiency: if `K` is closed and equals `convexHull ℝ S`, and every point of `S`
is illuminated by some direction in `V`, then `V` illuminates `K`. -/
theorem illuminates_of_convexHull {K S V : Set E} (hclosed : IsClosed K)
    (hK : K = convexHull ℝ S)
    (hV : ∀ x ∈ S, ∃ v ∈ V, IlluminatesBy K v x) :
    Illuminates K V := by
  have hconv : Convex ℝ K := hK ▸ convex_convexHull ℝ S
  intro x hx
  have hxK : x ∈ K := (intrinsicFrontier_eq_sdiff hclosed ▸ hx).1
  rw [hK, convexHull_eq] at hxK
  rcases hxK with ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩
  have hex : ∃ i ∈ t, 0 < w i := by
    by_contra hall; push Not at hall
    have : ∑ i ∈ t, w i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw0 i hi)
    linarith
  obtain ⟨i₀, hi₀t, hwi₀⟩ := hex
  obtain ⟨v, hvV, hv_ne, hv_span, s, hspos, hmem⟩ := hV (z i₀) (hzS i₀ hi₀t)
  refine ⟨v, hvV, hv_ne, hv_span, w i₀ * s, mul_pos hwi₀ hspos, ?_⟩
  rcases eq_or_lt_of_le (show w i₀ ≤ 1 from by
      have := Finset.single_le_sum (fun i hi => hw0 i hi) hi₀t; linarith) with hwi₀_one | hwi₀_lt
  · have hrest : ∀ i ∈ t, i ≠ i₀ → w i = 0 := by
      intro i hi hne; by_contra hne0
      have hpos : 0 < w i := lt_of_le_of_ne (hw0 i hi) (Ne.symm hne0)
      have hsum : w i₀ + w i ≤ ∑ j ∈ t, w j := by
        rw [← Finset.sum_pair hne.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (by intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj with rfl | rfl <;> assumption)
          (fun j hj _ => hw0 j hj)
      linarith
    have hEq : t.centerMass w z = z i₀ := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      rw [Finset.sum_eq_single i₀ (fun i hi hne => by simp [hrest i hi hne])
        (fun h => absurd hi₀t h), hwi₀_one, one_smul]
    rw [hEq, hwi₀_one, one_mul]; exact hmem
  · let w' : ι → ℝ := fun i => if i = i₀ then 0 else w i / (1 - w i₀)
    have hdenom : 0 < 1 - w i₀ := sub_pos.mpr hwi₀_lt
    have hw'0 : ∀ i ∈ t, 0 ≤ w' i := by
      intro i hi; by_cases h : i = i₀
      · simp [w', h]
      · simp only [w', if_neg h]; exact div_nonneg (hw0 i hi) (le_of_lt hdenom)
    have hw'1 : ∑ i ∈ t, w' i = 1 := by
      have h1 : ∑ i ∈ t, w' i = (∑ i ∈ t.erase i₀, w i) / (1 - w i₀) := by
        rw [← Finset.add_sum_erase _ _ hi₀t]; simp only [w', if_pos rfl, zero_add]
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (Finset.ne_of_mem_erase hi), div_eq_mul_inv]
      have h2 : ∑ i ∈ t.erase i₀, w i = 1 - w i₀ := by
        have := Finset.add_sum_erase t w hi₀t; linarith
      rw [h1, h2, div_self (ne_of_gt hdenom)]
    let y : E := t.centerMass w' z
    have hyK : y ∈ K := by rw [hK, convexHull_eq]; exact ⟨ι, t, w', z, hw'0, hw'1, hzS, rfl⟩
    have hseg : t.centerMass w z + (w i₀ * s) • v ∈ openSegment ℝ (z i₀ + s • v) y := by
      refine ⟨w i₀, 1 - w i₀, hwi₀, hdenom, by ring, ?_⟩
      dsimp only [y]
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.centerMass_eq_of_sum_1 _ _ hw'1,
        smul_add, smul_smul, add_assoc, add_comm ((w i₀ * s) • v), ← add_assoc]
      congr 1
      rw [← Finset.add_sum_erase t (fun i => w' i • z i) hi₀t]
      simp only [w', ↓reduceIte, zero_smul, zero_add]
      rw [Finset.smul_sum, ← Finset.add_sum_erase t (fun i => w i • z i) hi₀t]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne := Finset.ne_of_mem_erase hi
      simp only [w', hne, ↓reduceIte, smul_smul, mul_div_cancel₀ _ (ne_of_gt hdenom)]
    exact hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hmem (subset_intrinsicClosure hyK) hseg

theorem linear_strict_on_intrinsicInterior {K : Set E} {ℓ : E →ₗ[ℝ] ℝ} {x y z : E}
    (hx : x ∈ K) (hy : y ∈ K) (hlt : ℓ x < ℓ y)
    (hmin : ∀ w ∈ K, ℓ x ≤ ℓ w) (hmax : ∀ w ∈ K, ℓ w ≤ ℓ y)
    (hz : z ∈ intrinsicInterior ℝ K) :
    ℓ x < ℓ z ∧ ℓ z < ℓ y := by
  have hv_mem : y - x ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hy hx
  obtain ⟨δ, hδpos, hball⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hz hv_mem
  have hpos : z + (δ / 2) • (y - x) ∈ K :=
    intrinsicInterior_subset (hball (δ / 2) (by rw [abs_of_pos (half_pos hδpos)]; linarith))
  have hneg : z + (-(δ / 2)) • (y - x) ∈ K :=
    intrinsicInterior_subset (hball (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδpos)]; linarith))
  have h1 := hmin _ hneg; have h2 := hmax _ hpos
  simp only [map_add, map_smul, map_sub, smul_eq_mul] at h1 h2
  have hdiff : 0 < (δ / 2) * (ℓ y - ℓ x) := mul_pos (half_pos hδpos) (sub_pos.mpr hlt)
  constructor <;> linarith

theorem signedCube_eq_pi (d : ℕ) :
    signedCube d = Set.pi Set.univ (fun _ : Fin d => Set.Icc (-1 : ℝ) 1) := by
  ext x; simp only [signedCube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]

theorem isConvexBody_signedCube (d : ℕ) : IsConvexBody (signedCube d) := by
  rw [signedCube_eq_pi]
  exact ⟨convex_pi fun _ _ => convex_Icc (-1) 1, isCompact_univ_pi fun _ => isCompact_Icc,
    ⟨0, fun _ _ => ⟨by norm_num, by norm_num⟩⟩⟩

theorem affineSpan_signedCube (d : ℕ) : affineSpan ℝ (signedCube d) = ⊤ := by
  rw [eq_top_iff]; intro x _
  have h0 : (0 : Fin d → ℝ) ∈ signedCube d := fun _ => ⟨by norm_num, by norm_num⟩
  have hmem0 : (0 : Fin d → ℝ) ∈ affineSpan ℝ (signedCube d) := subset_affineSpan _ _ h0
  have hx_vec : x ∈ vectorSpan ℝ (signedCube d) := by
    have hbasis : ∀ i : Fin d, Pi.single i (1 : ℝ) ∈ vectorSpan ℝ (signedCube d) := by
      intro i
      have hi : Pi.single i (1 : ℝ) ∈ signedCube d := by
        intro j; by_cases hij : j = i
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      simpa using vsub_mem_vectorSpan ℝ hi h0
    have hx_eq : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbasis i)
  simpa using add_mem_affineSpan_of_mem_vectorSpan hmem0 hx_vec

theorem vectorSpan_signedCube (d : ℕ) : vectorSpan ℝ (signedCube d) = ⊤ := by
  rw [← direction_affineSpan, affineSpan_signedCube, AffineSubspace.direction_top]

theorem affineDim_signedCube (d : ℕ) : affineDim (signedCube d) = d := by
  rw [affineDim, vectorSpan_signedCube, finrank_top, Module.finrank_fin_fun]

theorem intrinsicInterior_eq_interior_of_top {K : Set E} (htop : affineSpan ℝ K = ⊤) :
    intrinsicInterior ℝ K = interior K := by
  let e : affineSpan ℝ K ≃ₜ E :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, htop.symm ▸ Set.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  have hpre : e '' ((↑) ⁻¹' K : Set (affineSpan ℝ K)) = K := by
    ext x
    exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, htop.symm ▸ Set.mem_univ x⟩, hx, rfl⟩⟩
  have him : e '' interior ((↑) ⁻¹' K : Set (affineSpan ℝ K)) = interior K := by
    rw [e.image_interior, hpre]
  exact him

theorem intrinsicInterior_signedCube (d : ℕ) :
    intrinsicInterior ℝ (signedCube d) = openSignedCube d := by
  rw [intrinsicInterior_eq_interior_of_top (affineSpan_signedCube d), signedCube_eq_pi,
    interior_pi_set Set.finite_univ]
  ext x; simp [openSignedCube, interior_Icc]

/-- Exact illumination number of `[-1, 1]^d` is `2^d`. -/
theorem illuminationNumber_signedCube (d : ℕ) : illuminationNumber (signedCube d) = 2 ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsing : signedCube 0 = {0} := by ext x; simp [signedCube, Subsingleton.elim x 0]
    rw [hsing, illuminationNumber]; simp [intrinsicFrontier_singleton]
  · have hbody := isConvexBody_signedCube d
    have hdim : 1 ≤ affineDim (signedCube d) := by rw [affineDim_signedCube]; exact hd
    let light : (Fin d → Bool) → (Fin d → ℝ) := fun v i => if v i then -1 else 1
    have hupper : illuminationNumber (signedCube d) ≤ 2 ^ d := by
      have hcard : (Finset.univ.image light).card ≤ 2 ^ d :=
        le_trans Finset.card_image_le (by simp)
      refine le_trans (illuminationNumber_le_of_illuminates (hbody.intrinsicFrontier_nonempty hdim) ?_) hcard
      intro x hx
      have hxK : x ∈ signedCube d := (intrinsicFrontier_eq_sdiff hbody.isClosed ▸ hx).1
      let v : Fin d → Bool := fun i => decide (0 ≤ x i)
      let m : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun i : Fin d => if 0 ≤ x i then 1 + x i else 1 - x i)
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]; intro i _
        by_cases h0 : 0 ≤ x i
        · simp only [if_pos h0]; linarith
        · simp only [if_neg h0]; linarith
      refine ⟨light v, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩), ?_⟩
      refine illuminatesBy_of_mem_intrinsicFrontier hbody.isClosed hx (half_pos hm_pos) ?_
      rw [intrinsicInterior_signedCube]
      intro i
      have hm_le : m ≤ if 0 ≤ x i then 1 + x i else 1 - x i :=
        Finset.inf'_le _ (Finset.mem_univ i)
      have hxi := hxK i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, light, v, Set.mem_Ioo]
      by_cases h0 : 0 ≤ x i
      · simp only [h0, decide_true, ↓reduceIte] at hm_le ⊢
        have hm1 : m ≤ 2 := by linarith [hxi.2]
        constructor <;> linarith [hxi.1, hxi.2]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hm_le ⊢
        constructor <;> linarith [hxi.1, hxi.2]
    have hlower : 2 ^ d ≤ illuminationNumber (signedCube d) := by
      let corner : (Fin d → Bool) → (Fin d → ℝ) := fun b i => if b i then 1 else -1
      have hcorner_inj : Function.Injective corner := by
        intro u v h; ext i; have hi := congrFun h i
        cases hu : u i <;> cases hv : v i <;> simp [corner, hu, hv] at hi ⊢ <;> norm_num at hi
      rw [le_illuminationNumber_iff hbody hdim]
      intro V hVill
      have hfront : ∀ b : Fin d → Bool, corner b ∈ intrinsicFrontier ℝ (signedCube d) := by
        intro b
        rw [intrinsicFrontier_eq_sdiff hbody.isClosed, intrinsicInterior_signedCube]
        refine ⟨fun i => by cases hb : b i <;> simp [corner, hb] <;> norm_num, fun hint => ?_⟩
        have h0 := hint ⟨0, hd⟩
        cases hb : b ⟨0, hd⟩ <;> simp [corner, hb] at h0
      choose f hfV hfill using fun b => hVill (corner b) (hfront b)
      have hinj : Function.Injective f := by
        intro b₁ b₂ hEq
        by_contra hne
        obtain ⟨i, hi⟩ : ∃ i, b₁ i ≠ b₂ i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        have hf1 := hfill b₁; have hf2 := hfill b₂
        rw [hEq] at hf1
        rcases hf1 with ⟨_, _, s₁, hs₁, hmem₁⟩
        rcases hf2 with ⟨_, _, s₂, hs₂, hmem₂⟩
        rw [intrinsicInterior_signedCube] at hmem₁ hmem₂
        have h1 := hmem₁ i; have h2 := hmem₂ i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at h1 h2
        cases hb₁ : b₁ i <;> cases hb₂ : b₂ i
        · exact hi (hb₁.trans hb₂.symm)
        · simp [corner, hb₁] at h1; simp [corner, hb₂] at h2; nlinarith
        · simp [corner, hb₁] at h1; simp [corner, hb₂] at h2; nlinarith
        · exact hi (hb₁.trans hb₂.symm)
      calc 2 ^ d = Fintype.card (Fin d → Bool) := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ V.card := Finset.card_le_card (fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
            exact Finset.mem_coe.mp (hfV b))
    exact le_antisymm hupper hlower

theorem illuminationNumber_of_isParallelotope {K : Set E} (h : IsParallelotope K) :
    illuminationNumber K = 2 ^ (affineDim K) := by
  rcases h with ⟨e, heinj, heim⟩
  rw [← heim, illuminationNumber_image_of_injOn e heinj.injOn,
    affineDim_image_of_injOn e heinj.injOn, affineDim_signedCube, illuminationNumber_signedCube]

end VerticesAndSignedCube

section CubeSectionGeometry

theorem isConvexBody_cubeSection {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hne : (cubeSection W c).Nonempty) :
    IsConvexBody (cubeSection W c) := by
  have hconv : Convex ℝ (cubeSection W c) := by
    change Convex ℝ (signedCube n ∩ {x | W *ᵥ x = c})
    refine (isConvexBody_signedCube n).1.inter ?_
    intro x hx y hy a b _ _ hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, hy, ← add_smul, hab, one_smul]
  have hclosed_aff : IsClosed {x : Fin n → ℝ | W *ᵥ x = c} :=
    isClosed_eq (Matrix.mulVecLin W).continuous_of_finiteDimensional continuous_const
  have hcomp : IsCompact (cubeSection W c) :=
    (isConvexBody_signedCube n).2.1.inter_right hclosed_aff
  exact ⟨hconv, hcomp, hne⟩

/-- When `K = cubeSection W c` meets `(-1, 1)^n`, its direction space `vectorSpan ℝ K` is
precisely `ker (W.mulVecLin)`. -/
theorem vectorSpan_cubeSection {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty) :
    vectorSpan ℝ (cubeSection W c) = LinearMap.ker W.mulVecLin := by
  obtain ⟨y₀, hy₀K, hy₀open⟩ := hopen
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    change W *ᵥ (x - y) = 0
    rw [Matrix.mulVec_sub, hx.2, hy.2, sub_self]
  · intro v hv
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · have hopen_nbhd : ∃ ε : ℝ, 0 < ε ∧ y₀ + ε • v ∈ signedCube n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
        · let m : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
            (fun j : Fin n => min (1 - y₀ j) (1 + y₀ j))
          have hm : 0 < m := by
            rw [Finset.lt_inf'_iff]; intro j _
            have hj := hy₀open j
            exact lt_min (by linarith [hj.2]) (by linarith [hj.1])
          let M : ℝ := (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
            (fun j : Fin n => |v j|)) + 1
          have hM : 0 < M := by
            have h0 : 0 ≤ |v ⟨0, hn⟩| := abs_nonneg _
            have hle := Finset.le_sup' (fun j : Fin n => |v j|) (Finset.mem_univ ⟨0, hn⟩)
            linarith
          refine ⟨m / M, div_pos hm hM, fun j => ?_⟩
          have hmj : m ≤ min (1 - y₀ j) (1 + y₀ j) := Finset.inf'_le _ (Finset.mem_univ j)
          have hMj : |v j| ≤ M := by
            have hle := Finset.le_sup' (fun j : Fin n => |v j|) (Finset.mem_univ j)
            linarith
          have habs : (m / M) * |v j| ≤ m := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hM]
            exact mul_le_mul_of_nonneg_left hMj hm.le
          have hbound : |(m / M) * v j| ≤ m := by
            rw [abs_mul, abs_of_pos (div_pos hm hM)]; exact habs
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
          have h1 := (abs_le.mp hbound).1; have h2 := (abs_le.mp hbound).2
          have hm1 : m ≤ 1 - y₀ j := le_trans hmj (min_le_left _ _)
          have hm2 : m ≤ 1 + y₀ j := le_trans hmj (min_le_right _ _)
          constructor <;> linarith
      obtain ⟨ε, hε, hmem⟩ := hopen_nbhd
      have hKmem : y₀ + ε • v ∈ cubeSection W c := by
        refine ⟨hmem, ?_⟩
        have hWv : W *ᵥ v = 0 := LinearMap.mem_ker.mp hv
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hy₀K.2, hWv, smul_zero, add_zero]
      have hsub : ε • v ∈ vectorSpan ℝ (cubeSection W c) := by
        simpa using vsub_mem_vectorSpan ℝ hKmem hy₀K
      have := (vectorSpan ℝ (cubeSection W c)).smul_mem ε⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at this

/-- When `W * Wᵀ = 1` and `cubeSection W c` meets `(-1, 1)^n`, its affine dimension is `n - r`. -/
theorem affineDim_cubeSection {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1) (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty) :
    affineDim (cubeSection W c) = n - r := by
  rw [affineDim, vectorSpan_cubeSection W c hopen]
  have hsurj : LinearMap.range W.mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro y _
    refine ⟨Wᵀ *ᵥ y, ?_⟩
    change W *ᵥ (Wᵀ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  have hrk := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
  omega

/-- The relative interior of `cubeSection W c` (when it meets `(-1, 1)^n`) is precisely
`cubeSection W c ∩ openSignedCube n`. -/
theorem intrinsicInterior_cubeSection {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty) :
    intrinsicInterior ℝ (cubeSection W c) = cubeSection W c ∩ openSignedCube n := by
  have hK := isConvexBody_cubeSection W c (hopen.mono Set.inter_subset_left)
  have hvec := vectorSpan_cubeSection W c hopen
  ext x
  constructor
  · intro hx
    refine ⟨intrinsicInterior_subset hx, fun j => ?_⟩
    obtain ⟨y₀, hy₀K, hy₀open⟩ := hopen
    have hxK := intrinsicInterior_subset hx
    have hv : x - y₀ ∈ vectorSpan ℝ (cubeSection W c) := vsub_mem_vectorSpan ℝ hxK hy₀K
    obtain ⟨δ, hδ, hball⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hx hv
    have hmem : x + (δ / 2) • (x - y₀) ∈ signedCube n :=
      (intrinsicInterior_subset (hball (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith))).1
    have hj := hmem j; have hyj := hy₀open j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Set.mem_Icc] at hj
    simp only [Set.mem_Ioo] at hyj ⊢
    constructor <;> nlinarith
  · rintro ⟨hxK, hxopen⟩
    have hx_span : x ∈ affineSpan ℝ (cubeSection W c) := subset_affineSpan ℝ _ hxK
    refine mem_intrinsicInterior.mpr ⟨⟨x, hx_span⟩, ?_, rfl⟩
    have hopen_set : IsOpen {z : affineSpan ℝ (cubeSection W c) | (z : Fin n → ℝ) ∈ openSignedCube n} := by
      have ho : IsOpen (openSignedCube n) := by
        have : openSignedCube n = Set.pi Set.univ (fun _ : Fin n => Set.Ioo (-1 : ℝ) 1) := by
          ext z; simp only [openSignedCube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
        rw [this]; exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
      exact ho.preimage continuous_subtypeVal
    refine mem_interior.mpr ⟨{z : affineSpan ℝ (cubeSection W c) | (z : Fin n → ℝ) ∈ openSignedCube n},
      ?_, hopen_set, hxopen⟩
    intro z hz
    have hzx : (z : Fin n → ℝ) - x ∈ vectorSpan ℝ (cubeSection W c) :=
      sub_mem_vectorSpan_of_mem_affineSpan z.2 hx_span
    rw [hvec, LinearMap.mem_ker] at hzx
    have hWz : W *ᵥ (z : Fin n → ℝ) = c := by
      have h1 : W *ᵥ (z : Fin n → ℝ) - W *ᵥ x = 0 := by
        rw [← Matrix.mulVec_sub]; exact hzx
      exact sub_eq_zero.mp (hxK.2 ▸ h1)
    exact ⟨fun j => Set.Ioo_subset_Icc_self (hz j), hWz⟩

/-- The set of extreme points (vertices) of `cubeSection W c` is finite, and `cubeSection W c`
equals the convex hull of its extreme points. -/
theorem finite_extremePoints_cubeSection {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ) :
    ((cubeSection W c).extremePoints ℝ).Finite := by
  let sig : (Fin n → ℝ) → (Fin n → Fin 3) := fun x j =>
    if x j = -1 then 0 else if x j = 1 then 1 else 2
  have hinj : Set.InjOn sig ((cubeSection W c).extremePoints ℝ) := by
    intro x hx y hy hsig
    by_contra hxy
    have hdiff : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have hWdiff : W *ᵥ (y - x) = 0 := by
      rw [Matrix.mulVec_sub, hy.1.2, hx.1.2, sub_self]
    -- On coordinates with `|x_j| = 1`, `y_j = x_j` because `sig x = sig y`.
    have hfrozen : ∀ j, x j = -1 ∨ x j = 1 → y j = x j := by
      intro j hj
      have hj_eq := congrFun hsig j
      simp only [sig] at hj_eq
      rcases hj with h | h
      · rw [if_pos h] at hj_eq
        split_ifs at hj_eq with h1 h2
        · linarith
        · norm_num at hj_eq
        · norm_num at hj_eq
      · have hne : x j ≠ -1 := by linarith
        rw [if_neg hne, if_pos h] at hj_eq
        split_ifs at hj_eq with h1 h2
        · norm_num at hj_eq
        · linarith
        · norm_num at hj_eq
    -- Find `ε > 0` such that `x ± ε • (y - x) ∈ cubeSection W c`.
    have hex : ∃ ε : ℝ, 0 < ε ∧ x + ε • (y - x) ∈ cubeSection W c ∧
        x - ε • (y - x) ∈ cubeSection W c := by
      let S : Finset (Fin n) := Finset.univ.filter (fun j => x j ≠ -1 ∧ x j ≠ 1)
      by_cases hS : S.Nonempty
      · let m : ℝ := S.inf' hS (fun j => min (1 - x j) (1 + x j))
        have hm : 0 < m := by
          rw [Finset.lt_inf'_iff]; intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          have hxj := hx.1.1 j
          exact lt_min (by linarith [lt_of_le_of_ne hxj.2 hj'.2])
            (by linarith [lt_of_le_of_ne hxj.1 (Ne.symm hj'.1)])
        let M : ℝ := S.sup' hS (fun j => |y j - x j|) + 1
        have hM : 0 < M := by
          obtain ⟨j₀, hj₀⟩ := hS
          have hle := Finset.le_sup' (fun j => |y j - x j|) hj₀
          linarith [abs_nonneg (y j₀ - x j₀)]
        refine ⟨m / M, div_pos hm hM, ⟨fun j => ?_, ?_⟩, ⟨fun j => ?_, ?_⟩⟩
        · by_cases hj : x j = -1 ∨ x j = 1
          · have hyx : y j - x j = 0 := sub_eq_zero.mpr (hfrozen j hj)
            simpa [Pi.add_apply, Pi.smul_apply, hyx] using hx.1.1 j
          · push Not at hj
            have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            have hmj := Finset.inf'_le (fun k => min (1 - x k) (1 + x k)) hjS
            have hMj : |y j - x j| ≤ M := by linarith [Finset.le_sup' (fun k => |y k - x k|) hjS]
            have hbd : |(m / M) * (y j - x j)| ≤ m := by
              rw [abs_mul, abs_of_pos (div_pos hm hM), div_mul_eq_mul_div, div_le_iff₀ hM]
              exact mul_le_mul_of_nonneg_left hMj hm.le
            have h1 := (abs_le.mp hbd).1; have h2 := (abs_le.mp hbd).2
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Set.mem_Icc]
            constructor <;> linarith [le_trans hmj (min_le_left _ _), le_trans hmj (min_le_right _ _)]
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.1.2, hWdiff, smul_zero, add_zero]
        · by_cases hj : x j = -1 ∨ x j = 1
          · have hyx : y j - x j = 0 := sub_eq_zero.mpr (hfrozen j hj)
            simpa [Pi.sub_apply, Pi.smul_apply, hyx] using hx.1.1 j
          · push Not at hj
            have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            have hmj := Finset.inf'_le (fun k => min (1 - x k) (1 + x k)) hjS
            have hMj : |y j - x j| ≤ M := by linarith [Finset.le_sup' (fun k => |y k - x k|) hjS]
            have hbd : |(m / M) * (y j - x j)| ≤ m := by
              rw [abs_mul, abs_of_pos (div_pos hm hM), div_mul_eq_mul_div, div_le_iff₀ hM]
              exact mul_le_mul_of_nonneg_left hMj hm.le
            have h1 := (abs_le.mp hbd).1; have h2 := (abs_le.mp hbd).2
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
            constructor <;> linarith [le_trans hmj (min_le_left _ _), le_trans hmj (min_le_right _ _)]
        · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx.1.2, hWdiff, smul_zero, sub_zero]
      · exfalso
        apply hxy; ext j
        have hj : x j = -1 ∨ x j = 1 := by
          by_contra hc; push Not at hc
          exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩⟩
        exact (hfrozen j hj).symm
    obtain ⟨ε, hε, hplus, hminus⟩ := hex
    have hseg : x ∈ openSegment ℝ (x + ε • (y - x)) (x - ε • (y - x)) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext j; simp; ring
    have heq := hx.2 hplus hminus hseg
    have h0 : ε • (y - x) = 0 := by
      have := congrArg (fun z => z - x) heq
      simpa using this
    rcases smul_eq_zero.mp h0 with hε0 | hd0
    · exact hε.ne' hε0
    · exact hdiff hd0
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

theorem cubeSection_eq_convexHull_extremePoints {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ)
    (c : Fin r → ℝ) (hne : (cubeSection W c).Nonempty) :
    cubeSection W c = convexHull ℝ ((cubeSection W c).extremePoints ℝ) := by
  have hbody := isConvexBody_cubeSection W c hne
  have hkm := closure_convexHull_extremePoints hbody.2.1 hbody.1
  have hclosed : IsClosed (convexHull ℝ ((cubeSection W c).extremePoints ℝ)) :=
    ((finite_extremePoints_cubeSection W c).isCompact_convexHull (𝕜 := ℝ)).isClosed
  rw [hclosed.closure_eq] at hkm
  exact hkm.symm

/-- Vertex sufficiency for `cubeSection W c`: assuming `1 ≤ r < n`, orthonormal rows
`W * Wᵀ = 1`, and `(cubeSection W c ∩ openSignedCube n).Nonempty`, if a finite set of
directions `V` illuminates every extreme point (vertex) of `K = cubeSection W c`, then
`I(K) ≤ V.card`. -/
theorem illuminationNumber_cubeSection_le_of_vertices {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    (W : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (hW : W * Wᵀ = 1) (hopen : (cubeSection W c ∩ openSignedCube n).Nonempty)
    {V : Finset (Fin n → ℝ)}
    (hV : ∀ x ∈ (cubeSection W c).extremePoints ℝ, ∃ v ∈ V, IlluminatesBy (cubeSection W c) v x) :
    illuminationNumber (cubeSection W c) ≤ V.card := by
  have hbody := isConvexBody_cubeSection W c (hopen.mono Set.inter_subset_left)
  have hdim : 1 ≤ affineDim (cubeSection W c) := by
    rw [affineDim_cubeSection W c hW hopen]; omega
  refine illuminationNumber_le_of_illuminates (hbody.intrinsicFrontier_nonempty hdim) ?_
  exact illuminates_of_convexHull hbody.isClosed
    (cubeSection_eq_convexHull_extremePoints W c (hopen.mono Set.inter_subset_left)) hV

end CubeSectionGeometry

section AgreementAndWitnesses

/-- Agreement of `euclidNorm` with the standard `EuclideanSpace ℝ (Fin m)` norm. -/
theorem euclidNorm_eq_toLp_norm {m : ℕ} (v : Fin m → ℝ) :
    euclidNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  rw [euclidNorm, euclidNormSq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Agreement of `stdGaussExpect` with integration against Mathlib's `gaussianReal 0 1`. -/
theorem stdGaussExpect_eq_gaussianReal (f : ℝ → ℝ) :
    stdGaussExpect f = ∫ x, f x ∂(ProbabilityTheory.gaussianReal 0 1) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  unfold stdGaussExpect ProbabilityTheory.gaussianPDFReal
  congr 1; ext x
  simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, one_div]

private lemma fold_max_le_of {α : Type*} (s : Finset α) (f : α → ℝ) (b M : ℝ)
    (hb : b ≤ M) (hf : ∀ a ∈ s, f a ≤ M) :
    s.fold max b f ≤ M := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma le_fold_max_of_mem {α : Type*} (s : Finset α) (f : α → ℝ) (b : ℝ) {a : α}
    (ha : a ∈ s) : f a ≤ s.fold max b f := by
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | insert x s hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

theorem euclidNorm_le_maxColNorm {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) (j : Fin n) :
    euclidNorm (col W j) ≤ maxColNorm W :=
  le_fold_max_of_mem Finset.univ (fun j => euclidNorm (col W j)) 0 (Finset.mem_univ j)

theorem maxColNorm_le_iff {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    maxColNorm W ≤ δ ↔ ∀ j : Fin n, euclidNorm (col W j) ≤ δ :=
  ⟨fun h j => le_trans (euclidNorm_le_maxColNorm W j) h,
   fun h => fold_max_le_of Finset.univ _ 0 δ hδ fun j _ => h j⟩

/-- Compiled non-vacuous witness: `W = (1/√2, 1/√2)` (`r = 1, n = 2`) satisfies `W Wᵀ = I_1`,
meets `(-1, 1)^2`, and has `maxColNorm W = 1/√2`. -/
theorem witness_parallelotope_r1_n2 :
    let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ => 1 / Real.sqrt 2
    W * Wᵀ = 1 ∧ (cubeSection W 0 ∩ openSignedCube 2).Nonempty ∧
      maxColNorm W = 1 / Real.sqrt 2 := by
  intro W
  refine ⟨?_, ⟨0, ⟨⟨fun _ => ⟨by norm_num, by norm_num⟩, by ext i; simp [Matrix.mulVec]⟩,
    fun _ => ⟨by norm_num, by norm_num⟩⟩⟩, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_two,
      W, Matrix.of_apply]
    field_simp
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have hcol : ∀ j : Fin 2, euclidNorm (col W j) = 1 / Real.sqrt 2 := by
      intro j
      unfold euclidNorm euclidNormSq col
      simp only [Fin.sum_univ_one, W, Matrix.of_apply, one_div, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [Real.sqrt_inv]
    apply le_antisymm
    · exact (maxColNorm_le_iff W (by positivity)).mpr fun j => (hcol j).le
    · rw [← hcol 0]; exact euclidNorm_le_maxColNorm W 0

/-- Compiled non-vacuous witness in the Theorem 1.1 regime: `r = 1, n = 16`,
`W = (1/4, ..., 1/4)` satisfies `W Wᵀ = I_1`, meets `(-1, 1)^16`, and has
`maxColNorm W = 1/4 ≤ 13/50`. -/
theorem witness_theorem_1_1_regime :
    let W : Matrix (Fin 1) (Fin 16) ℝ := Matrix.of fun _ _ => (1 / 4 : ℝ)
    W * Wᵀ = 1 ∧ (cubeSection W 0 ∩ openSignedCube 16).Nonempty ∧
      maxColNorm W ≤ 13 / 50 := by
  intro W
  refine ⟨?_, ⟨0, ⟨⟨fun _ => ⟨by norm_num, by norm_num⟩, by ext i; simp [Matrix.mulVec]⟩,
    fun _ => ⟨by norm_num, by norm_num⟩⟩⟩, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, W, Matrix.of_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · refine (maxColNorm_le_iff W (by norm_num)).mpr fun j => ?_
    unfold euclidNorm euclidNormSq col
    simp only [Fin.sum_univ_one, W, Matrix.of_apply]
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num

end AgreementAndWitnesses

end CubeSectionIllumination
