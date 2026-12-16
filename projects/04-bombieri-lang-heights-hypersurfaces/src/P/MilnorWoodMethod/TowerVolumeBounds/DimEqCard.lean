import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated
import P.MilnorWoodMethod.TowerVolumeBounds.IntegralIdentityIdentity

noncomputable section

open MeasureTheory Set Filter Topology

namespace Arithmetic.MilnorWood.Core.ZeroXCoeToEquivTheory
open Hyperbolic (Space detIdentity)

variable {Y : Type} [TopologicalSpace Y] {N : ℕ}

private def toFunIndicator (Ω₀ : Set Y) (e : Y → Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := Ω₀.indicator (f ∘ e)
  map_add' f g := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]
  map_smul' c f := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]

omit [TopologicalSpace Y] in
private lemma indicatorIdentity_29 (Ω₀ : Set Y) (e : Y → Y) (f : Y → ℂ) (y : Y) :
    toFunIndicator Ω₀ e f y = Ω₀.indicator (f ∘ e) y := rfl

private lemma compContinuousOnCompApply (V : SpaceMvPolynomialIsCoveringMapOnData Y N) {e : Y → Y} (hc : Continuous e)
    (hp : ∀ y, V.p (e y) = V.p y) (mvPowerSeriesPderiv : ∀ y ∈ V.Ω, e y ∈ V.Ω) {O : Set (Space N)} {σ : Space N → Y}
    (h : V.IsOpenDifferentiableOnCondition O σ) : V.IsOpenDifferentiableOnCondition O (e ∘ σ) :=
  ⟨h.1, hc.comp_continuousOn h.2.1, fun ξ hξ => ⟨mvPowerSeriesPderiv _ (h.2.2 ξ hξ).1, by
    simp only [Function.comp_apply, hp, (h.2.2 ξ hξ).2]⟩⟩

omit [TopologicalSpace Y] in
private lemma valueEqZero_1179 {s : Set Y} {A : Set (Y → ℂ)} (hA : ∀ f ∈ A, ∀ y ∉ s, f y = 0) :
    ∀ f ∈ Submodule.span ℂ A, ∀ y ∉ s, f y = 0 := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => intro y _; rfl
  | add x y _ _ hx hy => intro z hz; simp [hx z hz, hy z hz]
  | smul a x _ hx => intro z hz; simp [hx z hz]

section
variable (V : SpaceMvPolynomialIsCoveringMapOnData Y N) (Ω₀ : Set Y)

private lemma compContinuousOnCompApply_2 {e : Y → Y} (hc : Continuous e) (hp : ∀ y, V.p (e y) = V.p y)
    (mvPowerSeriesPderiv : ∀ y ∈ Ω₀, e y ∈ V.Ω) {f : Y → ℂ} (hf : V.OpensDifferentiableAtToMulData f) :
    (SpaceMvPolynomialIsCoveringMapOnData.mk Ω₀ V.p V.Δ).OpensDifferentiableAtToMulData (toFunIndicator Ω₀ e f) := by
  intro O σ hσ
  have hs : V.IsOpenDifferentiableOnCondition O (e ∘ σ) := ⟨hσ.1, hc.comp_continuousOn hσ.2.1, fun ξ hξ =>
    ⟨mvPowerSeriesPderiv _ (hσ.2.2 ξ hξ).1, by simp only [Function.comp_apply, hp]; exact (hσ.2.2 ξ hξ).2⟩⟩
  refine (hf O (e ∘ σ) hs).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, indicatorIdentity_29]
  rw [indicator_of_mem (hσ.2.2 ξ hξ).1]
  rfl

private lemma isOpenInducedIffIsOpen (hclImpl : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω)) {g : Y → ℂ}
    (hg : (SpaceMvPolynomialIsCoveringMapOnData.mk Ω₀ V.p V.Δ).OpensDifferentiableAtToMulData g) (hz : ∀ y ∉ Ω₀, g y = 0) : V.OpensDifferentiableAtToMulData g := by
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.mp hclImpl.isOpen
  obtain ⟨W', hW', hDFunLikeIdentity⟩ := isOpen_induced_iff.mp hclImpl.isClosed.isOpen_compl
  have maxInProof_2 : ∀ y ∈ V.Ω, y ∈ W → y ∈ Ω₀ := fun y hy hyWImpl => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W : Set V.Ω) := hyWImpl
    rw [hWe] at this
    exact this
  have hZeroX_2 : ∀ y ∈ V.Ω, y ∈ W' → y ∉ Ω₀ := fun y hy hyWImpl => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W' : Set V.Ω) := hyWImpl
    rw [hDFunLikeIdentity] at this
    exact this
  have subtypeRange : ∀ y ∈ V.Ω, y ∈ Ω₀ → y ∈ W := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω) := hy0
    rw [← hWe] at this
    exact this
  have hZeroX : ∀ y ∈ V.Ω, y ∉ Ω₀ → y ∈ W' := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω)ᶜ := hy0
    rw [← hDFunLikeIdentity] at this
    exact this
  intro O σ hσ ξ hξ
  obtain ⟨hO, cardInProof_127, hPowEqOne_2⟩ := hσ
  by_cases h0 : σ ξ ∈ Ω₀
  · have withBoundary_2 : IsOpen (O ∩ σ ⁻¹' W) := cardInProof_127.isOpen_inter_preimage hO hW
    have latticeInProof_19 : ξ ∈ O ∩ σ ⁻¹' W := ⟨hξ, subtypeRange _ (hPowEqOne_2 ξ hξ).1 h0⟩
    have hs : (SpaceMvPolynomialIsCoveringMapOnData.mk Ω₀ V.p V.Δ).IsOpenDifferentiableOnCondition (O ∩ σ ⁻¹' W) σ :=
      ⟨withBoundary_2, cardInProof_127.mono inter_subset_left, fun ζ hζ =>
        ⟨maxInProof_2 _ (hPowEqOne_2 ζ hζ.1).1 hζ.2, (hPowEqOne_2 ζ hζ.1).2⟩⟩
    exact ((hg _ σ hs ξ latticeInProof_19).differentiableAt (withBoundary_2.mem_nhds latticeInProof_19)).differentiableWithinAt
  · have withBoundary_3 : IsOpen (O ∩ σ ⁻¹' W') := cardInProof_127.isOpen_inter_preimage hO hW'
    have latticeInProof_20 : ξ ∈ O ∩ σ ⁻¹' W' := ⟨hξ, hZeroX _ (hPowEqOne_2 ξ hξ).1 h0⟩
    have logHeightLeFinrank : (g ∘ σ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
      Filter.mem_of_superset (withBoundary_3.mem_nhds latticeInProof_20) fun ζ hζ =>
        hz _ (hZeroX_2 _ (hPowEqOne_2 ζ hζ.1).1 hζ.2)
    exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq logHeightLeFinrank).differentiableWithinAt

end

theorem dimEqCard_2 (V : SpaceMvPolynomialIsCoveringMapOnData Y N) (Ω₀ : Set Y) {K : Type}
    [Fintype K] (E : K → Y ≃ₜ Y) (hp : ∀ k y, V.p (E k y) = V.p y) (mvPowerSeriesPderiv : ∀ k y, E k y ∈ V.Ω ↔ y ∈ V.Ω)
    (h0 : Ω₀ ⊆ V.Ω) (hclImpl : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω))
    (hdisj : ∀ k k' y y', y ∈ Ω₀ → y' ∈ Ω₀ → E k y = E k' y' → k = k')
    (hcov : ∀ y ∈ V.Ω, ∃ k, ∃ y₀ ∈ Ω₀, E k y₀ = y) (φ : Y → ℝ) (hφ : ∀ k y, φ (E k y) = φ y) :
    dim (V.isBoundedAtImInftyGtModularForm φ) = Fintype.card K * dim ((SpaceMvPolynomialIsCoveringMapOnData.mk Ω₀ V.p V.Δ).isBoundedAtImInftyGtModularForm φ) ∧
      dim (V.countableLeIntermediateField φ) = Fintype.card K * dim ((SpaceMvPolynomialIsCoveringMapOnData.mk Ω₀ V.p V.Δ).countableLeIntermediateField φ) := by
  set V₀ : SpaceMvPolynomialIsCoveringMapOnData Y N := SpaceMvPolynomialIsCoveringMapOnData.mk Ω₀ V.p V.Δ with locInl
  have hps : ∀ k y, V.p ((E k).symm y) = V.p y := fun k y => by
    simpa using (hp k ((E k).symm y)).symm
  have hIsOpenEqBy : ∀ k y, (E k).symm y ∈ V.Ω ↔ y ∈ V.Ω := fun k y => by
    simpa using (mvPowerSeriesPderiv k ((E k).symm y)).symm
  have hasCompactSupportInProof_6 : ∀ k y, φ ((E k).symm y) = φ y := fun k y => by
    simpa using (hφ k ((E k).symm y)).symm
  let T : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => toFunIndicator Ω₀ (E k)
  let X' : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => LinearMap.funLeft ℂ ℂ (E k).symm
  have hZeroX_6 : ∀ k g y, X' k g y = g ((E k).symm y) := fun _ _ _ => rfl
  have hZeroX_3 : ∀ k f, V.OpensDifferentiableAtToMulData f → V₀.OpensDifferentiableAtToMulData (T k f) := fun k f hf =>
    compContinuousOnCompApply_2 V Ω₀ (E k).continuous (hp k) (fun y hy => (mvPowerSeriesPderiv k y).2 (h0 hy)) hf
  have hZeroX_4 : ∀ k g, V₀.OpensDifferentiableAtToMulData g → (∀ y ∉ Ω₀, g y = 0) → V.OpensDifferentiableAtToMulData (X' k g) := fun k g hg hz O σ hσ =>
    isOpenInducedIffIsOpen V Ω₀ hclImpl hg hz O ((E k).symm ∘ σ)
      (compContinuousOnCompApply V (E k).symm.continuous (hps k) (fun y hy => (hIsOpenEqBy k y).2 hy) hσ)
  have hIndicatorOfNotMemIdentity : ∀ k f y, y ∉ Ω₀ → T k f y = 0 := fun k f y hy => indicator_of_notMem hy _
  have zeroX : ∀ k g, (∀ y ∉ Ω₀, g y = 0) → ∀ y ∉ V.Ω, X' k g y = 0 := fun k g hz y hy =>
    hz _ fun h => hy ((hIsOpenEqBy k y).1 (h0 h))
  have matrixGt_9 : ∀ k f y, y ∈ Ω₀ → T k f y = f (E k y) := fun k f y hy => indicator_of_mem hy _
  have hZeroX_5 : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ V.Ω, f y = 0) →
      ∀ f ∈ Submodule.span ℂ A, (∀ k, T k f = 0) → f = 0 := fun A hA f hf hT => by
    funext y
    by_cases hy : y ∈ V.Ω
    · obtain ⟨k, y₀, hy₀, rfl⟩ := hcov y hy
      have := congrFun (hT k) y₀
      rwa [matrixGt_9 k f y₀ hy₀] at this
    · exact valueEqZero_1179 hA f hf y hy
  have injectiveInProof_277 : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ Ω₀, f y = 0) →
      ∀ g : K → Y → ℂ, (∀ k, g k ∈ Submodule.span ℂ A) → ∑ k, X' k (g k) = 0 → ∀ k, g k = 0 := by
    intro A hA g hg hsum k
    funext y
    by_cases hy : y ∈ Ω₀
    · have := congrFun hsum (E k y)
      rw [Finset.sum_apply, Finset.sum_eq_single k] at this
      · simpa [hZeroX_6] using this
      · intro k' _ hk'
        rw [hZeroX_6]
        refine valueEqZero_1179 hA (g k') (hg k') _ fun hm => hk' ?_
        exact hdisj k' k _ y hm hy (by simp)
      · intro h; exact absurd (Finset.mem_univ k) h
    · exact valueEqZero_1179 hA (g k) (hg k) y hy
  refine ⟨SInfSmulOfNonnegLimsupEqTheory.dimEqCard _ _ T X' ?_ ?_ (hZeroX_5 _ fun f hf => hf.2.1) (injectiveInProof_277 _ fun f hf => hf.2.1),
    SInfSmulOfNonnegLimsupEqTheory.dimEqCard _ _ T X' ?_ ?_ (hZeroX_5 _ fun f hf => hf.2.1) (injectiveInProof_277 _ fun f hf => hf.2.1)⟩
  ·
    rintro k f ⟨hf, -, C, hC⟩
    refine ⟨hZeroX_3 k f hf, hIndicatorOfNotMemIdentity k f, C, fun y hy => ?_⟩
    have hy' : y ∈ Ω₀ := hy
    rw [matrixGt_9 k f y hy', ← hφ k y]
    exact hC _ ((mvPowerSeriesPderiv k y).2 (h0 hy'))
  ·
    rintro k g ⟨hg, hz, C, hC⟩
    refine ⟨hZeroX_4 k g hg hz, zeroX k g hz, max C 0, fun y hy => ?_⟩
    rw [hZeroX_6]
    by_cases hs : (E k).symm y ∈ Ω₀
    · calc ‖g ((E k).symm y)‖ ^ 2 ≤ C * Real.exp (φ ((E k).symm y)) := hC _ hs
        _ ≤ max C 0 * Real.exp (φ y) := by
          rw [hasCompactSupportInProof_6]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · rw [hz _ hs]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  ·
    rintro k f ⟨hf, -, hm⟩
    refine ⟨hZeroX_3 k f hf, hIndicatorOfNotMemIdentity k f, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V₀.detLogIff ξ) (fun x => ‖T k f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V.detLogIff ξ) (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_rhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ V₀.detLogIff ξ
    · have hy0 : y ∈ Ω₀ := hy.1
      have hE : (E k).toEquiv y ∈ V.detLogIff ξ :=
        ⟨(mvPowerSeriesPderiv k y).2 (h0 hy0), by simpa [hp] using hy.2⟩
      rw [indicator_of_mem hy, indicator_of_mem hE, matrixGt_9 k f y hy0]
      simp [hφ]
    · rw [indicator_of_notMem hy]; exact bot_le
  ·
    rintro k g ⟨hg, hz, hm⟩
    refine ⟨hZeroX_4 k g hg hz, zeroX k g hz, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V.detLogIff ξ) (fun x => ‖X' k g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V₀.detLogIff ξ) (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_lhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : (E k).toEquiv y ∈ V.detLogIff ξ
    · rw [indicator_of_mem hy]
      simp only [Homeomorph.coe_toEquiv, hZeroX_6, Homeomorph.symm_apply_apply]
      by_cases hy0 : y ∈ Ω₀
      · have hy' : y ∈ V₀.detLogIff ξ := ⟨hy0, by simpa [hp] using hy.2⟩
        rw [indicator_of_mem hy']
        simp [hφ]
      · simp [hz y hy0]
    · rw [indicator_of_notMem hy]; exact bot_le

end Arithmetic.MilnorWood.Core.ZeroXCoeToEquivTheory
