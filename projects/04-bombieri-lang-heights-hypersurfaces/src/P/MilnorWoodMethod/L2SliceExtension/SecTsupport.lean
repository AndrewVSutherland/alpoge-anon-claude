import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)


namespace secInProof_2

open MeasureTheory Set Filter Topology
open Hyperbolic (Space fderivInProof_2 tendstoGtAtTop_3 ContDiffHasCompactSupportCondition)
open scoped ContDiff

theorem contDiffOnEqVolume (hk : SchemeBranchSmoothCurveIntegralData) (hw : SpaceIsOpenCondition_2) {n : ℕ} {B : Set (Space n)} {w g : Space n → ℂ}
    {v : Space n → Space n} (hB : IsOpen B) (hwk : LocallyIntegrableOnFderivCondition B w v) (hg : ContDiffOn ℝ ∞ g B)
    (hgvImpl : ∀ ξ ∈ B, evalLeUniv g ξ = v ξ) :
    ∃ f : Space n → ℂ, ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, evalLeUniv f ξ = v ξ) ∧
      w =ᵐ[volume.restrict B] f := by
  have hmBImpl : MeasurableSet B := hB.measurableSet
  have hgl : LocallyIntegrableOn g B volume := hg.continuousOn.locallyIntegrableOn hmBImpl
  have hzeroImpl : ∀ θ, ContDiffHasCompactSupportCondition B θ → ∀ j,
      ∫ y in B, (fun y => w y - g y) y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) = 0 := by
    intro θ hθ j
    obtain ⟨-, -, -, hdt, -, hSecondParts⟩ := hk.second.parts n B g θ (tendstoGtAtTop_3 j) hB hg hθ
    have hpg : ∫ y in B, g y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) = -∫ y in B, fderivInProof_2 g y (tendstoGtAtTop_3 j) * θ y := hSecondParts
    have hw1 : ∫ y in B, w y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) = -∫ y in B, v y j * θ y := hwk.2 θ hθ j
    have hK : IsCompact (tsupport fun z => fderivInProof_2 θ z (tendstoGtAtTop_3 j)) := hdt.2.1.isCompact
    have depInProof_135 := hdt.2.2
    have hc : ContinuousOn (fun z => fderivInProof_2 θ z (tendstoGtAtTop_3 j)) (tsupport fun z => fderivInProof_2 θ z (tendstoGtAtTop_3 j)) :=
      hdt.1.continuous.continuousOn
    have i1Impl : IntegrableOn (fun y => w y * fderivInProof_2 θ y (tendstoGtAtTop_3 j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => fderivInProof_2 θ z (tendstoGtAtTop_3 j)) ?_ hmBImpl ?_
      · exact ((hwk.1.mono_set depInProof_135).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have i2Impl : IntegrableOn (fun y => g y * fderivInProof_2 θ y (tendstoGtAtTop_3 j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => fderivInProof_2 θ z (tendstoGtAtTop_3 j)) ?_ hmBImpl ?_
      · exact ((hgl.mono_set depInProof_135).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have e1 : ∫ y in B, (fun y => w y - g y) y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) =
        (∫ y in B, w y * fderivInProof_2 θ y (tendstoGtAtTop_3 j)) - ∫ y in B, g y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) := by
      have := integral_sub i1Impl i2Impl
      simp only [sub_mul] at this ⊢
      exact this
    have e2 : ∫ y in B, fderivInProof_2 g y (tendstoGtAtTop_3 j) * θ y = ∫ y in B, v y j * θ y :=
      setIntegral_congr_fun hmBImpl fun ξ hξ => by
        show evalLeUniv g ξ j * θ ξ = v ξ j * θ ξ
        rw [hgvImpl ξ hξ]
    rw [e1, hw1, hpg, e2]
    ring
  obtain ⟨h, hh, hae⟩ := hw n B (fun y => w y - g y) hB (hwk.1.sub hgl) hzeroImpl
  have han := ((hk.differentiableAtGtTop n B hB).1 h hh).1
  have hContDiffOnIdentity : ContDiffOn ℝ ∞ h B := (han.contDiffOn hB.uniqueDiffOn).restrict_scalars ℝ
  refine ⟨fun y => g y + h y, hg.add hContDiffOnIdentity, fun ξ hξ => ?_, ?_⟩
  · have dg : DifferentiableAt ℝ g ξ := (hg.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have detIsHomogeneous : DifferentiableAt ℝ h ξ :=
      (hContDiffOnIdentity.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have h0 : evalLeUniv h ξ = 0 := (hk.first.differentiableAtGtTop n h ξ detIsHomogeneous).1 (han ξ hξ).differentiableAt
    funext j
    have := (hk.first.ring n g h ξ (tendstoGtAtTop_3 j) dg detIsHomogeneous).2.1
    show fderivInProof_2 (fun z => g z + h z) ξ (tendstoGtAtTop_3 j) = v ξ j
    rw [this, ← hgvImpl ξ hξ]
    show evalLeUniv g ξ j + evalLeUniv h ξ j = evalLeUniv g ξ j
    rw [h0]
    simp
  · filter_upwards [hae] with y hy
    show w y = g y + h y
    rw [← hy]
    ring

theorem secEqVolume (hk : GermMassFormDensityData) (hw : SpaceIsOpenCondition_2) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : MvPolynomialSubmoduleSubgroupData Y n) (hC : C.ValuationCondition) (u : Y → ℂ) (v : Y → Space n)
    (hvImpl : C.ValuationSubringMvPolynomial v) (hu : ∀ O σ, C.IsOpenDifferentiableOnCondition O σ → LocallyIntegrableOnFderivCondition O (u ∘ σ) (v ∘ σ)) (x : Y)
    (hx : x ∈ C.mvPolynomialEqAdjoin) :
    ∃ (B : Set (Space n)) (f : Space n → ℂ), C.IsOpenDifferentiableOnCondition B (C.sec x) ∧ C.p x ∈ B ∧
      ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, evalLeUniv f ξ = v (C.sec x ξ)) ∧
      (u ∘ C.sec x) =ᵐ[volume.restrict B] f := by
  obtain ⟨⟨O, hO, hxO⟩, -⟩ := hC.sec x hx
  obtain ⟨g, hg⟩ := hvImpl x hx
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hg
  have hB : C.IsOpenDifferentiableOnCondition (O ∩ U) (C.sec x) :=
    ⟨hO.1.inter hUo, inter_subset_left.trans hO.2.1, hO.2.2.1.mono inter_subset_left,
      fun ξ hξ => hO.2.2.2 ξ hξ.1⟩
  obtain ⟨f, hf1, hf2, hf3Impl⟩ := contDiffOnEqVolume hk.toSchemeBranchSmoothCurveIntegralData hw hB.1 (hu _ _ hB)
    (fun ξ hξ => (hU ξ hξ.2).1.contDiffWithinAt) (fun ξ hξ => (hU ξ hξ.2).2)
  exact ⟨O ∩ U, f, hB, ⟨hxO, hxU⟩, hf1, hf2, hf3Impl⟩

theorem rangeEqIdeal : LiftRegularCondition := by
  intro hk hw n Y _ _ C u v hC hvImpl hu
  have := hC.t2
  have := hC.second
  have := hC.borel
  have hG : C.RestrictIsOpenBaseSecData := hk.germ n Y C hC
  have hM : C.FiniteIsCompactBaseSecData := hk.mass n Y C hC
  choose! B f hB using secEqVolume hk hw C hC u v hvImpl hu
  set u' : Y → ℂ := fun y => f y (C.p y) with hu'
  have key : ∀ x ∈ C.mvPolynomialEqAdjoin, ∀ ξ ∈ B x, u' (C.sec x ξ) = f x ξ := by
    intro x hx ξ hξ
    obtain ⟨hS, -, hfc, -, hae⟩ := hB x hx
    have hpy : C.p (C.sec x ξ) = ξ := hS.2.2.2 ξ hξ
    have hy : C.sec x ξ ∈ C.mvPolynomialEqAdjoin := by
      show C.p (C.sec x ξ) ∈ C.base
      rw [hpy]
      exact hS.2.1 hξ
    obtain ⟨hS', hyBImpl, hContinuousEqHf, -, hVolumeMeasure⟩ := hB _ hy
    rw [hpy] at hyBImpl
    obtain ⟨T, hT, isOpenInProof_32, hMvPolynomialDistinct_4⟩ := eventually_nhds_iff.1 ((hG.fderivIdentity_2 _ _ hS).2 ξ hξ)
    have isOpenInProof_31 : IsOpen (T ∩ B x ∩ B (C.sec x ξ)) := (isOpenInProof_32.inter hS.1).inter hS'.1
    have hWx : T ∩ B x ∩ B (C.sec x ξ) ⊆ B x := inter_subset_left.trans inter_subset_right
    have h1 : f (C.sec x ξ) =ᵐ[volume.restrict (T ∩ B x ∩ B (C.sec x ξ))] f x := by
      have a1 := ae_restrict_of_ae_restrict_of_subset
        (s := T ∩ B x ∩ B (C.sec x ξ)) inter_subset_right hVolumeMeasure
      have a2 := ae_restrict_of_ae_restrict_of_subset hWx hae
      filter_upwards [a1, a2, ae_restrict_mem isOpenInProof_31.measurableSet] with z h1 h2 hz
      rw [← h1, ← h2]
      simp only [Function.comp_apply]
      rw [hT z hz.1.1]
    have := Measure.eqOn_open_of_ae_eq h1 isOpenInProof_31 (hContinuousEqHf.continuousOn.mono inter_subset_right)
      (hfc.continuousOn.mono hWx)
    show f (C.sec x ξ) (C.p (C.sec x ξ)) = f x ξ
    rw [hpy]
    exact this ⟨⟨hMvPolynomialDistinct_4, hξ⟩, hyBImpl⟩
  have hloc : ∀ x ∈ C.mvPolynomialEqAdjoin, u' ∘ C.sec x =ᶠ[𝓝 (C.p x)] f x := by
    intro x hx
    obtain ⟨hS, hxB, -⟩ := hB x hx
    filter_upwards [hS.1.mem_nhds hxB] with ξ hξ using key x hx ξ hξ
  refine ⟨u', ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨hS, hxB, hfc, -⟩ := hB x hx
    exact (hfc.contDiffAt (hS.1.mem_nhds hxB)).congr_of_eventuallyEq (hloc x hx)
  · obtain ⟨hS, hxB, -, hgr, -⟩ := hB x hx
    show evalLeUniv (u' ∘ C.sec x) (C.p x) = v x
    have e : evalLeUniv (u' ∘ C.sec x) (C.p x) = evalLeUniv (f x) (C.p x) := by
      funext j
      simp only [evalLeUniv, Hyperbolic.fderivInProof_2, (hloc x hx).fderiv_eq (𝕜 := ℝ)]
    rw [e, hgr _ hxB, hG.hSecEqX x hx]
  · have hSo : ∀ x ∈ C.mvPolynomialEqAdjoin, IsOpen (C.sec x '' B x) := fun x hx => (hG.fderivIdentity_2 _ _ (hB x hx).1).1
    obtain ⟨T, argumentInProof, isPreconnectedInProof_12, hTU⟩ :=
      TopologicalSpace.isOpen_biUnion_countable C.mvPolynomialEqAdjoin (fun x => C.sec x '' B x) hSo
    have hcov : C.mvPolynomialEqAdjoin ⊆ ⋃ x ∈ T, C.sec x '' B x := by
      rw [hTU]
      intro x hx
      exact mem_biUnion hx ⟨C.p x, (hB x hx).2.1, hG.hSecEqX x hx⟩
    have hmeas : MeasurableSet (⋃ x ∈ T, C.sec x '' B x) :=
      (isOpen_biUnion fun x hx => hSo x (argumentInProof hx)).measurableSet
    have h1 : ∀ᵐ y ∂C.μ.restrict (⋃ x ∈ T, C.sec x '' B x), u' y = u y := by
      rw [ae_restrict_biUnion_iff (fun x => C.sec x '' B x) isPreconnectedInProof_12]
      intro x hxTImpl
      have hx := argumentInProof hxTImpl
      obtain ⟨hS, -, -, -, hae⟩ := hB x hx
      rw [(hM.integralIdentity_13 _ _ hS).1 (fun y => u' y = u y)]
      filter_upwards [hae, ae_restrict_mem hS.1.measurableSet] with ξ h1 h2
      rw [key x hx ξ h2]
      exact h1.symm
    filter_upwards [hM.hXMembership, (ae_restrict_iff' hmeas).1 h1] with y hy h
    exact h (hcov hy)

end secInProof_2

theorem secInProof_2 : LiftRegularCondition := by
  exact secInProof_2.rangeEqIdeal

end Arithmetic.MilnorWood.L2Extension
