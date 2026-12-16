import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem signIdentityIffTop {L : Type} [Field L] (S : FintFieldAlgRedData L) {β : S.endInProof} (hβ : β ∈ S.rangeBound) (h : S.val (S.topInProof β).1 = 2) :
    S.signIdentity β ∈ S.rangeBound ∧ S.signIdentity β ≠ β ∧ ∀ γ ∈ S.rangeBound, γ.1 = (S.topInProof β).1 ↔ γ = S.topInProof β ∨ γ = S.topInProof (S.signIdentity β) := by
  have ex : ∃ β' ∈ S.rangeBound, β' ≠ β ∧ (S.topInProof β').1 = (S.topInProof β).1 := by
    obtain ⟨γ, h1, h2⟩ := Finset.exists_mem_ne (show 1 < S.val (S.topInProof β).1 by omega) (S.topInProof β)
    exact ⟨S.topInProof γ, S.topMemRangeBound.mpr (Finset.mem_filter.mp h1).1, fun e => h2 (by rw [← e, S.hTopIdentity]),
      by rw [S.hTopIdentity]; exact (Finset.mem_filter.mp h1).2⟩
  obtain ⟨f1, f2, f3Impl⟩ := ex.choose_spec
  rw [show ex.choose = S.signIdentity β from (dif_pos ex).symm] at f1 f2 f3Impl
  have e : ({S.topInProof β, S.topInProof (S.signIdentity β)} : Finset S.endInProof) = S.rangeBound.filter fun γ => γ.1 = (S.topInProof β).1 := by
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)) ?_
    · exact Finset.mem_filter.mpr ⟨S.topMemRangeBound.mpr hβ, rfl⟩
    · exact Finset.mem_filter.mpr ⟨S.topMemRangeBound.mpr f1, f3Impl⟩
    · rw [Finset.card_pair fun e => f2 (S.injectiveTop e).symm]
      exact h.le
  exact ⟨f1, f2, fun γ hγ => by simpa [hγ] using (Finset.ext_iff.mp e γ).symm⟩

theorem inrInjectiveTop : GroundRedConditionCondition_3 := by
  intro hC hA L _ S
  obtain ⟨a1, a2, a3, a4Impl⟩ := hA L S
  refine ⟨a1, a2, a3, fun β hβ h => ?_, fun hS β hβ => ?_, a4Impl, fun S' I => ?_⟩
  · obtain ⟨f1, f2, f3Impl⟩ := signIdentityIffTop S hβ h
    have tt := (f3Impl _ (S.topMemRangeBound.mpr f1)).mpr (.inr rfl)
    exact ⟨f1, f2, (S.injectiveTop ((((signIdentityIffTop S f1 (tt ▸ h)).2.2 _ (S.topMemRangeBound.mpr hβ)).mp
      tt.symm).resolve_left fun e => f2 (S.injectiveTop e).symm)).symm, f3Impl⟩
  · have n2Impl := S.topMemRangeBound.mpr hβ
    have h1 := hS.2 β hβ
    have h2 := (hS.1 β.1).1
    simp only [FintFieldAlgRedData.topIdentity, Finset.mem_filter, hβ, n2Impl, true_and]
    refine ⟨by omega, fun h => ?_⟩
    have d0 : S.d (S.topInProof β).1 = 0 := by
      have := (hS.1 (S.topInProof β).1).1
      omega
    have v2 : S.val (S.topInProof β).1 = 2 := by
      have := a1 (S.topInProof β).1
      rw [d0, (hS.1 _).2 d0] at this
      omega
    obtain ⟨f1, -, f3Impl⟩ := signIdentityIffTop S hβ v2
    have toNNRealSubmodule := S.topMemRangeBound.mpr f1
    exact ⟨v2, f1, S.hTopIdentity (S.signIdentity β) ▸ (hS.2 _ toNNRealSubmodule).mp ((f3Impl _ toNNRealSubmodule).mpr (.inr rfl) ▸ d0)⟩
  have bij : Function.Bijective I.colIdentity :=
    have tb := fun i => PlaceImpl.bijectivePlace ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩
    ⟨I.π.injective.sigma_map (β₂ := fun i => PlaceImpl L (S'.K i)) fun i => (tb i).1,
      I.π.surjective.sigma_map (β₂ := fun i => PlaceImpl L (S'.K i)) fun i => (tb i).2⟩
  refine ⟨bij, fun h => ?_⟩
  have nd : ∀ β, I.colIdentity β ∈ S'.rangeBound ↔ β ∈ S.rangeBound := fun β => by
    rw [S.rangeBoundIffOnePoint, S'.rangeBoundIffOnePoint, ← h, bij.1.ne_iff]
  refine ⟨nd, fun i => ?_⟩
  have g := (hC.genusCondition _ _ _ ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩).2
  have v : S'.val (I.π i) = S.val i := (Finset.card_bijective _ bij fun β => by
    rw [Finset.mem_filter, Finset.mem_filter, nd]
    exact and_congr_right' I.π.injective.eq_iff.symm).symm
  exact ⟨by rw [(hA L S').1, a1, g, v], v, g⟩

end Arithmetic.FunctionFieldCurves.LocalImpl
