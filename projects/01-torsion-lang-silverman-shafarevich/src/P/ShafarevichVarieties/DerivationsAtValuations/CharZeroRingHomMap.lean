import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.AevalEquivFieldAevalEquiv

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties

theorem charZeroRingHomMap : CramerGeneratesSolutionsGlobalData → IsAlgClosedDerivationCondition := by
  intro o k E _ _ _ _ _ p τ δ hb
  have _i : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨L, _, _, _, _, j, top, ht⟩ := UniformBounds.StopLinTheory.intermediateFieldEqTrdeg hb.basis ℂ
  have algebraicIndependentElim := UniformBounds.StopLinTheory.evalBoundInProof_3 j hb.basis top ht
  obtain ⟨δ', hδ⟩ := (o.smoothHypersurfaces ℂ L).2.1 p _ algebraicIndependentElim
  refine ⟨L, inferInstance, inferInstance, j.toRingHom, δ',
    ⟨MapLeNonZeroDivisorsOfInjectiveToTheory.intermediateFieldEqTop_2 j hb.fg top, algebraicIndependentElim.isTranscendenceBasis_iff_isAlgebraic.2 (UniformBounds.StopLinTheory.vanishingIdealIff j hb.basis top), hδ⟩,
    fun c => (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c), fun a x => ?_, top,
    fun x hx => MapLeNonZeroDivisorsOfInjectiveToTheory.subEqSubmoduleSystem j hb.fg hb.basis algebraicIndependentElim top x hx, fun O hO => ?_⟩
  · let _i : Algebra E L := j.toRingHom.toAlgebra
    have _i : IsScalarTower k E L := .of_algebraMap_eq fun c => (j.commutes c).symm
    have h := ((o.smoothHypersurfaces k L).2.2 E).2 p τ δ hb.basis hb.dual ((δ' a).restrictScalars k) x
    have h' : δ' a (j x) = ∑ b, j (δ b x) * δ' a ((j ∘ τ) b) := h
    simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
    exact h'
  · obtain ⟨O', h1, h2, h3⟩ := MapLeNonZeroDivisorsOfInjectiveToTheory.algebraicIndependentIdentity j (UniformBounds.StopLinTheory.injectiveInProof_62 (F := ℂ) MapLeNonZeroDivisorsOfInjectiveToTheory.hgcImpl j hb.basis algebraicIndependentElim) O hO
    refine ⟨O', h1, SetLike.ext fun x => ⟨fun hx => ?_, h2 x⟩, h3⟩
    refine h3 1 (fun _ => 1) (fun _ => x) (linearIndependent_unique_iff.2 one_ne_zero) ?_ 0
    rw [Fin.sum_univ_one, one_smul]
    exact hx

end ProjectiveVarieties
