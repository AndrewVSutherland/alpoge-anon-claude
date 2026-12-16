import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin
import P.TranscendenceValuations.TranscendenceBasisValuations.ViaEmbeddingUpdate
set_option autoImplicit false

namespace UniformBounds.FiniteRangeIntermediateFieldTheory

theorem valuationInProof_5 (finrankEqSubmodule : UniformBounds.NumberFieldSubfieldCondition) : UniformBounds.ColIdentityCardCondition := by
  intro k Ω R _ _ _ _ _ _ _ _ fg aMemIntermediateField r ψ aevalDistinct_2 Λ _ L _ _ _ _ ι hp
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have li := (finrankEqSubmodule.2 Ω R fg aMemIntermediateField L (Λ × Fin r) ι hp).2.2.2.2.1 _ ψ aevalDistinct_2.2.1
  have ne := ViaEmbeddingApplyOfNotMemExistsTheory.valueNeZero_291 (fun z b => ι z (ψ b)) ⟨0, aevalDistinct_2.1⟩ li
  have hF : ∀ π : Equiv.Perm (Λ × Fin r), (∏ l, ViaEmbeddingApplyOfNotMemExistsTheory.bkImpl (fun z b => ι z (ψ b)) fun a => π (l, a)) /
      (∏ l, ViaEmbeddingApplyOfNotMemExistsTheory.bkImpl (fun z b => ι z (ψ b)) fun a => (l, a)) ∈ (Φ k ψ ι).toSubfield := fun π =>
    IntermediateField.subset_adjoin k _ ⟨π, rfl⟩
  refine ⟨ViaEmbeddingApplyOfNotMemExistsTheory.prodNeZero_7 ne (fun x => x) Function.injective_id _, fun Λ' _ e => IntermediateField.adjoin_le_iff.2 ?_, fun ofNatCond e =>
    ViaEmbeddingApplyOfNotMemExistsTheory.fieldIdentity ⟨0, aevalDistinct_2.1⟩ ne hF ofNatCond e (⨆ i, (ι (e i)).fieldRange).toSubfield fun i b =>
      le_iSup (fun i => (ι (e i)).fieldRange) i ⟨ψ b, rfl⟩⟩
  rintro _ ⟨π, rfl⟩
  exact ViaEmbeddingApplyOfNotMemExistsTheory.intermediateFieldGt ⟨0, aevalDistinct_2.1⟩ ne hF e e.injective π

end UniformBounds.FiniteRangeIntermediateFieldTheory
