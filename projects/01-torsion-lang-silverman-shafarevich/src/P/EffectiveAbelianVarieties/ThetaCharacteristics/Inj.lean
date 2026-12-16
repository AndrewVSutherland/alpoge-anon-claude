import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap
import P.EffectiveAbelianVarieties.ThetaCharacteristics.AMemSubmodule
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway
import P.EffectiveAbelianVarieties.ThetaCharacteristics.LstSubgroupCondition

set_option linter.unusedSectionVars false
open Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting ChartsAndUniformization.AddSubAssocZsmulOneTheory Polynomial
noncomputable section
namespace ThetaConstants.K.subgroupInProof_4

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : ZmultiplesCarrier (Fin g) → k}
  {φ : AddMonoid.End (ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g))} (h : ratFuncSubmodule E θ) (t : (2 : k) ≠ 0) (s : ElimCondition 2 θ) (r : IsPrimitiveRootCondition E)
include h t s r

theorem inj (z : (N : k) ≠ 0) {b b' : ZmultiplesCarrier (Fin g)} (o : N • ((b : ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g)) - b') = 0) {c : k}
    (e : subIffIdeal 4 E θ b = c • subIffIdeal 4 E θ b') : (b : ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g)) = b' := by
  obtain ⟨d, e⟩ := ComplexTori.T.SubSubEqAddSubDvdOfPowEqOneTheory.addIdentity_350 (ComplexTori.T.ringAut h.matrixInProof_21 le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (ComplexTori.T.aMemSubmodule_9 h.matrixInProof_21 Nat.prime_two t s r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end ThetaConstants.K.subgroupInProof_4

end
