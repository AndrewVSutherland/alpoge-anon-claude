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
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ConsValFourNeZero

set_option linter.unusedSectionVars false
open Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting ChartsAndUniformization.AddSubAssocZsmulOneTheory Polynomial
noncomputable section
namespace ThetaConstants.K.subgroupInProof_4

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : ZmultiplesCarrier n → k}
  {u u' φ : AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)} {m m' q : ℕ}
variable (h : ratFuncSubmodule E θ) (t : (2 : k) ≠ 0) (s : ElimCondition 2 θ)
include h
include s

theorem valueNeZero_111 (a : ZmultiplesCarrier n) : ∃ i, subIffIdeal 4 E θ a i ≠ 0 := by
  obtain ⟨b, m, o⟩ := s (4 • a)
  obtain ⟨i, w, e⟩ := mulIdentity_381 E (submoduleMembership_72 m)
  exact ⟨i, right_ne_zero_of_mul ((e θ h.matrixInProof_21 (4 • a)).symm.trans_ne (mul_ne_zero (algebraMapNeZero_2 h.matrixInProof_21 _) o))⟩

include t
end ThetaConstants.K.subgroupInProof_4

end
