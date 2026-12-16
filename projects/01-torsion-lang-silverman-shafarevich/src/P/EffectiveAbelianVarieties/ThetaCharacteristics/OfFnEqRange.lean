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
import P.EffectiveAbelianVarieties.ThetaCharacteristics.AlgebraicNumbersIdentity
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway
import P.EffectiveAbelianVarieties.ThetaCharacteristics.LstSubgroupCondition

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K

section
variable {Ω : Type} [Field Ω] (e : AlgebraicNumbers →+* Ω)

theorem ofFnEqRange (g r l : ℕ) (F : List ℕ → Ω) :
    ∑ m : Fin l → toLexInProof (Fin g) r, F (List.ofFn fun j => ixImpl g r (m j)) =
      ((List.range ((r ^ g * r ^ g) ^ l)).map fun j =>
        F ((List.range l).map fun i => j / (r ^ g * r ^ g) ^ i % (r ^ g * r ^ g))).sum := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range
    (fun j => F ((List.range l).map fun i => j / (r ^ g * r ^ g) ^ i % (r ^ g * r ^ g)))]
  refine Fintype.sum_equiv (((Equiv.refl _).arrowCongr (ixImpl g r)).trans finFunctionFinEquiv) _ _
    fun m => congrArg F (List.ext_getElem (by simp) fun i a _ => ?_)
  have a' : i < l := by simpa using a
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [← finFunctionFinEquiv_symm_apply_val _ (⟨i, a'⟩ : Fin l)]
  simp

end

end ThetaConstants.K

end
