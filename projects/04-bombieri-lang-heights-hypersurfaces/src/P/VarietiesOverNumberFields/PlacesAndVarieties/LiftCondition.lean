module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.HgoodFinrank

@[expose] public section

namespace Arithmetic.CompleteVarieties
open Arithmetic.V.EffectiveForm

theorem liftCondition_48 : LiftCondition_4 := by
  intro hPL hbal hMulDistinct_2 hFE hCF G G' hL hS errInProof_16 hBC hCr analyticAtInProof_74 independentInProof_3 independentInProof_2
  exact ⟨fun flatAlgebraMap => LiftCondition_4.hgoodFinrank hPL hbal hMulDistinct_2 hFE hCF hL.1 hS errInProof_16 hBC hCr analyticAtInProof_74 independentInProof_3 independentInProof_2 flatAlgebraMap
      (fun g d => (LiftCondition_4.powLeLog_3 hL g d).1) (fun g d L hL0Impl => (LiftCondition_4.powLeLog_3 hL g d).2 L hL0Impl),
    fun flatAlgebraMap => LiftCondition_4.hgoodFinrank hPL hbal hMulDistinct_2 hFE hCF hL.1 hS errInProof_16 hBC hCr analyticAtInProof_74 independentInProof_3 independentInProof_2 flatAlgebraMap
      (fun g d => (LiftCondition_4.powLeLog_2 hL g d).1) (fun g d L hL0Impl => (LiftCondition_4.powLeLog_2 hL g d).2 L hL0Impl)⟩

end Arithmetic.CompleteVarieties
