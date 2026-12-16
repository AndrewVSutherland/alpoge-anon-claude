import P.TranscendenceValuations.AlgebraicIndependenceCount.AlgebraicIndependentEncard
import P.TranscendenceValuations.AlgebraicIndependenceCount.MulIdentityNatAbs
set_option autoImplicit false
namespace UniformPoints.RangeSubsetIffTowerTopOfSubalgebraTheory.S
open Set IntermediateField
theorem uniformPoints_49 (natDegreeBound : UniformBounds.SubalgebraIsTranscendenceBasis) (uniformBounds : UniformBounds.UpdateSubringCondition) (valuationBound_15 : UniformBounds.ValuationSubringMvPolynomial_2) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (natDegreeEqQ : UniformBounds.ValuationSubringIsTranscendence) : UniformPoints.S.IsAlgClosedAdjoinCondition := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fg fr π ρ σ _ _ _ β i p η w w' top le n algebraicIndependentElim sumLeMul _ gt
  have : IsScalarTower k (adjoin F (range w')) L := .of_algebraMap_eq fun _ => rfl
  exact mulIdentityNatAbs natDegreeBound uniformBounds valuationBound_15 sub natDegreeEqQ fg fr top (fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))) (UniformBounds.IntermediateFieldAllSubringXData.gen w')
    (fun O u m h o => idealInclusion u m β (fun l => h (i (some o) l)) (fun l => h (i none l)) n) algebraicIndependentElim (fun q => sumLeMul (q.map' (f := (adjoin F (range w')).val) Subtype.val_injective)) gt
end UniformPoints.RangeSubsetIffTowerTopOfSubalgebraTheory.S
