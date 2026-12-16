import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition
import P.EffectiveVojtaInequality.UltrafilterFrames.Local
import P.EffectiveVojtaInequality.ModelProximityRelations.VojtaConst

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

theorem jumpLattice : ArithmeticVariantsCondition_54 := by
  intro G h₀ hc
  have h₁ := h₀.jumpImpl
  have h₂ := h₁.jumpImpl
  let hGGIndepHspanHsize := V.arithmeticSubmoduleMatrix
  let lattice := V.arithmeticSubmoduleMatrix_15
  let finrankCastPos := DegreeOneTransfer.finrankCastPos DegreeOneTransfer.finrankFinrankPos DegreeOneTransfer.arithmeticInProof_57
  let denominator := DegreeOneTransfer.mvPolynomialInProof_128 DegreeOneTransfer.finrankFinrankPos
  have wi := h₀.liftInProof_3 0 fun _ h => ModelProximityRelations.hcalcCard _ _ h hc
  have morSubalgebraEndGt := h₀.liftInProof_3 0 fun _ h => ModelProximityRelations.sumBoundPowBound _ _ h
  have al := h₀.liftInProof_3 1 fun _ h => ModelProximityRelations.hGGAddBound hGGIndepHspanHsize _ _ h (morSubalgebraEndGt.at h₀ 1)
  have sp := h₀.liftInProof_3 0 fun _ h => ModelProximityRelations.hGGAsSum_2 _ _ h
  have sh := h₀.liftInProof_3 0 fun _ h => (ModelProximityRelations.indepPowBound lattice _ _ h).2
  have st := h₁.effectiveFormJump fun _ h => ModelProximityRelations.wideAlgebra finrankCastPos _ _ h ((wi.next h₀).at h₁ 0)
    ((al.next h₀).at h₁ 0) ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.effectiveFormJump fun _ h => ModelProximityRelations.liftCondition_30 _ _ h
  have ws := h₁.effectiveFormJump fun _ h => ModelProximityRelations.liftCondition_29 _ _ h
  have he := h₂.liftInProof_3 0 fun _ h => finrankFinrankPos_3 _ _ h
  have re := h₂.liftInProof_3 0 fun _ h => (ModelProximityRelations.indepPowBound lattice _ _ h).1
  have condInrFilterGt := h₂.liftInProof_3 0 fun _ h => ModelProximityRelations.liftCondition_31 hGGIndepHspanHsize _ _ h
  have measureInProof_2 := h₂.liftInProof_3 1 fun _ h => ModelProximityRelations.liftCondition_46 _ _ h (condInrFilterGt.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have toSubmoduleInProof_2 := h₂.liftInProof_3 1 fun _ h => ModelProximityRelations.oneBoundMax finrankCastPos denominator _ _ h (re.at h₂ 1)
  have subIsSymm := h₂.liftInProof_3 0 fun _ h => ModelProximityRelations.liftCondition_38 _ _ h
  have matrixInProof := h₂.liftInProof_3 0 fun _ h => ModelProximityRelations.liftCondition_33 hGGIndepHspanHsize _ _ h (sp.at h₂ 0)
  have aevalMemSubmodule := h₂.liftInProof_3 2 fun _ h => ModelProximityRelations.scaleDenominator denominator _ _ h (measureInProof_2.at h₂ 2) (toSubmoduleInProof_2.at h₂ 2) (subIsSymm.at h₂ 2)
    (matrixInProof.at h₂ 2) (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.liftInProof_3 0 fun _ h => ModelProximityRelations.liftCondition_36 _ _ h (rj.at h₂ 0)
  have boundedDegreePolynomial := h₂.liftInProof_3 0 fun _ h => ModelProximityRelations.liftCondition_32 _ _ h
  have fd := h₂.liftInProof_3 1 fun _ h => ModelProximityRelations.liftCondition_28 UniformlyEncardCondition.baseChangeToAffine _ _ h (tr.at h₂ 1)
  have pf := h₂.liftInProof_3 3 fun _ h => ModelProximityRelations.liftCondition_16 ModelProximityRelations.etaleLamElim _ _ h (ws.at h₂ 3) (boundedDegreePolynomial.at h₂ 3)
    (fd.at h₂ 3) (aevalMemSubmodule.at h₂ 3)
  have top : ChainLiftValidData (jump^[3] G) fun G' => ModelProximityRelations.IdealMvPolynomialCondition_22 G' fun _ => True := pf.next h₂
  simpa only [← Function.iterate_add_apply] using jumpInProof_4 (h₀.valuationConditionEffectiveForm 3) top 5

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
