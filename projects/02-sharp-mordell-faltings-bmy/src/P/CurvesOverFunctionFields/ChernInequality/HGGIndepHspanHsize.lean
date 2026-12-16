import P.CurvesOverFunctionFields.LocalNodalReduction.Done
import P.CurvesOverFunctionFields.PluriformReduction.Done
import P.CurvesOverFunctionFields.NodalModelStabilization.Done
import P.CurvesOverFunctionFields.LocalNodalReduction.Prods

namespace Arithmetic.Parshin.Loc

open FunctionFieldCurves

theorem hGGIndepHspanHsize (k : SchemeBranchSmoothCurveIntegralData) (l : UnderRingsCentreRedData) (v : Val.ModelCondition) : BallEtaleSizedIteratesData :=
  have G : GroundImpl := ⟨k.aevalEqAlgebraMap, k.spanRange_3, k.algebraicIndependentIdentity⟩
  have K := k.loc
  have W := k.form
  have auxTerm := SkelParTheory.groundCondition G K (SkelParTheory.charZeroAlgebraRat G K W)
  have st := SkelParTheory.hcMean G K
  have ta := SkelParTheory.groundCondition_16 G K W
  ⟨k, K, LocalImpl.eqOrNeEtaleCoordinates G K.gaussSum K.localInProof_2 K.coord K.factor, VertexZpowNeZeroTheory.oneNeZeroMapOne, auxTerm,
    SkelParTheory.meanZeroLe G K (SkelParTheory.uniformCondition k.aevalEqAlgebraMap) auxTerm, SkelParTheory.groundCondition_8, SkelParTheory.groundCondition_7,
    SkelParTheory.groundCondition_5 G K auxTerm (SkelParTheory.groundCondition_9 G K (SkelParTheory.groundCondition_2 G K)),
    SkelParTheory.smulZeroMapZero G K (SkelParTheory.groundCondition_3 G K auxTerm), SkelParTheory.topRangeBound G K,
    SkelParTheory.hoverInProof G K (SkelParTheory.rangeBoundFilter G K ta (SkelParTheory.groundCondition_15 G K W st (SkelParTheory.groundCondition_17 G K ta)))
      (SkelParTheory.yIdentityPlace K.skel) (SkelParTheory.groundCondition_13 G K st (SkelParTheory.groundCondition_11 G K)),
    l.rings, l.one, l.deg, l.mul, l.integerInProof_3, l.matrixLogMemV, v⟩

end Arithmetic.Parshin.Loc
