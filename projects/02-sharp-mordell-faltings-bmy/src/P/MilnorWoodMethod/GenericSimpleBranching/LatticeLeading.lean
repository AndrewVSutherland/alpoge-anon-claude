import P.MilnorWoodMethod.GenericSimpleBranching.CentralTransport
import P.MilnorWoodMethod.GenericSimpleBranching.ContainsSpecialLinear

namespace Arithmetic.MilnorWood.MarkedCurves

theorem PointsLaurentSeriesTheory.latticeLeading (s : PointedCurveAlgebra.BirationalData) (e : FormsL2Norm.DegreeMvPolynomialCondition) (b : GenusImpl.IsAdmissibleNotInPrimeCondition) (p : MetricDistPData) : PointsLaurentSeriesTheory.DegreeMvPolynomialCondition :=
  ⟨e.leadingInProof, e.arithmeticCondition_3, e.leadingInProof_2, e.arithmeticCondition_6,
    s.arithmeticCondition_16 e.leadingInProof e.arithmeticCondition_3 e.leadingInProof_2 e.arithmeticCondition_6 e.lattice (s.leading e.leadingInProof_2 e.arithmeticCondition_6),
    e.arithmeticCondition_11, s.toAlgebraSubtype, e.leadingInProof_3, s.arithmeticCondition_9 e.arithmeticCondition_3 e.arithmeticCondition_6 e.leadingInProof_3, s.avoid,
    s.arithmeticCondition_25 e.leadingInProof e.arithmeticCondition_3 e.leadingInProof_2 s.avoid s.degenerate,
    s.differentiableOnIdentity_2 e.leadingInProof e.arithmeticCondition_3 e.arithmeticCondition_6 e.leadingInProof_3 s.leadingInProof_4
      (s.frames e.leadingInProof e.arithmeticCondition_3 e.leadingInProof_2 e.arithmeticCondition_6 e.arithmeticCondition_18 e.family), b, p⟩

theorem CardNatAbsCondition.latticeLeading (s : FormsL2Norm.BirationalData) (l : ModelCondition) (x : EtaleCoordinatesCoordConstPrimesData) (e : FormsL2Norm.DegreeMvPolynomialCondition) (b : GenusImpl.IsAdmissibleNotInPrimeCondition)
    (p : MetricDistPData) : CardNatAbsCondition.DegreeMvPolynomialCondition := by
  have form := s.birationalInProof_3 e
  have dual := s.dualInProof_7 e (s.arithmeticCondition_50 e)
  have finite := s.tensorInProof_7 l e dual (s.rankLePow e)
  exact ⟨e, form, s.birationalInProof_5 l e form dual finite (s.evalIdentity_25 l e), s.tensorInProof_3 l e form dual, s.tensorInProof e form,
    s.tensorInProof_2 l (s.tensorInProof_5 l x) (s.tensorInProof_6 l) (s.tensorInProof_8 l (s.tensor l)), s.positive l,
    s.algebraMapIdentity_61 l e form dual (s.tensorInProof_6 l) (s.basisInProof l e form finite) (s.tensorInProof_4 l), b, p⟩

end Arithmetic.MilnorWood.MarkedCurves
