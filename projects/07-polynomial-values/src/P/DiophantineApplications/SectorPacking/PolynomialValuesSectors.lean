import P.DiophantineApplications.SectorPacking.SectorPacking
import P.DiophantineApplications.SectorPacking.AevalEqRange
import P.DiophantineApplications.SectorPacking.EvalCondition
import P.DiophantineApplications.SectorPacking.MvPolynomial

namespace Arithmetic.Deduction.AnySector
open Arithmetic.Deduction.BinaryValues

theorem degreeTwo : DegreeTwo := by
  have n := SectorPacking.filterInProof_2
  have h := BinaryValues.filterInProof_2
  have c := h.addIdentity_54 arithmeticEqMvPolynomial
  have d := h.lamFinInf h.lamSupport
  have a := h.lamPolynomialBound h.lamSupport
  have g := h.hEvenHdense c h.matrixInl h.divNonnegRpowNonneg d
  have topIdentity_2 := h.hmultMulOne c h.matrixInl d h.rpowNonneg
  have starIdentity_2 := h.hcentSumBound c h.matrixInl h.rpowNonneg (h.hsuppPoly c) h.pderivFinsupp
  have t := h.lamLeOrGt h.monoHs h.transport h.lamNe h.lamHc h.corollariesInProof_5 g
    (h.cardCondition_11 c h.matrixInl h.divNonnegRpowNonneg d h.finInfCoeff h.notExistsNotLt) topIdentity_2 h.hprodAlgebraMap starIdentity_2 h.lamInProof_29
  have s := h.hEvenLam h.monoHs h.transport (h.lamOdd h.lamSupport) t
    (h.hcaseDen h.monoHs h.transport h.dIdentityMvPolynomial) h.lamNe h.lamHc h.keyCardGt
  have m := h.inrDegreeOf h.monoHs a h.hcaseExistsSupport h.transport s
    (h.lamLogBound h.monoHs (h.lamHtop a) h.hcaseExistsSupport h.addSubgroupLaurentPolynomial s)
  have o := (h.arithmeticDeduction_2 h.transport).1
  exact sectorHSdef aevalEqRange (existsMemOfNeNilTotalDegree h.imageEval (surjOnInProof_3 h.monoHs h.transport
    (n.numDen_5 h.transport m) (n.hRootFormHeight (n.powBoundInProof_303 h.lamSupport) h.corollariesInProof_5 g topIdentity_2 h.hprodAlgebraMap starIdentity_2) o
    (h.landauFew h.divNonnegRpowNonneg h.valuationLtOne_11 (h.addNonnegLogNonneg h.hgoodIocNonneg)) h.pushNotInProof_3)
    (surjOnInProof_2 (h.submoduleBinaryPolynomial_2 rangeInProof_3 h.divNonnegRpowNonneg h.parameter h.maxInProof_16)))

end Arithmetic.Deduction.AnySector
