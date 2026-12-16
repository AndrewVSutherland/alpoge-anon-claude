import P.DiophantineApplications.SectorPacking.NumDen
import P.DiophantineApplications.SectorPacking.PowBound
import P.DiophantineApplications.SectorPacking.HRootFormHeight
import P.DiophantineApplications.SectorPacking.IrrationalInvPos
import P.DiophantineApplications.SectorPacking.SurjOn
import P.DiophantineApplications.SectorPacking.TotalDegreeInjOn
import P.DiophantineApplications.SectorPacking.SymIdentity
import P.DiophantineApplications.SectorPacking.NcardCondition
import P.DiophantineApplications.SectorPacking.HconjInjOn
import P.DiophantineApplications.SectorPacking.ProjectiveExistsDualEqOne
import P.DiophantineApplications.BinaryPolynomialValues.SzpiroCount
import P.DiophantineApplications.SectorPacking.Range

namespace Arithmetic.Deduction.SectorPacking

theorem filterInProof_2 : BirationalData where
  numDen_5 := numDen_5
  powBoundInProof_303 := powBoundInProof_303
  hRootFormHeight := hRootFormHeight
  irrationalInvPos := irrationalInvPos
  surjOnInProof := surjOnInProof
  totalDegreeInjOn := totalDegreeInjOn
  conjugate := symIdentity_5
  ncardCondition := ncardCondition
  hconjInjOn := hconjInjOn
  projectiveExistsDualEqOne_2 := projectiveExistsDualEqOne_2

theorem sectorPacking : SectorPacking :=
  filterInProof_2.top Arithmetic.Deduction.BinaryValues.filterInProof_2 Arithmetic.Deduction.BinaryValues.arithmeticEqMvPolynomial Arithmetic.Deduction.BinaryValues.rangeInProof_3

end Arithmetic.Deduction.SectorPacking
