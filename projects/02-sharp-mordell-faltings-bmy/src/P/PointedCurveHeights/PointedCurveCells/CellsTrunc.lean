import P.PointedCurveHeights.CurvesDiscsAndForms.RingSeminormSmall

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
open NormalForms

def ArithmeticGenusCondition_33 : Prop := SmoothHypersurfacesEffectiveForm → ArithmeticFixedDegreeCarrier_3

def ArithmeticGenusCondition_9 : Prop := SmoothHypersurfacesEffectiveForm → MvPolynomialCoeffConditionCondition

def ArithmeticGenusCondition_16 : Prop := NormedAddCommGroupInnerProduct_4 → SmoothHypersurfacesEffectiveForm → ArithmeticFixedDegreeCarrier_3 → MvPolynomialCoeffConditionCondition → SmallIsDomainCondition

def AbcStatementTowerCondition : Prop := TendstoIioCondition → LamIdentityAbcStatementCondition

def ArithmeticGenusCondition_36 : Prop := NormedAddCommGroupInnerProduct_4 → SmallIsDomainCondition → RangeRangeIccCondition

def ArithmeticGenusCondition_8 : Prop := NormedAddCommGroupInnerProduct_4 → SmoothHypersurfacesEffectiveForm → RingSeminormCoeffConditionCondition

def ArithmeticGenusCondition_19 : Prop := NormedAddCommGroupInnerProduct_4 → SmoothHypersurfacesEffectiveForm → RingSeminormIsAdmissibleCondition

def ArithmeticGenusCondition_22 : Prop := TopIntSmulSubData → ArithmeticFixedDegreeCarrier_3 → IsAlgClosedSmallCondition

def ArithmeticGenusCondition_11 : Prop := NormedAddCommGroupInnerProduct_4 → SurjectiveAevalCondition → SmoothHypersurfacesEffectiveForm → SmallIsDomainCondition → LamIdentityAbcStatementCondition → CoeffIsAdmissibleCondition → MvPolynomialBoundedDegreeCondition_18

def ArithmeticGenusCondition_27 : Prop := NormedAddCommGroupInnerProduct_4 → SurjectiveAevalCondition → SmoothHypersurfacesEffectiveForm → ArithmeticFixedDegreeCarrier_3 → RangeRangeIccCondition → IsAlgClosedSmallCondition →
    MvPolynomialBoundedDegreeCondition_19

def ArithmeticGenusCondition_37 : Prop := TopIntSmulSubData → SurjectiveAevalCondition → SmoothHypersurfacesEffectiveForm → RangeRangeIccCondition → RingSeminormCoeffConditionCondition → RingSeminormIsAdmissibleCondition → MvPolynomialBoundedDegreeCondition_21

def ArithmeticFixedDegreeCondition_2 : Prop := TopIntSmulSubData → MvPolynomialBoundedDegreeCondition_18 → MvPolynomialBoundedDegreeCondition_19 → MvPolynomialBoundedDegreeCondition_21 → PrimeCharPCondition_20

structure BirationalData : Prop where
  cellsInProof_7 : SurjectiveAevalCondition
  searchInProof_2 : SmoothHypersurfacesEffectiveForm
  atTopInProof_3 : ArithmeticGenusCondition_33
  cellsInProof_19 : ArithmeticGenusCondition_9
  cellsInProof_17 : ArithmeticGenusCondition_16
  zero : TendstoIioCondition
  towerConstantsLamIdentity : AbcStatementTowerCondition
  trunc : CoeffIsAdmissibleCondition
  cellsInProof_9 : ArithmeticGenusCondition_36
  cellsInProof_10 : ArithmeticGenusCondition_8
  cellsInProof_8 : ArithmeticGenusCondition_19
  cellsInProof_11 : ArithmeticGenusCondition_22
  cellsInProof_21 : ArithmeticGenusCondition_11
  cellsInProof_23 : ArithmeticGenusCondition_27
  cellsInProof_24 : ArithmeticGenusCondition_37
  existsMvPolynomialAeval_3 : ArithmeticFixedDegreeCondition_2

theorem BirationalData.top (s : BirationalData)
    (rootIff : NormedAddCommGroupInnerProduct_4)
    (cells : TopIntSmulSubData) : PrimeCharPCondition_20 := by
  have cellsInProof_7 : SurjectiveAevalCondition := s.cellsInProof_7
  have searchInProof_2 : SmoothHypersurfacesEffectiveForm := s.searchInProof_2
  have atTopInProof_3 : ArithmeticFixedDegreeCarrier_3 := s.atTopInProof_3 searchInProof_2
  have cellsInProof_19 : MvPolynomialCoeffConditionCondition := s.cellsInProof_19 searchInProof_2
  have cellsInProof_17 : SmallIsDomainCondition := s.cellsInProof_17
    rootIff searchInProof_2 atTopInProof_3 cellsInProof_19
  have zero : TendstoIioCondition := s.zero
  have towerConstantsLamIdentity : LamIdentityAbcStatementCondition := s.towerConstantsLamIdentity zero
  have trunc : CoeffIsAdmissibleCondition := s.trunc
  have cellsInProof_9 : RangeRangeIccCondition := s.cellsInProof_9 rootIff cellsInProof_17
  have cellsInProof_10 : RingSeminormCoeffConditionCondition := s.cellsInProof_10 rootIff searchInProof_2
  have cellsInProof_8 : RingSeminormIsAdmissibleCondition := s.cellsInProof_8 rootIff searchInProof_2
  have cellsInProof_11 : IsAlgClosedSmallCondition := s.cellsInProof_11 cells atTopInProof_3
  have cellsInProof_21 : MvPolynomialBoundedDegreeCondition_18 := s.cellsInProof_21
    rootIff cellsInProof_7 searchInProof_2 cellsInProof_17 towerConstantsLamIdentity trunc
  have cellsInProof_23 : MvPolynomialBoundedDegreeCondition_19 := s.cellsInProof_23
    rootIff cellsInProof_7 searchInProof_2 atTopInProof_3 cellsInProof_9 cellsInProof_11
  have cellsInProof_24 : MvPolynomialBoundedDegreeCondition_21 := s.cellsInProof_24
    cells cellsInProof_7 searchInProof_2 cellsInProof_9 cellsInProof_10 cellsInProof_8
  have existsMvPolynomialAeval_3 : PrimeCharPCondition_20 := s.existsMvPolynomialAeval_3
    cells cellsInProof_21 cellsInProof_23 cellsInProof_24
  exact existsMvPolynomialAeval_3

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
