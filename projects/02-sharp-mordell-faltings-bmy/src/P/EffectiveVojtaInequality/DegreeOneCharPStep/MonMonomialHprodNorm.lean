module
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.MonMonomial
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.HprodNorm
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.DenNum
public import P.EffectiveVojtaInequality.DegreeOneTransfer.HbalancedFinrankPos
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.MvPolynomialInductionOn
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.DenKey
public import P.EffectiveVojtaInequality.DegreeOneTransfer.HkDen
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.BGtShort
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.BGtWide

@[expose] public section

namespace Arithmetic.V.DegreeOneTransfer
open Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData

theorem monMonomialHprodNorm : BirationalDataCondition_3 :=
  bGtWide_2 monMonomial hprodNorm denNum_13 hbalancedFinrankPos mvPolynomialInductionOn denKey
    hkDen_4 bGtShort_2 bGtWide

end Arithmetic.V.DegreeOneTransfer
