import P.SerreUniformityBounds.WeilRepresentationForms.DetDistinct
import P.SerreUniformityBounds.WeilRepresentationForms.CardIdentityCard
import P.SerreUniformityBounds.ModularFormValueBounds.ModularFormGamma2
import P.SerreUniformityBounds.WeilRepresentationForms.Subring
import P.SerreUniformityBounds.WeilRepresentationForms.AbcAndLogarithmicRadicalBound
import P.SerreUniformityBounds.WeilRepresentationForms.OutPrime3
import P.SerreUniformityBounds.WeilRepresentationForms.HunitHcard
import P.SerreUniformityBounds.WeilRepresentationForms.SubringMvPolynomial

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries

theorem outPrimeHunitHcard (argumentInProof_54 : PrimeAddCharCondition) (argumentInProof_119 : PrimeZModCondition_6)
    (arithmeticCondition_167 : ArithmeticCondition_13) : PrimeZModCondition_16 :=
  corollariesLeTrans argumentInProof_119 (outPrime_16 argumentInProof_119) arithmeticCondition_167
    (corollariesInProof_255 (hspanBDistinctHgRoot argumentInProof_54) castNeZeroOut_5)
    outPrime_24 hunitHcard

theorem arithmeticVariants_29 : ArithmeticConditionCondition_24 :=
  fun _ argumentInProof_119 arithmeticCondition_167 => outPrimeHunitHcard cardIdentityCard_2 argumentInProof_119 arithmeticCondition_167

end Arithmetic.Variants.ModularFormHeights
