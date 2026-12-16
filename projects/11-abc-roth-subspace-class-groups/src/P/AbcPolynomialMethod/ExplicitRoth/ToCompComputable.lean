import P.AbcPolynomialMethod.ExplicitRoth.ComputableCondition
import P.AbcPolynomialMethod.ExplicitRoth.MvPolynomialFinSuccEquiv
import P.AbcPolynomialMethod.ExplicitRoth.InlKey
import P.AbcPolynomialMethod.ExplicitRoth.HaveICharP2
import P.AbcPolynomialMethod.ExplicitRoth.MvPolynomial
import P.AbcPolynomialMethod.ExplicitRoth.FactorialMulLeMul
import P.AbcPolynomialMethod.ExplicitRoth.TotalDegreeXPowTotalDegreeMul
import P.AbcPolynomialMethod.ExplicitRoth.ExplicitBoundsRothTheorem
import P.AbcPolynomialMethod.ExplicitRoth.HaveICharP
import P.AbcPolynomialMethod.DerivativeIdealElimination.UnfoldMulLeMu
import P.AbcPolynomialMethod.ExplicitRoth.FinsuppSingle
import P.AbcPolynomialMethod.ExplicitRoth.LamCondition
import P.AbcPolynomialMethod.ExplicitRoth.PushNegHG
import P.AbcPolynomialMethod.ExplicitRoth.UnfoldMaxIdentity
import P.AbcPolynomialMethod.ExplicitRoth.ComputableLogCondition
import P.AbcPolynomialMethod.ExplicitRoth.LogCondition
import P.AbcPolynomialMethod.NumberFieldAbcTriples.ExplicitBounds

namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth

theorem lamInlKey : AdmCondition arithmeticRoth_30 IsRothExponentAdmissible :=
  admCondition_3 lamCondition_7 lamInProof_56
      unfoldMulLeMu mvPolynomialFinSuccEquiv_5
    inlKey_2 haveICharP_11 subfieldUnfold_2 factorialMulLeMul
    mvPolynomialPowAdd_2 explicitBoundsRothTheorem_3 haveICharP_9

theorem logInProof_131 {B : ℕ → ℕ} (hB : CardCondition_5 B) : RothThresholds (logInProof_40 (arithmeticRoth_62
    B)) :=
  logInProof_107 hB lamInlKey pushNegHG unfoldMaxIdentity_3
    rothThresholds_of_binaryFormBounds

theorem computableCondition_132 {B : ℕ → ℕ} (hB : CardCondition_5 B) (cBImpl : Computable B) : ComputableCondition_21 :=
  computableCondition_71 hB cBImpl computableComputableGt_5 lamInlKey pushNegHG
    unfoldMaxIdentity_3 rothThresholds_of_binaryFormBounds

theorem logInProof_126 : RothThresholds (logInProof_40 (arithmeticRoth_62 explicitBounds_48)) :=
  logInProof_131 cardCondition_19

theorem computableCondition_100 : ComputableCondition_21 :=
  computableCondition_132 cardCondition_19 primrecInProof_4.to_comp

theorem logInProof_129 : ArithmeticRothCondition_16 := existsNatOneDivLtLtOfLeOfLt logInProof_126

end ExplicitBounds.RothTheorem
