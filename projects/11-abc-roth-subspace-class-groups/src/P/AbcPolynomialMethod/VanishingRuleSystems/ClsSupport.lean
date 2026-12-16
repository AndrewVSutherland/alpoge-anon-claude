import P.AbcPolynomialMethod.VanishingRuleSystems.LamLeSum
import P.AbcPolynomialMethod.VanishingRuleSystems.ArithmeticPos
import P.AbcPolynomialMethod.VanishingRuleSystems.ArithmeticLeTotalDegree
import P.AbcPolynomialMethod.VanishingRuleSystems.MvPolynomial
import P.AbcPolynomialMethod.FinalStage.PrimesIdentity
import P.AbcPolynomialMethod.Specialization.ClsPadicValRat
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
import P.AbcPolynomialMethod.VanishingRuleSystems.SubalgebraMvPolynomial
import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

section

namespace ExplicitBounds.CosSinDistCondition


theorem factorialInProof_13 : SharpInequalityReduction.MvPolynomialTotalDegreeCondition_23 :=
    fun _ _ F z _ _ _ hF hA hB hc hz => arithmeticLeTotalDegree F z hF hA hB hc hz

theorem arithmeticSubmoduleMatrix_36 : SharpInequalityReduction.MvPolynomialTotalDegreeCondition_27 := fun _ E _ hd hX => arithmeticPos_4 E hd hX

theorem mvPolynomialNumUniv : SharpInequalityReduction.NumberFieldLogCondition_2 :=
    fun _ _ t _ hB hB₀ => mvPolynomialEqAlgebraMap t hB hB₀

theorem evalEqUniv_2 : SharpInequalityReduction.ClsPrimesCondition_4 :=
    fun _ _ cls _ _ _ hb sumBound hd => lamLeSum cls hb sumBound hd

theorem clsSupport : SharpInequalityReduction.ClsPrimesCondition_5 :=
    fun _ _ cls _ _ hx hy => primesIdentity_4 cls hx hy

end ExplicitBounds.CosSinDistCondition
