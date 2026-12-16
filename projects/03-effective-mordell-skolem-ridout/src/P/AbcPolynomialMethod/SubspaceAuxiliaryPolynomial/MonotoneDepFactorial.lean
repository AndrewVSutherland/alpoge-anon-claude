import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.PrimeCharPCondition
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.MvPolynomialDep
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.DepSubfield
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.WittVectorConstantCoeff
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.SumMemUnfold
import P.AbcPolynomialMethod.AbcNullCertificates.SubmoduleDistinctSupportNonempty
import P.AbcPolynomialMethod.TowerConstants.Below

namespace Arithmetic.Roth.Subspace

theorem factorialInProof_5 : PrimeCharPCondition_104 := fun S N₁ =>
  ⟨Arithmetic.E.MonicCondition.inlInProof_14 S N₁, Arithmetic.E.LamIdentityAbcStatementCondition.monicConditionLePow S N₁, Arithmetic.E.MonicCondition.filterInProof.algebraicClosureCharP S N₁⟩

theorem monotoneDepFactorial : PrimeCharPCondition_95 := monotoneDep_4 factorialInProof_5 mvPolynomialCoeff_12 depSubfield_5 wittVectorConstantCoeff_6 sumMemUnfold

end Arithmetic.Roth.Subspace
