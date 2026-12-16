module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition2

@[expose] public section

namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem subfieldMvPolynomial : PrimeMvPolynomialCondition_59 := by
  intro p _ n r F x y A
  rw [subfieldInProof_27, ev, ev]
  refine (MvPolynomial.aeval_rename _ _ _).trans ?_
  congr 2
  funext v
  simp only [Function.comp_apply, wittVector_2]
  have h : elimElimInr r F x y (inlCastSucc (r ^ 2 + 1) v.1.1) = ![x, y] v.1.1 := by
    obtain ⟨⟨i, j⟩, hvImpl⟩ := v
    fin_cases i <;> rfl
  exact congrArg (fun t : ℤ => (t : WittVector p (ResidueGeometry.PrimeFieldClosure p)).coeff v.1.2) h

end Arithmetic.Roth
