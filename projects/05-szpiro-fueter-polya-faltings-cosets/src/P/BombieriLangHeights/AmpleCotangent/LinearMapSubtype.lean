module
public import P.BombieriLangHeights.AmpleCotangent.ArithmeticAmpleCotangentCondition

public section

noncomputable section

namespace Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

open MvPolynomial

theorem sumIdentity_547 {K : Type} [Field K] {n : ℕ} (G H : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    subst H (∑ j, C (G i j) * X j) = ∑ k, C ((G * H) i k) * X k := by
  simp only [subst, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

theorem mulIdentity_366 {K : Type} [Field K] {n : ℕ} (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
    subst (G * H) q = subst H (subst G q) := by
  change _ = (aeval fun i => ∑ j, C (H i j) * X j) (aeval (fun i => ∑ j, C (G i j) * X j) q)
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun f => aeval f q) (funext fun i => (sumIdentity_547 G H i).symm)

theorem linearMapSubtype : MatrixMvPolynomialToSumCoordinate := by
  intro K _ n N G H
  refine LinearMap.ext fun q => Subtype.ext ?_
  exact mulIdentity_366 G H q

end Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory
