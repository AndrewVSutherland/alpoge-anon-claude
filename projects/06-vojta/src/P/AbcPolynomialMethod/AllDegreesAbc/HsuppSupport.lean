import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition3

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier inlInr_14 depInProof_3 submoduleInProof_111)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem wittVectorEqInlInr (k : ℕ) (τ : ι → ℝ) (x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p)
    (c : ResidueGeometry.PrimeFieldClosure p) (l : ArithmeticCarrier ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ inlInr_14 n k τ l) * x l).coeff j = c ^ (inlInr_14 n k τ l * p ^ j) * (x l).coeff j := by
  rw [WittVectorDegrees.wittVectorEqCoeff, ← pow_mul]

private theorem subfieldEqDep (k : ℕ) (τ : ι → ℝ) (x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p) (c : ResidueGeometry.PrimeFieldClosure p)
    (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι Unit s => n)) (r : ResidueGeometry.PrimeFieldClosure p) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ inlInr_14 n k τ l) * x l) (monomial a r) =
      c ^ depInProof_3 p n k τ a * ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, wittVectorEqInlInr, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (inlInr_14 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ depInProof_3 p n k τ a := by
    simp only [Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem hsuppSupport_2 : PrimeSubfieldCondition_25 := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, depInProof_3 p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [subfieldEqDep, hsupp a ha]

end Arithmetic.AllDegreesForm.WeightedHomogenization
