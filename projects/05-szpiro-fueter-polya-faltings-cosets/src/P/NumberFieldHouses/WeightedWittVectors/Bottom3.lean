module
public import P.NumberFieldHouses.WeightedWittVectors.PrimeDepCondition

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace PrimeCondition_4

abbrev bottomImpl (r m : ℕ) (y : IhCases r) : elimInr (arithmeticInProof_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem grpOverEqElimInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) :
    grpOver_2 p K r m y = X (bottomImpl r m y) ^ p ^ m := by
  simp [grpOver_2, grpOver, aevalIdentity, arithmeticInProof_2, bottomImpl]

theorem grpOverEqMonomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) (N : ℕ) :
    grpOver_2 p K r m y ^ N = monomial (Finsupp.single (bottomImpl r m y) (p ^ m * N)) 1 := by
  rw [grpOverEqElimInr, ← pow_mul, X_pow_eq_monomial]

theorem finsuppEqMul_2 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : IhCases r) (N : ℕ) (ω : IhCases r → ℝ) :
    asIdealEqP p ω (Finsupp.single (bottomImpl r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natDegreeBound, arithmeticInProof_2]
  push_cast
  field_simp
  ring

end PrimeCondition_4

open PrimeCondition_4 in
theorem primeCondition_2 : PrimeCondition_4 := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [submoduleDep, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (bottomImpl r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, grpOverEqMonomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have hdegImpl : asIdealEqP p ω (Finsupp.single (bottomImpl r m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [mLeAdd, finsuppEqMul_2] at hdegImpl
  show asIdealEqP p ω a ≤ γ - N * ω y
  linarith

end Arithmetic.BinaryForms.WittVectorWeights
