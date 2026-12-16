module

public import P.LocalDegreesAtPrimes.LipschitzStepBounds.SublatticeSubCondition2
import P.LocalDegreesAtPrimes.LipschitzStepBounds.RelGrpOver

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BoundCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules RadialMetricAction RealValuedLattice
open ArithmeticProofFramework.Ultralimits.IndepCondition (valueEqZero_7)

namespace SumSubtypeOfMemLogNatEqSumTheory

theorem logIdentity_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem infinitePlaceLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem factorizationNonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

end SumSubtypeOfMemLogNatEqSumTheory

open SumSubtypeOfMemLogNatEqSumTheory in
theorem expIdentity_5 : E1Impl := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold logRel
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [logIdentity_13]
    unfold logRel
    exact infinitePlaceLeC fun ℓ => AddNeTopToRealLeAddTheory.relBound_20 ℓ (factorizationNonneg hφ ℓ) U U'

open SumSubtypeOfMemLogNatEqSumTheory in
theorem e2 : AlgebraicNumbersCondition := by
  intro A m φ U U' hGt_10 hφ
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infinitePlaceLeC fun ℓ => AddNeTopToRealLeAddTheory.addBound_55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10

end Arithmetic.E.BoundCondition
