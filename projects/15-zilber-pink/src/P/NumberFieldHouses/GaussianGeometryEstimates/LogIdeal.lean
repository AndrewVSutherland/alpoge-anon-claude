import P.NumberFieldHouses.GaussianGeometryEstimates.ArithmeticAllDegreesFormCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm

namespace NumberFieldPrimesCondition_4

theorem logEqIndepCondition (n : ℕ) :
    Real.log n = ∑ ℓ ∈ Ultralimits.IndepCondition.valueEqZero_7 n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem padicValIntEqPadicValNat (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem logIdentity_17 {z : ℤ} (hz : z ≠ 0) : intLogHeight z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [intLogHeight, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end NumberFieldPrimesCondition_4

open NumberFieldPrimesCondition_4 in
theorem logIdeal_2 : NumberFieldPrimesCondition_4 := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have differentiableOnEqExp : normFinrank a = ∑ ℓ ∈ Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [normFinrank, logIdentity_17 hz, logEqIndepCondition, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padicValIntEqPadicValNat, mul_div_assoc]
  refine ⟨differentiableOnEqExp, ?_⟩
  rw [normFinrankPadicValInt, differentiableOnEqExp]
  by_cases hq : q ∈ Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have hvImpl : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padicValIntEqPadicValNat]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, hvImpl]
    simp

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
