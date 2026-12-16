import P.NumberFieldHouses.WeightedWittVectors.PrimeCharPCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm

namespace PrimeInjectiveCondition

theorem monomialIffSupport {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def elimInr_30 (r m : ℕ) (y : IhCases r) : elimInr (arithmeticInProof_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem grpOverEqElimInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) :
    grpOver_2 p K r m y = X (elimInr_30 r m y) ^ p ^ m := by
  simp only [grpOver_2, grpOver, aeval_X, aevalIdentity, WittVector.coeff_mk, elimInr_30, arithmeticInProof_2, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end PrimeInjectiveCondition

open PrimeInjectiveCondition in
theorem injectiveElimInr : PrimeInjectiveCondition := by
  intro p _ K _ r m n y N Q hy hQ
  have hvImpl : Function.Injective fun j => elimInr_30 r m (y j) := fun i j h =>
    hy (congrArg (fun v : elimInr (arithmeticInProof_2 r m) => v.1.1) h)
  have hpowImpl : ∀ j, grpOver_2 p K r m (y j) ^ N j = monomial (Finsupp.single (elimInr_30 r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [grpOverEqElimInr, ← pow_mul, X_pow_eq_monomial]
  have hprodImpl : (∏ j, grpOver_2 p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (elimInr_30 r m (y j)) (p ^ m * N j)) 1 := by
    simp only [hpowImpl, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, hprodImpl, monomialIffSupport]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, elimInr_30 r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (hvImpl h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, hpowImpl, monomialIffSupport] at hj
    simpa using hj a ha (elimInr_30 r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
