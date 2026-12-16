import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

namespace Arithmetic.FixedDegree

private theorem prodIdentity_87 {R ι : Type} [CommRing R] [Fintype ι] (F : ι → R)
    (N : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ N) :
    (∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = ∏ i, F i ^ N := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (hk i)]

theorem prodIdentityMulOne : ArithmeticFixedDegreeCondition_3 := by
  intro R _ ι _ F N k E a hk hE
  calc E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i
      = a * (E * ((∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i)) := by ring
    _ = a := by rw [prodIdentity_87 F N k hk, hE, mul_one]

end Arithmetic.FixedDegree
