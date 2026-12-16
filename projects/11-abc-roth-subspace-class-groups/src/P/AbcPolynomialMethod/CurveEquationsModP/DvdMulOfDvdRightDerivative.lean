import P.AbcPolynomialMethod.CurveEquationsModP.IsAlgClosedPrimeCondition

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial

section
variable {K : Type} [Field K]

private theorem sumMonomialEqDerivative_3 (u : K[X][X]) (n : ℕ) :
    (sumMonomial u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [sumMonomial, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

private theorem sumMonomialIdentity_6 (u v : K[X][X]) : sumMonomial (u - v) = sumMonomial u - sumMonomial v :=
  Polynomial.ext fun n => by simp only [sumMonomialEqDerivative_3, coeff_sub, derivative_sub]

private theorem mulEqAdd_45 (u v : K[X][X]) : sumMonomial (u * v) = sumMonomial u * v + u * sumMonomial v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, sumMonomialEqDerivative_3, coeff_mul, derivative_sum, derivative_mul,
      Finset.sum_add_distrib]

private theorem subIdentity_229 (G u v : K[X][X]) :
    derivativeSumMonomial G (u - v) = derivativeSumMonomial G u - derivativeSumMonomial G v := by
  simp only [derivativeSumMonomial, sumMonomialIdentity_6, derivative_sub]; ring

private theorem mulEqAdd_69 (G u v : K[X][X]) :
    derivativeSumMonomial G (u * v) = derivativeSumMonomial G u * v + u * derivativeSumMonomial G v := by
  simp only [derivativeSumMonomial, mulEqAdd_45, derivative_mul]; ring

private theorem valueEqZero_646 (G : K[X][X]) : derivativeSumMonomial G G = 0 := by
  simp only [derivativeSumMonomial]; ring

private theorem powIdentity_842 (G u : K[X][X]) (n : ℕ) :
    derivativeSumMonomial G (u ^ n) = n * u ^ (n - 1) * derivativeSumMonomial G u := by
  induction n with
  | zero =>
    have h : sumMonomial (1 : K[X][X]) = 0 := Polynomial.ext fun n => by
      rw [sumMonomialEqDerivative_3, coeff_one]; split_ifs <;> simp
    simp [derivativeSumMonomial, h]
  | succ n ih =>
    rw [pow_succ, mulEqAdd_69, ih]
    cases n <;> simp [pow_succ]
    ring

private theorem powEqZero_14 (p : ℕ) [CharP K p] (G u : K[X][X]) :
    derivativeSumMonomial G (u ^ p) = 0 := by
  rw [powIdentity_842, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem gDivisibility_7 {G x : K[X][X]} (h : G ∣ x) : G ∣ derivativeSumMonomial G x := by
  obtain ⟨y, rfl⟩ := h
  rw [mulEqAdd_69, valueEqZero_646, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem ExplicitBoundsCondition_2.derivativeSumMonomial {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : OneLeTwoLeMonicAdjoinRootData p a N G b c Δ) {q qs cardLeIntermediateField R R' : K[X][X]}
    (h : ExplicitBoundsCondition_2 p G b c Δ q qs cardLeIntermediateField R R') :
    ExplicitBoundsCondition_2 p G b c Δ
      (derivativeSumMonomial G q - derivative G * explicitBoundsCurves_10 p * cardLeIntermediateField + sumMonomial G * X ^ (p - 1) * qs)
      (derivativeSumMonomial G qs) (derivativeSumMonomial G cardLeIntermediateField)
      (derivativeSumMonomial G R - derivative G * explicitBoundsCurves_10 p * R') (derivativeSumMonomial G R') := by
  obtain ⟨h₁, h₂⟩ := h
  have hΔ : CurvesImpl.derivativeSumMonomial G (C (Δ ^ p)) = 0 := by
    rw [map_pow]; exact powEqZero_14 p G _
  have hb := powEqZero_14 p G b
  have evalRingHomInProof_6 := powEqZero_14 p G (sumMonomial G)
  have hc : CurvesImpl.derivativeSumMonomial G c =
      derivative G * sumMonomial G ^ p * explicitBoundsCurves_10 p - sumMonomial G * derivative G ^ p * X ^ (p - 1) := by
    simp only [CurvesImpl.derivativeSumMonomial, hA.hDerivativeIdentity, hA.hSumMonomialIdentity]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    rw [map_pow, ← mul_pow, ← sub_pow_char]
    exact dvd_pow hA.hGDvdDerivative (Fact.out : p.Prime).ne_zero
  constructor
  · have key : C (Δ ^ p) * (CurvesImpl.derivativeSumMonomial G q - derivative G * explicitBoundsCurves_10 p * cardLeIntermediateField +
          sumMonomial G * X ^ (p - 1) * qs) - b ^ p * c * CurvesImpl.derivativeSumMonomial G qs -
          (CurvesImpl.derivativeSumMonomial G R - derivative G * explicitBoundsCurves_10 p * R') =
        CurvesImpl.derivativeSumMonomial G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
          derivative G * explicitBoundsCurves_10 p * (C (Δ ^ p) * cardLeIntermediateField - b ^ p * sumMonomial G ^ p * qs - R') +
          sumMonomial G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
      simp only [subIdentity_229, mulEqAdd_69, hΔ, hb, hc]; ring
    rw [key]
    exact dvd_add (dvd_sub (gDivisibility_7 h₁) (dvd_mul_of_dvd_right h₂ _))
      (dvd_mul_of_dvd_right hF _)
  · convert gDivisibility_7 h₂ using 1
    simp only [subIdentity_229, mulEqAdd_69, hΔ, hb, evalRingHomInProof_6]; ring

theorem ExplicitBoundsCondition_2.pivotInProof {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs cardLeIntermediateField R R' : K[X][X]} (w : K[X][X]) (h : ExplicitBoundsCondition_2 p G b c Δ q qs cardLeIntermediateField R R') :
    ExplicitBoundsCondition_2 p G b c Δ (w * q) (w * qs) (w * cardLeIntermediateField) (w * R) (w * R') := by
  constructor
  · convert dvd_mul_of_dvd_right h.1 w using 1; ring
  · convert dvd_mul_of_dvd_right h.2 w using 1; ring

theorem ExplicitBoundsCondition_2.add {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs cardLeIntermediateField R R' q₂ inlCondition_41 inlCondition_40 R₂ R₂' : K[X][X]} (h : ExplicitBoundsCondition_2 p G b c Δ q qs cardLeIntermediateField R R')
    (h₂ : ExplicitBoundsCondition_2 p G b c Δ q₂ inlCondition_41 inlCondition_40 R₂ R₂') :
    ExplicitBoundsCondition_2 p G b c Δ (q + q₂) (qs + inlCondition_41) (cardLeIntermediateField + inlCondition_40) (R + R₂) (R' + R₂') := by
  constructor
  · convert dvd_add h.1 h₂.1 using 1; ring
  · convert dvd_add h.2 h₂.2 using 1; ring

theorem explicitBoundsCurves_14 {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} :
    ExplicitBoundsCondition_2 p G b c Δ 1 0 0 (C (Δ ^ p)) 0 := by
  constructor <;> simp

end

end ExplicitBounds.CurvesImpl
