import P.NumberFieldHouses.HomogeneousProjections.IsAlgClosedPrimeCondition2

noncomputable section
namespace Arithmetic.IntegralPoints
open Arithmetic.D hiding MonicMonicDegDerivativeData subringInProof_5 k1Impl arithmeticInProof_3 PrimeCharPCondition_25 IsAlgClosedPrimeCondition_4 IsAlgClosedPrimeCondition IsAlgClosedPrimeCondition_3 IsAlgClosedPrimeCondition_2 IsAlgClosedPrimeCondition_5
open Polynomial

section
variable {K : Type} [Field K]

private theorem coeffEqDerivative (u : K[X][X]) (n : ℕ) : (vandermondeGtDet u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [vandermondeGtDet, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

private theorem addIdentity_97 (u v : K[X][X]) : vandermondeGtDet (u + v) = vandermondeGtDet u + vandermondeGtDet v :=
  Polynomial.ext fun n => by simp only [coeffEqDerivative, coeff_add, derivative_add]

private theorem subIdentity_167 (u v : K[X][X]) : vandermondeGtDet (u - v) = vandermondeGtDet u - vandermondeGtDet v :=
  Polynomial.ext fun n => by simp only [coeffEqDerivative, coeff_sub, derivative_sub]

private theorem mulEqAdd_14 (u v : K[X][X]) : vandermondeGtDet (u * v) = vandermondeGtDet u * v + u * vandermondeGtDet v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, coeffEqDerivative, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem addIdentity_215 (G u v : K[X][X]) : finrankStrictBound G (u + v) = finrankStrictBound G u + finrankStrictBound G v := by
  simp only [finrankStrictBound, addIdentity_97, derivative_add]; ring

private theorem mulEqSubmatrix_2 (G u v : K[X][X]) : finrankStrictBound G (u - v) = finrankStrictBound G u - finrankStrictBound G v := by
  simp only [finrankStrictBound, subIdentity_167, derivative_sub]; ring

private theorem mulEqAdd_22 (G u v : K[X][X]) : finrankStrictBound G (u * v) = finrankStrictBound G u * v + u * finrankStrictBound G v := by
  simp only [finrankStrictBound, mulEqAdd_14, derivative_mul]; ring

private theorem valueEqZero_290 (G : K[X][X]) : finrankStrictBound G G = 0 := by
  simp only [finrankStrictBound]; ring

private theorem powIdentity_107 (G u : K[X][X]) (n : ℕ) :
    finrankStrictBound G (u ^ (n + 1)) = ((n : K[X][X]) + 1) * u ^ n * finrankStrictBound G u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mulEqAdd_22, ih]; push_cast; ring

private theorem powEqZero_8 (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : finrankStrictBound G (u ^ p) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have hp : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
  rw [hn] at hp
  push_cast at hp
  rw [hn, powIdentity_107, hp, zero_mul, zero_mul]

private theorem gDivisibility_3 {G x : K[X][X]} (h : G ∣ x) : G ∣ finrankStrictBound G x := by
  obtain ⟨y, rfl⟩ := h
  rw [mulEqAdd_22, valueEqZero_290, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem mapPowDerivative : PrimeCharPCondition_25 := by
  intro K _ p _ _ a N G b c Δ h
  have hAddIdentity_11 : finrankStrictBound G (C (Δ ^ p)) = 0 := by rw [map_pow]; exact powEqZero_8 p G _
  have hbpImpl : finrankStrictBound G (b ^ p) = 0 := powEqZero_8 p G b
  have hgp : finrankStrictBound G (vandermondeGtDet G ^ p) = 0 := powEqZero_8 p G (vandermondeGtDet G)
  have hc : finrankStrictBound G c = derivative G * vandermondeGtDet G ^ p * evalEqSuccAbove p - vandermondeGtDet G * derivative G ^ p * X ^ (p - 1) := by
    simp only [finrankStrictBound, h.cs, h.addBound_2]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    have e : C (Δ ^ p) - b ^ p * derivative G ^ p = (C Δ - b * derivative G) ^ p := by
      rw [sub_pow_char, mul_pow, map_pow]
    rw [e]
    exact dvd_pow h.hb (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q qs cardLeIntermediateField R R' ⟨hA, hB⟩
    constructor
    · have h1 := gDivisibility_3 hA
      have e1 : finrankStrictBound G (C (Δ ^ p) * q - b ^ p * c * qs - R) =
          C (Δ ^ p) * finrankStrictBound G q - b ^ p * (finrankStrictBound G c * qs + c * finrankStrictBound G qs) - finrankStrictBound G R := by
        simp only [mulEqSubmatrix_2, mulEqAdd_22, hAddIdentity_11, hbpImpl]; ring
      have key : C (Δ ^ p) * (finrankStrictBound G q - derivative G * evalEqSuccAbove p * cardLeIntermediateField + vandermondeGtDet G * X ^ (p - 1) * qs) -
          b ^ p * c * finrankStrictBound G qs - (finrankStrictBound G R - derivative G * evalEqSuccAbove p * R') =
          finrankStrictBound G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
            derivative G * evalEqSuccAbove p * (C (Δ ^ p) * cardLeIntermediateField - b ^ p * vandermondeGtDet G ^ p * qs - R') +
            vandermondeGtDet G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
        rw [e1, hc]; ring
      rw [key]
      exact dvd_add (dvd_sub h1 (dvd_mul_of_dvd_right hB _)) (dvd_mul_of_dvd_right hF _)
    · have h2 := gDivisibility_3 hB
      have e2 : finrankStrictBound G (C (Δ ^ p) * cardLeIntermediateField - b ^ p * vandermondeGtDet G ^ p * qs - R') =
          C (Δ ^ p) * finrankStrictBound G cardLeIntermediateField - b ^ p * vandermondeGtDet G ^ p * finrankStrictBound G qs - finrankStrictBound G R' := by
        simp only [mulEqSubmatrix_2, mulEqAdd_22, hAddIdentity_11, hbpImpl, hgp]; ring
      rwa [e2] at h2
  · rintro w q qs cardLeIntermediateField R R' ⟨hA, hB⟩
    constructor
    · convert dvd_mul_of_dvd_right hA w using 1; ring
    · convert dvd_mul_of_dvd_right hB w using 1; ring
  · rintro q qs cardLeIntermediateField R R' q₂ inlCondition_41 inlCondition_40 R₂ R₂' ⟨hA, hB⟩ ⟨hA₂, hB₂⟩
    constructor
    · convert dvd_add hA hA₂ using 1; ring
    · convert dvd_add hB hB₂ using 1; ring
  · constructor <;> simp

end

end Arithmetic.IntegralPoints
