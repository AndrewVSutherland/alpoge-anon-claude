import P.ArithmeticMiyaokaYau.NodalCharts.COfNatRevAtLe2

noncomputable section

namespace Arithmetic.Parshin.ValuationIdentityCondition

open Polynomial
open ToLinearMapSmulEqZModAddRightData.valuationSubringIsUnit (valuationSubringInProof_15 isUnitAlgebraMap isCoprimeInProof_5)

local notation "𝐗" => Polynomial.X

theorem isUnitValuationSubring_2 : IsUnit (244109376 : valuationSubringInProof_15) := by
  simpa using isUnitAlgebraMap 244109376 (by norm_num)

def A : valuationSubringInProof_15[X] := 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25

def B : valuationSubringInProof_15[X] := 25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1

theorem derivativeEqPow_5 (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 : R[X]) = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivativeEqPow_4 (R : Type) [CommRing R] :
    derivative (25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1 : R[X]) = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivativeEqPow_2 : derivative A = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := derivativeEqPow_5 _

theorem derivativeEqPow_3 : derivative B = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := derivativeEqPow_4 _

theorem natDegreeIdentity_2 : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem monicInProof_8 : A.Monic := by
  simp only [A]
  monicity!

theorem reverseEqB : A.reverse = B := by
  rw [Polynomial.reverse, natDegreeIdentity_2, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem derivativeEqMul_2 : (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗) * A +
    (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813) * derivative A = 244109376 * 𝐗 := by
  rw [derivativeEqPow_2, A]
  ring

theorem derivativeIdentity_27 : (-976625000 * 𝐗 ^ 6 - 22786250 * 𝐗 ^ 4 - 1041650 * 𝐗 ^ 2 + 244109376) * B +
    (122078125 * 𝐗 ^ 7 + 1627500 * 𝐗 ^ 5 + 65100 * 𝐗 ^ 3 - 122075521 * 𝐗) * derivative B = 244109376 := by
  rw [derivativeEqPow_3, B]
  ring

theorem isUnitValuationSubring : IsUnit (244109376 : valuationSubringInProof_15[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr isUnitValuationSubring_2

theorem isCoprimeDerivative : IsCoprime B (derivative B) := isCoprimeInProof_5 isUnitValuationSubring derivativeIdentity_27

theorem valuationSubringEqPow : A.map valuationSubringInProof_15.subtype = 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 := by
  simp [A]

theorem valuationSubringSubtype : (A.map valuationSubringInProof_15.subtype).Separable := by
  rw [Polynomial.Separable, valuationSubringEqPow]
  refine isCoprimeInProof_5 (u := -62504 * 𝐗 ^ 6 + 130150 * 𝐗 ^ 4 + 6508750 * 𝐗 ^ 2 + 244109376)
    (v := 7813 * 𝐗 ^ 7 - 65100 * 𝐗 ^ 5 - 1627500 * 𝐗 ^ 3 - 40695313 * 𝐗) (w := 6102734400)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [derivativeEqPow_5]
  ring

theorem coeffEqOne_3 : A.coeff 8 = 1 := by
  have := monicInProof_8
  rw [Monic, leadingCoeff, natDegreeIdentity_2] at this
  exact this

theorem coeffEqOne_4 : B.coeff 0 = 1 := by
  rw [← reverseEqB, coeff_zero_reverse]
  exact monicInProof_8

theorem coeffIdentity_65 : A.coeff 0 = 25 := by
  simp [A, coeff_X_pow]

theorem coeffEqZero_15 : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem idealMembership_3 : (𝐗 : valuationSubringInProof_15[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := isUnitValuationSubring.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗),
    w * (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, derivativeEqMul_2, ← mul_assoc, hw, one_mul]

theorem formallyUnramifiedLocalization : Algebra.FormallyUnramified valuationSubringInProof_15 (valuationSubringInProof_15[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId valuationSubringInProof_15 _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ idealMembership_3

theorem aevalIdentity_13 (k : Type) [Field k] [Algebra valuationSubringInProof_15 k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) derivativeEqMul_2
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (244109376 : valuationSubringInProof_15[X])) := isUnitValuationSubring.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end Arithmetic.Parshin.ValuationIdentityCondition
