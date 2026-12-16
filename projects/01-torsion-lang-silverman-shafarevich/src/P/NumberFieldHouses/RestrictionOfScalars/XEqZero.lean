import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition2

noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module Polynomial

private lemma WittVectorSubfieldCarrier.coeffNeZero_2 (P : Nat.Primes) {x : WittVectorSubfieldCarrier P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : WittVectorSubfieldCarrier P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero

theorem WittVectorSubfieldCarrier.idealIffCoeff (P : Nat.Primes) (x : WittVectorSubfieldCarrier P) :
    x ∈ Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)} ↔ x.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.coeff_p_zero, zero_mul]
  · intro hx
    by_cases h0 : x = 0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
    rcases m with - | m
    · rw [pow_zero, one_mul] at hx
      exact absurd hx (WittVectorSubfieldCarrier.coeffNeZero_2 P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : WittVectorSubfieldCarrier P), mul_assoc]
      exact dvd_mul_right _ _

theorem WittVectorSubfieldCarrier.isUnitIffCoeff (P : Nat.Primes) (x : WittVectorSubfieldCarrier P) : IsUnit x ↔ x.coeff 0 ≠ 0 :=
  ⟨WittVectorSubfieldCarrier.coeffNeZero_2 P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩

theorem WittVectorSubfieldCarrier.xEqZero_25 (P : Nat.Primes) (x : WittVectorSubfieldCarrier P) (h : ∀ k : ℕ, ((P : ℕ) : WittVectorSubfieldCarrier P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : WittVectorSubfieldCarrier P) ≠ 0 := WittVector.p_nonzero _ _
  have hdvd : ((P : ℕ) : WittVectorSubfieldCarrier P) ∣ (b : WittVectorSubfieldCarrier P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)

end Arithmetic.AllDegreesForm
