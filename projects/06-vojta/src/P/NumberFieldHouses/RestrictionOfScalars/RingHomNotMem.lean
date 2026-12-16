import P.NumberFieldHouses.RestrictionOfScalars.XEqZero

noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem ringHomNotMem (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.finrankBound ⟨P, τ⟩) ^ 2 := by
  intro hP
  have hmapImpl : (RingHom.ker (Pair.finrankBound ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, WittVectorSubfieldCarrier.idealIffCoeff]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hmapImpl 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : WittVectorSubfieldCarrier P).coeff 0 = 0 :=
    (WittVectorSubfieldCarrier.idealIffCoeff P _).mp (Ideal.mem_span_singleton_self _)
  have hNeInProof : ((P : ℕ) : WittVectorSubfieldCarrier P) ≠ 0 :=
    WittVector.p_nonzero (P : ℕ) _
  have honeImpl : ((P : ℕ) : WittVectorSubfieldCarrier P) * w = 1 := by
    refine (mul_left_cancel₀ hNeInProof ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (WittVectorSubfieldCarrier.isUnitIffCoeff P _).mp (IsUnit.of_mul_eq_one _ honeImpl) hz

end Arithmetic.AllDegreesForm
