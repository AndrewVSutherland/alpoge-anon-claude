module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.ExistsPrimeAddOrderOfDvdCardAbsTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem padicValIntEqF_2 [IsDedekindDomain O] (ω : Module.Basis D ℤ O) (P : Nat.Primes)
    (𝔓 : Ideal O) [𝔓.IsPrime] (f : ℕ) (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f) (a : O) (ha1Impl : a ∈ 𝔓)
    (ha2Impl : a ∉ 𝔓 ^ 2) (ha : ∀ idealInProof_68 : Ideal O, idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → a ∉ idealInProof_68) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  classical
  haveI : Module.Free ℤ O := Module.Free.of_basis ω
  haveI : Module.Finite ℤ O := Module.Finite.of_basis ω
  haveI : Infinite O := Module.Free.infinite ℤ O
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha2Impl (Ideal.zero_mem _)
  have hIdealEqPow : Ideal.absNorm 𝔓 = (P : ℕ) ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact hcard
  have hByIdentity_201 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := Ideal.absNorm_mem 𝔓
    rw [hIdealEqPow, Nat.cast_pow] at h
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance f h
  have hle : Ideal.span {a} ≤ 𝔓 := (Ideal.span_singleton_le_iff_mem _).2 ha1Impl
  obtain ⟨J, hJImpl⟩ := Ideal.dvd_iff_le.2 hle
  have haJ : a ∈ 𝔓 * J := by
    rw [← hJImpl]
    exact Ideal.mem_span_singleton_self a
  have hJ0Impl : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.mem_bot] at haJ
    exact ha0 haJ
  have hcop : J ⊔ Ideal.span {((P : ℕ) : O)} = ⊤ := by
    by_contra hNeInProof
    obtain ⟨Q, hQ, hleInProof⟩ := Ideal.exists_le_maximal _ hNeInProof
    have isCoprimeIdeal_4 : J ≤ Q := le_trans le_sup_left hleInProof
    have hPQ : ((P : ℕ) : O) ∈ Q :=
      hleInProof (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    by_cases hQIdentity_3 : Q = 𝔓
    · apply ha2Impl
      have h1 : 𝔓 * J ≤ 𝔓 * 𝔓 := Ideal.mul_mono_right (hQIdentity_3 ▸ isCoprimeIdeal_4)
      rw [pow_two]
      exact h1 haJ
    · have haJImpl : a ∈ J := by
        rw [mul_comm] at haJ
        exact Ideal.mul_le_left haJ
      exact ha Q hQ.isPrime hPQ hQIdentity_3 (isCoprimeIdeal_4 haJImpl)
  have hPrimeNatAbs : ¬ (P : ℕ) ∣ Ideal.absNorm J := by
    intro hdvd
    have hfin : Finite (O ⧸ J) :=
      (Ideal.absNorm_ne_zero_iff J).1 (fun h => hJ0Impl (Ideal.absNorm_eq_zero_iff.1 h))
    letI : Fintype (O ⧸ J) := Fintype.ofFinite _
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (P : ℕ) hdvd
    have hpx : (P : ℕ) • x = 0 := by
      rw [← hx]
      exact addOrderOf_nsmul_eq_zero x
    obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul] at hpx
    have h1 : (1 : O) ∈ J ⊔ Ideal.span {((P : ℕ) : O)} := by
      rw [hcop]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hx0 : x0 ∈ J := by
      have e : x0 = y * x0 + c * (((P : ℕ) : O) * x0) := by
        calc x0 = (y + c * ((P : ℕ) : O)) * x0 := by rw [hyz, one_mul]
          _ = y * x0 + c * (((P : ℕ) : O) * x0) := by ring
      rw [e]
      exact J.add_mem (J.mul_mem_right _ hy) (J.mul_mem_left _ hpx)
    rw [(Ideal.Quotient.eq_zero_iff_mem).2 hx0, addOrderOf_zero] at hx
    exact P.2.one_lt.ne hx
  have hN : (Algebra.norm ℤ a).natAbs = (P : ℕ) ^ f * Ideal.absNorm J := by
    rw [← Ideal.absNorm_span_singleton, hJImpl, map_mul, hIdealEqPow]
  have hJne : Ideal.absNorm J ≠ 0 := fun h => hJ0Impl (Ideal.absNorm_eq_zero_iff.1 h)
  unfold padicValInt
  rw [hN, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) hJne, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hPrimeNatAbs, add_zero]

end ZeroFreeHalfPlane.Field.ExistsPrimeAddOrderOfDvdCardAbsTheory
