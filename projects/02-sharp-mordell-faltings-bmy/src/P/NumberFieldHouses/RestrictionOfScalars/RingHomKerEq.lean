import P.NumberFieldHouses.RestrictionOfScalars.XEqZero
import P.NumberFieldHouses.RestrictionOfScalars.RingHomNotMem

noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private theorem powDivisibility_23 {R : Type*} [CommRing R] (p k : ℕ) (hk : 1 ≤ k) {x y : R}
    (h : (p : R) ^ k ∣ x - y) : (p : R) ^ (k + 1) ∣ x ^ p - y ^ p := by
  have h1 : (p : R) ∣ x - y := (dvd_pow_self _ (by omega)).trans h
  have h2 := mul_dvd_mul h (dvd_geom_sum₂_self h1)
  rw [← geom_sum₂_mul, pow_succ, mul_comm _ (x - y)]
  exact h2

omit [NumberField 𝔽] in
private theorem ringHomMembership_3 (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) :
    ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker (Pair.finrankBound ⟨P, τ⟩) := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _

private theorem powMemRingHom (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) (a : 𝓞 𝔽) :
    ∃ y, a - y ^ (P : ℕ) ∈ RingHom.ker (Pair.finrankBound ⟨P, τ⟩) := by
  set 𝔭 := RingHom.ker (Pair.finrankBound ⟨P, τ⟩)
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := ringHomMembership_3 P τ
  have hNeInProof : 𝔭 ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hP
    exact P.2.ne_zero (by exact_mod_cast hP)
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := 𝔭.finiteQuotientOfFreeOfNeBot hNeInProof
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  obtain ⟨z, hz⟩ := surjective_frobenius (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) (Ideal.Quotient.mk 𝔭 a)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨y, ?_⟩
  rw [← Ideal.Quotient.eq, map_pow, ← hz, frobenius_def]

theorem ringHomKerEq (P : Nat.Primes) (τ τ' : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P) (h : ∀ a, (τ a).coeff 0 = (τ' a).coeff 0) :
    τ = τ' := by
  set 𝔭 := RingHom.ker (Pair.finrankBound ⟨P, τ⟩)
  have hcoeff : ∀ x y : WittVectorSubfieldCarrier P, (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := fun x y =>
    map_sub (WittVector.constantCoeff) x y
  have hmem : ∀ m, m ∈ 𝔭 ↔ (τ m).coeff 0 = 0 := fun m => Iff.rfl
  have hdvd : ∀ m ∈ 𝔭, ((P : ℕ) : WittVectorSubfieldCarrier P) ∣ τ' m := fun m hm => by
    rw [← Ideal.mem_span_singleton, WittVectorSubfieldCarrier.idealIffCoeff, ← h m]
    exact (hmem m).1 hm
  obtain ⟨s, hs, hsmImpl⟩ : ∃ s ∉ 𝔭, ∀ m ∈ 𝔭, ∃ z, s * m = (P : ℕ) * z := by
    have hle : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 :=
      (Ideal.span_singleton_le_iff_mem _).2 (ringHomMembership_3 P τ)
    obtain ⟨J, hJImpl⟩ := Ideal.dvd_iff_le.2 hle
    have hPair : ¬ J ≤ 𝔭 := fun hJpImpl => ringHomNotMem P τ (by
      have h1 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := hJImpl ▸ Ideal.mem_span_singleton_self _
      rw [sq]
      exact Ideal.mul_mono_right hJpImpl h1)
    obtain ⟨s, hsJImpl, hs⟩ := Set.not_subset.1 hPair
    refine ⟨s, hs, fun m hm => ?_⟩
    have h1 : m * s ∈ Ideal.span {((P : ℕ) : 𝓞 𝔽)} := hJImpl ▸ Ideal.mul_mem_mul hm hsJImpl
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
    exact ⟨z, by rw [mul_comm s, ← hz, mul_comm]⟩
  have hunit : IsUnit (τ s) := (WittVectorSubfieldCarrier.isUnitIffCoeff P _).2 fun h0 => hs ((hmem s).2 h0)
  have key : ∀ k : ℕ, ∀ a, ((P : ℕ) : WittVectorSubfieldCarrier P) ^ (k + 1) ∣ τ a - τ' a := by
    intro k
    induction k with
    | zero =>
      intro a
      rw [zero_add, pow_one, ← Ideal.mem_span_singleton, WittVectorSubfieldCarrier.idealIffCoeff, hcoeff, h,
        sub_self]
    | succ k ih =>
      have hm : ∀ m ∈ 𝔭, ((P : ℕ) : WittVectorSubfieldCarrier P) ^ (k + 1 + 1) ∣ τ m - τ' m := by
        intro m hm
        obtain ⟨z, hz⟩ := hsmImpl m hm
        have h1 : ((P : ℕ) : WittVectorSubfieldCarrier P) ^ (k + 1 + 1) ∣ τ s * τ m - τ' s * τ' m := by
          rw [← map_mul, ← map_mul, hz, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub,
            pow_succ' _ (k + 1)]
          exact mul_dvd_mul_left _ (ih z)
        have h2 : ((P : ℕ) : WittVectorSubfieldCarrier P) ^ (k + 1 + 1) ∣ (τ s - τ' s) * τ' m := by
          rw [pow_succ]
          exact mul_dvd_mul (ih s) (hdvd m hm)
        have h3 : τ s * (τ m - τ' m) = (τ s * τ m - τ' s * τ' m) - (τ s - τ' s) * τ' m := by ring
        have h4 := dvd_sub h1 h2
        rw [← h3] at h4
        exact hunit.dvd_mul_left.1 h4
      intro a
      obtain ⟨y, hy⟩ := powMemRingHom P τ a
      have e : τ a - τ' a = (τ y ^ (P : ℕ) - τ' y ^ (P : ℕ)) +
          (τ (a - y ^ (P : ℕ)) - τ' (a - y ^ (P : ℕ))) := by
        simp only [map_sub, map_pow]
        ring
      rw [e]
      exact dvd_add (powDivisibility_23 _ _ (by omega) (ih y)) (hm _ hy)
  refine RingHom.ext fun a => sub_eq_zero.1 (WittVectorSubfieldCarrier.xEqZero_25 P _ fun k => ?_)
  exact (pow_dvd_pow _ k.le_succ).trans (key k a)

end Arithmetic.AllDegreesForm
