module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.PrimeDiscrEqCard
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.SurjectiveEqIdeal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ZeroFreeHalfPlane.Field

section underInProof_2
variable {L : Type} [Field L] [NumberField L]

theorem zModIdentity_138 {P : Nat.Primes} (hG : ValuationCondition L P) {𝔓 : Ideal (𝓞 L)} (hIdealMembership : 𝔓.IsPrime)
    (hN : Ideal.absNorm 𝔓 = (P : ℕ)) :
    ∃ fractionRingAlgebraMap : ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n), (∀ n, RingHom.ker (fractionRingAlgebraMap n) = 𝔓 ^ n) ∧
      ∀ (n : ℕ) (a : 𝓞 L), (((fractionRingAlgebraMap (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = fractionRingAlgebraMap n a := by
  have hPp : (P : ℕ).Prime := P.2
  have : Fact (P : ℕ).Prime := ⟨hPp⟩
  have hmem : (((P : ℕ) : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h0 := Ideal.absNorm_mem 𝔓
    rw [hN] at h0
    exact_mod_cast h0
  have hIdealIdentity_48 : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hPp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hPp)).isMaximal (by simpa using hPp.ne_zero)
  have hle : Ideal.span {((P : ℕ) : ℤ)} ≤ 𝔓.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap]
    simpa using hmem
  have hunder : Ideal.span {((P : ℕ) : ℤ)} = 𝔓.under ℤ :=
    hIdealIdentity_48.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ 𝔓)) hle
  have hoverImpl : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := ⟨hIdealMembership, ⟨hunder⟩⟩
  have := isMaximalInProof hPp hoverImpl
  have := hoverImpl.2
  have hf : 𝔓.inertiaDeg ℤ = 1 := by
    have h := absNormEqInertiaDeg hoverImpl
    rw [hN] at h
    exact (Nat.pow_eq_self_iff hPp.one_lt).1 h.symm
  have hq := fun n : ℕ => ZeroFreeHalfPlane.Field.surjectiveEqIdeal (L := L) (P : ℕ) hG 𝔓 hf n
  let e : ∀ n : ℕ, (𝓞 L ⧸ 𝔓 ^ n) ≃+* ZMod ((P : ℕ) ^ n) := fun n =>
    ((RingHom.quotientKerEquivOfSurjective (hq n).1).symm.trans
      (Ideal.quotEquivOfEq (by rw [(hq n).2]; norm_cast))).trans
      (Int.quotientSpanNatEquivZMod ((P : ℕ) ^ n))
  refine ⟨fun n => (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)), fun n => ?_, ?_⟩
  · ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  · intro n x
    have hc : (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))).comp
        ((e (n + 1)).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ (n + 1)))) =
        (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)) := by
      ext y
      obtain ⟨k, hk⟩ := (hq (n + 1)).1 (Ideal.Quotient.mk _ y)
      have hxk : y - (k : 𝓞 L) ∈ 𝔓 ^ (n + 1) := by
        rw [← Ideal.Quotient.eq, ← hk]
        simp
      have hPowEqIdeal : y - (k : 𝓞 L) ∈ 𝔓 ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) hxk
      have h1 : Ideal.Quotient.mk (𝔓 ^ (n + 1)) y = Ideal.Quotient.mk (𝔓 ^ (n + 1)) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 hxk
      have h2 : Ideal.Quotient.mk (𝔓 ^ n) y = Ideal.Quotient.mk (𝔓 ^ n) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 hPowEqIdeal
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, h1, h2, map_intCast]
    have := congrArg (fun f => f x) hc
    simp only [RingHom.comp_apply, ZMod.castHom_apply] at this
    simp only [RingHom.comp_apply]
    rw [← this, ZMod.cast_eq_val]

theorem valuationCondition_8 {P : Nat.Primes} (hP : (P : ℕ) ∈ identityFrobeniusPrimes L) : ValuationCondition L P := by
  obtain ⟨_, h1⟩ := hP
  unfold frobeniusWeight at h1
  split_ifs at h1 with hc
  · exact hc.2
  · exact absurd h1 zero_ne_one

theorem idealIdentity_25 {P : Nat.Primes} (hP : (P : ℕ) ∈ identityFrobeniusPrimes L) {𝔓 : Ideal (𝓞 L)}
    (hIdealMembership : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L)) : Ideal.absNorm 𝔓 = (P : ℕ) :=
  (idealEqDiscr hP hIdealMembership).1

end underInProof_2

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

def zMod_157 (submoduleAddSubmonoid : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ submoduleAddSubmonoid, ValuationCondition L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) (P : Nat.Primes) (hP : P ∈ submoduleAddSubmonoid)
    (n : ℕ) : 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  (zModIdentity_138 (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose n

def valuationConditionZMod (submoduleAddSubmonoid : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ submoduleAddSubmonoid, ValuationCondition L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) : PairMemDomUpperData L :=
  { w with
    submoduleAddSubmonoid := submoduleAddSubmonoid
    valuationCondition := fun P hP => (h P hP).1
    ι := fun P hP => (ZMod.castHom (dvd_pow_self (P : ℕ) one_ne_zero) (AlgebraicClosureZMod P)).comp (zMod_157 submoduleAddSubmonoid 𝔓 h P hP 1)
    primesZMod := zMod_157 submoduleAddSubmonoid 𝔓 h
    primesInProof_2 := fun P hP n a => (zModIdentity_138 (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.2 n a
    hPrimesZModIdentity := fun P hP a => by
      simp only [RingHom.comp_apply, ZMod.castHom_apply]
      exact ZMod.cast_eq_val _ }

variable (submoduleAddSubmonoid : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
  (h : ∀ P ∈ submoduleAddSubmonoid, ValuationCondition L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ))

@[simp] theorem underEq_2 : (w.valuationConditionZMod submoduleAddSubmonoid 𝔓 h).toSubmoduleMaskElimMaskData = w.toSubmoduleMaskElimMaskData := rfl

@[simp] theorem algebraMapIdentity_246 : (w.valuationConditionZMod submoduleAddSubmonoid 𝔓 h).algebraMapInProof = w.algebraMapInProof := rfl

@[simp] theorem underEq : (w.valuationConditionZMod submoduleAddSubmonoid 𝔓 h).m0 = w.m0 := rfl

@[simp] theorem derivationIdentity_66 : (w.valuationConditionZMod submoduleAddSubmonoid 𝔓 h).derivationInProof = w.derivationInProof := rfl

@[simp] theorem underEq_3 : (w.valuationConditionZMod submoduleAddSubmonoid 𝔓 h).submoduleAddSubmonoid = submoduleAddSubmonoid := rfl

theorem ringHomEqPow (P : Nat.Primes) (hP : P ∈ submoduleAddSubmonoid) (n : ℕ) :
    RingHom.ker ((w.valuationConditionZMod submoduleAddSubmonoid 𝔓 h).primesZMod P hP n) = 𝔓 P ^ n :=
  (zModIdentity_138 (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.1 n

theorem powIff_4 {P : Nat.Primes} (hP : P ∈ submoduleAddSubmonoid) (n : ℕ) (a : 𝓞 L) :
    (w.valuationConditionZMod submoduleAddSubmonoid 𝔓 h).fractionRingAlgebraMap P n a = 0 ↔ a ∈ 𝔓 P ^ n := by
  have hP' : P ∈ (w.valuationConditionZMod submoduleAddSubmonoid 𝔓 h).submoduleAddSubmonoid := hP
  rw [← ringHomEqPow w submoduleAddSubmonoid 𝔓 h P hP n, RingHom.mem_ker]
  simp only [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP']
  rfl

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
