import P.NumberFieldHouses.RestrictionOfScalars.PowIdentity
import P.NumberFieldHouses.RestrictionOfScalars.FinrankIdentity

namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

section
variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem valueEqZero_787 (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (hpmImpl : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) : A.localImageDefectENNReal p (matrixInProof_293 ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := mulEqAdd_20 E S p hx hy0
  rw [← hy, eNNRealIdentity_6 E S p hm, padicValInt.eq_zero_of_not_dvd hpmImpl] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem powEqMul_36 (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.localImageDefectENNReal p (matrixInProof_293 ω ι (x ^ k)) (E.st.e ι S) = k * A.localImageDefectENNReal p (matrixInProof_293 ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := eNNRealIdentity_6 E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, mulEqAdd_20 E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem charPrime : ArithmeticAllDegreesFormCondition_48 := by
  intro char uniformMordellCountSharpEqRoot A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι a) (E.st.e ι S) = _
  have hw : A.IsStepGenerated (E.st.e ι S) := (uniformMordellCountSharpEqRoot A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have hd0Impl : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have hLogEqLogPos_8 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, hMem_24, hβ⟩ := powIdentity_101 (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have filterInProof_54 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := valueEqZero_787 E S ℓ filterInProof_54 hm hMem_24 hβ
  have hPowNePowNeZero_5 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have hMMembership : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.localImageDefectENNReal p (matrixInProof_293 ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine valueEqZero_787 E S p hα0 hPowNePowNeZero_5 ?_ hMMembership
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have hNormEqBy_20 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := hMMembership
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank,
      pow_mul]
  have hNormEqBy_23 : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 hNormEqBy_20
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 hNormEqBy_23
  have hElimEqWithZero : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have hNormEqPow_2 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have hLogIdentity_40 : normFinrank α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [normFinrank, intLogHeight, hNormEqPow_2, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)), Real.log_pow]
  have hτ := finrankIdentity_17 E S char hw hα0
  rw [ArithmeticGaussianGeometry.globalImageDefect, tsum_eq_single ℓ (fun p hp => by rw [ArithmeticGaussianGeometry.toRealIdentity, tα p hp, ENNReal.toReal_zero, mul_zero]),
    ArithmeticGaussianGeometry.toRealIdentity, hLogIdentity_40] at hτ
  have hα' : (A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι α) (E.st.e ι S)).toReal = j * FiniteMassSubmoduleSystem.rank S := by
    field_simp at hτ
    nlinarith [hτ]
  have hpowImpl := powEqMul_36 E S ℓ ha h
  rw [hab, mulEqAdd_20 E S ℓ hα0 filterInProof_54, tβ, add_zero] at hpowImpl
  have hRealEqTrue : (h : ℝ) * (A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι a) (E.st.e ι S)).toReal = j * FiniteMassSubmoduleSystem.rank S := by
    rw [← hα', hpowImpl, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hMulMemO : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank]
    exact hMem_24 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have hNormNeNormNeZeroIff : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hvImpl : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 filterInProof_54), hElimEqWithZero,
      padicValInt.eq_zero_of_not_dvd hMulMemO, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.localImageDefectENNReal ℓ (matrixInProof_293 ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * FiniteMassSubmoduleSystem.rank S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast hvImpl
    apply mul_left_cancel₀ hh'.ne'
    rw [hRealEqTrue, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (topDistinct E S hw ℓ a)]

end Arithmetic.AllDegreesForm
