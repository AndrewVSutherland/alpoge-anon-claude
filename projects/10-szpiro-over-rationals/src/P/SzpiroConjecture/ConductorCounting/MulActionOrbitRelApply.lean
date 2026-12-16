module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds WeierstrassCurve

private theorem isUnitInProof_91 {A B A' B' d n : ℤ} (hred : PrimeCondition A' B')
    (hcop : IsCoprime d n) (h4 : d ^ 4 * A = n ^ 4 * A') (h6Impl : d ^ 6 * B = n ^ 6 * B') :
    IsUnit d := by
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have hNatDegreeLeAdd : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
  have hpn : IsCoprime (p : ℤ) n := hcop.of_isCoprime_of_dvd_left hNatDegreeLeAdd
  refine hred p hp ⟨(hpn.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left ?_,
    (hpn.pow (m := 6) (n := 6)).dvd_of_dvd_mul_left ?_⟩
  · rw [← h4]; exact (pow_dvd_pow_of_dvd hNatDegreeLeAdd 4).mul_right A
  · rw [← h6Impl]; exact (pow_dvd_pow_of_dvd hNatDegreeLeAdd 6).mul_right B

private theorem powEqOne_31 {d : ℤ} (hd : IsUnit d) : d ^ 4 = 1 := by
  rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, Int.isUnit_sq hd, one_pow]

private theorem powEqOne_45 {d : ℤ} (hd : IsUnit d) : d ^ 6 = 1 := by
  rw [show d ^ 6 = (d ^ 2) ^ 3 by ring, Int.isUnit_sq hd, one_pow]

private theorem aIdentity_128 {A B A' B' : ℤ} (hred : PrimeCondition A B)
    (primeCondition_25 : PrimeCondition A' B') (C : VariableChange ℚ)
    (hC : C • shortWeierstrass A' B' = shortWeierstrass A B) : A = A' ∧ B = B' := by
  have h₁ := congrArg WeierstrassCurve.a₁ hC
  have h₂ := congrArg WeierstrassCurve.a₂ hC
  have h₃ := congrArg WeierstrassCurve.a₃ hC
  have h₄ := congrArg WeierstrassCurve.a₄ hC
  have h₆ := congrArg WeierstrassCurve.a₆ hC
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, shortWeierstrass] at h₁ h₂ h₃ h₄ h₆
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have hs : C.s = 0 := by simpa [hu] using h₁
  have hr : C.r = 0 := by simpa [hu, hs] using h₂
  have ht : C.t = 0 := by simpa [hu, hr] using h₃
  set v : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hA : (A : ℚ) = v ^ 4 * A' := by simpa [hr, hs, ht] using h₄.symm
  have hB : (B : ℚ) = v ^ 6 * B' := by simpa [hr, hs, ht] using h₆.symm
  have hvImpl : v * v.den = v.num := Rat.mul_den_eq_num v
  have h4 : (v.den : ℤ) ^ 4 * A = v.num ^ 4 * A' := by
    have : (v.den : ℚ) ^ 4 * A = (v.num : ℚ) ^ 4 * A' := by
      rw [hA, ← hvImpl]; ring
    exact_mod_cast this
  have h6Impl : (v.den : ℤ) ^ 6 * B = v.num ^ 6 * B' := by
    have : (v.den : ℚ) ^ 6 * B = (v.num : ℚ) ^ 6 * B' := by
      rw [hB, ← hvImpl]; ring
    exact_mod_cast this
  have hcop : IsCoprime (v.den : ℤ) v.num :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using v.reduced.symm.gcd_eq_one)
  have hd := isUnitInProof_91 primeCondition_25 hcop h4 h6Impl
  have hn := isUnitInProof_91 hred hcop.symm h4.symm h6Impl.symm
  rw [powEqOne_31 hd, powEqOne_31 hn] at h4
  rw [powEqOne_45 hd, powEqOne_45 hn] at h6Impl
  exact ⟨by simpa using h4, by simpa using h6Impl⟩

theorem mulActionOrbitRelApply : PrimeConditionWeierstrassCurve := by
  intro A B A' B' hred primeCondition_25 h
  obtain ⟨C, hC⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  exact aIdentity_128 hred primeCondition_25 C hC

end Corollaries.ConductorCount
