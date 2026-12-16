module

public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Polynomial

private theorem dDvdDiscr {g : ℤ[X]} (hg : g.Monic) (hdegImpl : 0 < g.natDegree)
    {d k : ℤ} (h₁ : d ∣ g.eval k) (h₂ : d ∣ g.derivative.eval k) : d ∣ g.discr := by
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant g g.derivative le_rfl
    (natDegree_derivative_le g) (Or.inl hdegImpl.ne')
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp hdegImpl)
  have logHeightLeFinrank := congrArg (eval k) hab
  simp only [eval_add, eval_mul, eval_C] at logHeightLeFinrank
  have hd : d ∣ resultant g g.derivative g.natDegree (g.natDegree - 1) :=
    logHeightLeFinrank ▸ dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
  rw [hres, hg.leadingCoeff, mul_one] at hd
  exact ((isUnit_neg_one.pow _).dvd_mul_left).mp hd

theorem hpPrime : MonicNatDegreeCondition_13 := by
  intro r f g k y hg hdegImpl _ hfr hgf hfg hfy rEqZero p hp hpg hpD
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hLamIdentity_19 : ¬ (p : ℤ) ∣ g.derivative.eval k := fun h =>
    hpD (dDvdDiscr hg (by omega) hpg h)
  obtain ⟨φ, hAdjoinEqBy, hHomogeneousIdentity_2⟩ :
      ∃ φ ∈ UniqueFactorizationMonoid.factors g, (p : ℤ) ∣ φ.eval k := by
    have h := eval_dvd (x := k) (UniqueFactorizationMonoid.factors_prod hg.ne_zero).symm.dvd
    rw [eval_multiset_prod] at h
    obtain ⟨a, ha, hpa⟩ := hp'.exists_mem_multiset_dvd (hpg.trans h)
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨φ, hφ, hpa⟩
  have hUniqueFactorizationMonoidIdentity := UniqueFactorizationMonoid.irreducible_of_factor φ hAdjoinEqBy
  obtain ⟨ψ, rfl⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hAdjoinEqBy
  have hHwIdentity : ¬ (p : ℤ) ∣ ψ.eval k := fun h => hLamIdentity_19 <| by
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hHomogeneousIdentity_2 _)
  have hφψ : IsRelPrime φ ψ :=
    hUniqueFactorizationMonoidIdentity.isRelPrime_iff_not_dvd.mpr fun h => hHwIdentity (hHomogeneousIdentity_2.trans (eval_dvd h))
  have hValueEqZero_26 : f ≠ 0 := by rintro rfl; simp at rEqZero
  obtain ⟨u, h, hAevalIdentity_29, rfl⟩ := WfDvdMonoid.max_power_factor hValueEqZero_26 hUniqueFactorizationMonoidIdentity
  have hPowEqBy_606 : h ∣ ψ ^ r := by
    rw [mul_pow] at hfg
    exact ((hUniqueFactorizationMonoidIdentity.isRelPrime_iff_not_dvd.mpr hAevalIdentity_29).symm.pow_right).dvd_of_dvd_mul_left
      ((dvd_mul_left h _).trans hfg)
  have hSubalgebraIdentity_7 : ψ ∣ h := (hφψ.symm.pow_right (n := u)).dvd_of_dvd_mul_left
    ((dvd_mul_left ψ φ).trans hgf)
  have listHeightLog : h ≠ 0 := by rintro rfl; simp at rEqZero
  have hConstantCoeffEqZero : φ ≠ 0 := hUniqueFactorizationMonoidIdentity.ne_zero
  have finsuppSingle_54 : ψ ≠ 0 := by rintro rfl; simp at hdegImpl
  have hNatDegreeEqBy_17 : 0 < φ.natDegree := by
    by_contra! h0
    have hlc := hg.leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff, Nat.le_zero.mp h0] at hlc
    exact hUniqueFactorizationMonoidIdentity.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0), isUnit_C]
      exact .of_mul_eq_one _ hlc)
  have hu : 1 ≤ u := by
    by_contra! hu0
    obtain rfl : u = 0 := by omega
    exact hAevalIdentity_29 (by simpa using (dvd_mul_right φ ψ).trans hgf)
  have hNatDegreeLeOfDvdIdentity := natDegree_le_of_dvd hSubalgebraIdentity_7 listHeightLog
  rw [natDegree_mul hConstantCoeffEqZero finsuppSingle_54] at hdegImpl
  rw [natDegree_mul (pow_ne_zero _ hConstantCoeffEqZero) listHeightLog, natDegree_pow] at hfr
  have valueNeZero_14 : u < r := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  rw [eval_mul]
  refine dvd_mul_of_dvd_left ?_ _
  by_contra hp2
  rw [eval_mul, eval_pow] at rEqZero hfy
  have hCommRingCatIdentity : φ.eval k ≠ 0 := fun h0 => by simp [h0, zero_pow (by omega : u ≠ 0)] at rEqZero
  have hhk : h.eval k ≠ 0 := right_ne_zero_of_mul rEqZero
  have hy : y ≠ 0 := ne_zero_pow (by omega) (hfy ▸ rEqZero)
  have hvImpl : padicValInt p (φ.eval k) = 1 := by
    have h1 := (padicValInt_dvd_iff 1 _).mp (by simpa using hHomogeneousIdentity_2)
    have h2 := mt (padicValInt_dvd_iff 2 _).mpr hp2
    omega
  have hDegIdentity_2 : padicValInt p (h.eval k) = 0 :=
    padicValInt.eq_zero_of_not_dvd fun hd => hHwIdentity (hp'.dvd_of_dvd_pow (hd.trans (by
      simpa using eval_dvd (x := k) hPowEqBy_606)))
  have hpowImpl (a : ℤ) (n : ℕ) : padicValInt p (a ^ n) = n * padicValInt p a := by
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  have hvalImpl := congrArg (padicValInt p) hfy
  rw [padicValInt.mul (pow_ne_zero _ hCommRingCatIdentity) hhk, hpowImpl, hpowImpl, hvImpl, hDegIdentity_2] at hvalImpl
  obtain h0 | h0 := (padicValInt p y).eq_zero_or_pos
  · rw [h0, mul_zero] at hvalImpl
    omega
  · nlinarith

end Corollaries
