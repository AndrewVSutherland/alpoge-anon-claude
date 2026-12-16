module

public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

public section

namespace Corollaries

open AbcStatement Nat

private lemma gcdLeNatAbs_3 (hradImpl : NaturalRadicalCondition) (hprim : PrimeNaturalRadicalCondition) {b : ℤ} {n : ℕ}
    (hb : b ≠ 0) (hnb : (n ! : ℤ) + b ≠ 0) :
    naturalRadicalNatAbs ((n ! : ℤ) / (Int.gcd (n ! : ℤ) b : ℤ) * (b / (Int.gcd (n ! : ℤ) b : ℤ)) *
        (-((n ! : ℤ) + b) / (Int.gcd (n ! : ℤ) b : ℤ))) ≤
      4 ^ n * b.natAbs * naturalRadicalNatAbs ((n ! : ℤ) + b) := by
  obtain ⟨hmul, -, hle, hdvd⟩ := hradImpl
  set g : ℤ := (Int.gcd (n ! : ℤ) b : ℤ)
  have hfac : ((n ! : ℤ) / g).natAbs ∣ n ! :=
    Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd (Int.gcd_dvd_left _ _))
  have hb' : (b / g).natAbs ∣ b.natAbs :=
    Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd (Int.gcd_dvd_right _ _))
  have hc : (-((n ! : ℤ) + b) / g).natAbs ∣ ((n ! : ℤ) + b).natAbs := by
    rw [← Int.natAbs_neg ((n ! : ℤ) + b)]
    exact Int.natAbs_dvd_natAbs.mpr
      (Int.ediv_dvd_of_dvd (dvd_neg.mpr (dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _))))
  have h1 : naturalRadical ((n ! : ℤ) / g).natAbs ≤ 4 ^ n :=
    hprim _ n (ne_zero_of_dvd_ne_zero n.factorial_ne_zero hfac) fun p hp hpd ↦
      (hp.dvd_factorial).mp (hpd.trans hfac)
  have h2 : naturalRadical (b / g).natAbs ≤ b.natAbs :=
    (hdvd _ _ hb' (Int.natAbs_ne_zero.mpr hb)).trans (hle _ (Int.natAbs_pos.mpr hb))
  have h3 : naturalRadical (-((n ! : ℤ) + b) / g).natAbs ≤ naturalRadical ((n ! : ℤ) + b).natAbs :=
    hdvd _ _ hc (Int.natAbs_ne_zero.mpr hnb)
  simp only [naturalRadicalNatAbs, Int.natAbs_mul]
  set c : ℤ := -((n ! : ℤ) + b)
  calc _ ≤ naturalRadical (((n ! : ℤ) / g).natAbs * (b / g).natAbs) * naturalRadical (c / g).natAbs := hmul _ _
    _ ≤ naturalRadical ((n ! : ℤ) / g).natAbs * naturalRadical (b / g).natAbs * naturalRadical (c / g).natAbs :=
        Nat.mul_le_mul_right _ (hmul _ _)
    _ ≤ _ := by gcongr

theorem hprimFactorialNeZero : FactorialConditionCondition_7 := by
  intro hradImpl hprim ε K hε hE b n hb hnb
  have hfac : (n ! : ℤ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have key := hE (n ! : ℤ) b (-((n ! : ℤ) + b)) (by ring) hfac hb (neg_ne_zero.mpr hnb)
  have hR := gcdLeNatAbs_3 hradImpl hprim hb hnb
  have hlowImpl : (n ! : ℝ) ≤ ((max |(n ! : ℤ)| (max |b| |-((n ! : ℤ) + b)|) : ℤ) : ℝ) := by
    have : (n ! : ℤ) ≤ max |(n ! : ℤ)| (max |b| |-((n ! : ℤ) + b)|) :=
      (le_abs_self _).trans (le_max_left _ _)
    exact_mod_cast this
  have hg : (Int.gcd (n ! : ℤ) b : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Nat.gcd_le_right _ (Int.natAbs_pos.mpr hb)
  have hpos : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  set g : ℤ := (Int.gcd (n ! : ℤ) b : ℤ)
  set R : ℝ := (naturalRadicalNatAbs ((n ! : ℤ) / g * (b / g) * (-((n ! : ℤ) + b) / g)) : ℝ) with hSubmoduleConditionEqMaxSubmodule
  have hK : 0 ≤ K := by
    by_contra! hK
    have : K * (Int.gcd (n ! : ℤ) b : ℝ) * R ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hK.le (by positivity))
        (Real.rpow_nonneg (by positivity) (1 + ε))
    linarith [hlowImpl.trans key]
  have hR' : R ≤ (4 : ℝ) ^ n * |(b : ℝ)| * naturalRadicalNatAbs ((n ! : ℤ) + b) := by
    rw [hSubmoduleConditionEqMaxSubmodule, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hR
  calc (n ! : ℝ) ≤ _ := hlowImpl.trans key
    _ ≤ _ := by gcongr

end Corollaries
