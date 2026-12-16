module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

public section

namespace Corollaries

open AbcStatement

private theorem mulBoundInProof_240 (h : NaturalRadicalCondition) (x y : ℤ) :
    naturalRadicalNatAbs (x * y) ≤ naturalRadicalNatAbs x * naturalRadicalNatAbs y := by
  unfold naturalRadicalNatAbs
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem natAbsDvdNatAbsNatAbsNeZeroLe (h : NaturalRadicalCondition) {x y : ℤ} (hxy : x ∣ y) (hy : y ≠ 0) :
    naturalRadicalNatAbs x ≤ naturalRadicalNatAbs y :=
  h.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hxy) (Int.natAbs_ne_zero.mpr hy)

private theorem natAbsBound_25 (h : NaturalRadicalCondition) {x : ℤ} (hx : x ≠ 0) : naturalRadicalNatAbs x ≤ x.natAbs :=
  h.2.2.1 _ (Int.natAbs_pos.mpr hx)

private theorem powLeA_4 (h : NaturalRadicalCondition) {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    naturalRadicalNatAbs ((a : ℤ) ^ n) ≤ a := by
  unfold naturalRadicalNatAbs
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (h.2.2.1 1 one_pos).trans ha
  · rw [h.2.1 _ _ hn]
    exact h.2.2.1 _ ha

private theorem xDivisibility {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

theorem gcdPowNeZero : CorollariesCondition_139 := by
  intro hradImpl ε K hε hK a b n ha hb hsum
  set c : ℤ := -((a : ℤ) ^ n + b)
  set g : ℕ := Int.gcd ((a : ℤ) ^ n) b
  have hpowImpl : (a : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : a ≠ 0))
  have hc : c ≠ 0 := neg_ne_zero.mpr hsum
  have key := hK ((a : ℤ) ^ n) b c (by ring) hpowImpl hb hc
  have hga : (g : ℤ) ∣ (a : ℤ) ^ n := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right _ _
  have hgcImpl : (g : ℤ) ∣ c := (dvd_add hga hgb).neg_right
  have hNBound_13 : g ≤ b.natAbs := Nat.gcd_le_right _ (Int.natAbs_pos.mpr hb)
  have hR : naturalRadicalNatAbs ((a : ℤ) ^ n / g * (b / g) * (c / g)) ≤
      a * b.natAbs * naturalRadicalNatAbs ((a : ℤ) ^ n + b) := by
    refine (mulBoundInProof_240 hradImpl _ _).trans (Nat.mul_le_mul ((mulBoundInProof_240 hradImpl _ _).trans
      (Nat.mul_le_mul ?_ ?_)) ?_)
    · exact (natAbsDvdNatAbsNatAbsNeZeroLe hradImpl (xDivisibility hga) hpowImpl).trans (powLeA_4 hradImpl (by omega) n)
    · refine (natAbsBound_25 hradImpl ?_).trans
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr (xDivisibility hgb)))
      exact fun h0 ↦ hb (by rw [← Int.ediv_mul_cancel hgb, h0, zero_mul])
    · refine (natAbsDvdNatAbsNatAbsNeZeroLe hradImpl (xDivisibility hgcImpl) hc).trans_eq ?_
      simp only [naturalRadicalNatAbs, c, Int.natAbs_neg]
  have finiteIndexInProof_16 : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by simp
  have hmax : (a : ℝ) ^ n ≤ ((max |(a : ℤ) ^ n| (max |b| |c|) : ℤ) : ℝ) := by
    have h : (a : ℤ) ^ n ≤ max |(a : ℤ) ^ n| (max |b| |c|) := le_max_of_le_left (le_abs_self _)
    exact_mod_cast h
  have hg' : (g : ℝ) ≤ |(b : ℝ)| := by rw [← finiteIndexInProof_16]; exact_mod_cast hNBound_13
  have hR' : (naturalRadicalNatAbs ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ≤
      (a : ℝ) * |(b : ℝ)| * naturalRadicalNatAbs ((a : ℤ) ^ n + b) := by
    rw [← finiteIndexInProof_16]; exact_mod_cast hR
  have hCoefficientNormEqMulPos : 0 < K := by
    by_contra hK0
    have : K * g * (naturalRadicalNatAbs ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hK0)
        (Nat.cast_nonneg _)) (by positivity)
    have : (0 : ℝ) < a ^ n := by positivity
    linarith
  refine hmax.trans (key.trans ?_)
  gcongr

end Corollaries
