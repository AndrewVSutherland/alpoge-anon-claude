module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MinDiscrCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

theorem oneLeIffNeZeroNeZero_4 (hR : CastRingHomSeparableCondition_44) (hO : PrimeFactorsCardCondition_3) : CastRingHomSeparableCondition_40 := by
  intro f H k hsep hdegImpl hH hk d hd
  have hd1Impl : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd.ne_zero
  have hρ : (rootCountMod f (d ^ k) : ℝ) ≤
      (minDiscr_2 f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast hR f H k hsep hdegImpl hH hk d hd
  have hω : (f.natDegree : ℝ) ^ d.primeFactors.card ≤
      (arithmeticExplicitInequalities_3 f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
    have h := hO f.natDegree 100 d (by norm_num) hd1Impl
    simpa only [Nat.cast_ofNat] using h
  calc (rootCountMod f (d ^ k) : ℝ)
      ≤ (minDiscr_2 f.natDegree H k : ℝ) * (f.natDegree : ℝ) ^ d.primeFactors.card := hρ
    _ ≤ (minDiscr_2 f.natDegree H k : ℝ) * ((arithmeticExplicitInequalities_3 f.natDegree 100 : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg _)
    _ = ((minDiscr_2 f.natDegree H k * arithmeticExplicitInequalities_3 f.natDegree 100 : ℕ) : ℝ) * (d : ℝ) ^ (1 / (100 : ℝ)) := by
        push_cast; ring

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
