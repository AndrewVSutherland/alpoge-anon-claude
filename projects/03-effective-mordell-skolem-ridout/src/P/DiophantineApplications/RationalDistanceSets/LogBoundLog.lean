module

public import P.DiophantineApplications.RationalDistanceSets.LiftCondition3
import P.DiophantineApplications.RationalDistanceSets.MulHeightEqExp

public section

namespace Corollaries.RationalDistanceSets

open AbcStatement Corollaries.IsSquareCosphericalTheory

private lemma zEqAdd_3 {K : Type} [Field K] {a b c z : K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hzcImpl : z ≠ c) :
    z = c + (c - b) / (mvPolynomialGtBit a b c z * ((a - b) / (a - c)) - 1) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hAddLeA : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hCoeffDistinct_2 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hZModEqSpan : z - c ≠ 0 := sub_ne_zero.mpr hzcImpl
  have hw : mvPolynomialGtBit a b c z * ((a - b) / (a - c)) - 1 = (c - b) / (z - c) := by
    unfold mvPolynomialGtBit
    field_simp
    ring
  rw [hw, div_div_cancel₀ hCoeffDistinct_2]
  ring

theorem logBoundLog : GenusConditionPlaceCondition := by
  intro K _ _ a b c z hab hac hbc hzcImpl
  set w := mvPolynomialGtBit a b c z
  set v := w * ((a - b) / (a - c))
  have hvImpl := mulLeAdd_2 w ((a - b) / (a - c))
  have hd := logBound_11 (a - b) (a - c)
  have hv1 : ht (v - 1) ≤ ht v + Real.log 2 := by
    simpa [singleIdentity_7] using subLeLog v 1
  have hq : ht ((c - b) / (v - 1)) ≤ ht (c - b) + ht (v - 1) := logBound_11 _ _
  have hz : ht z ≤ ht c + ht ((c - b) / (v - 1)) + Real.log 2 := by
    rw [zEqAdd_3 hab hac hbc hzcImpl]
    exact addLeLog_2 _ _
  have hab' := subLeLog a b
  have hAddLeA := subLeLog a c
  have hCoeffDistinct_2 := subLeLog c b
  have ha := valueNonneg_2 a
  have hb := valueNonneg_2 b
  have hc := valueNonneg_2 c
  have differentiableOnEqExp := Real.log_two_lt_d9
  linarith

end Corollaries.RationalDistanceSets
