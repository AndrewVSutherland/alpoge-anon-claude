module
public import P.DiophantineApplications.SuperellipticHeights.Superelliptic
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum
public import P.DiophantineApplications.SuperellipticHeights.LogarithmicRadicalLeLogIdeal

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain Module Polynomial AbcStatement

theorem mulNeZeroLinearCombination : RelativeInequalityAtCondition_8 := by
  classical
  intro d A hA F _ _ hd S a b u v ha hb hu hvImpl huv
  set w := a * u with hw
  have hw0 : w ≠ 0 := mul_ne_zero ha hu.1
  have hw1 : w - 1 = -(b * v) := by rw [hw]; linear_combination huv
  have hw1Impl : w ≠ 1 := by
    intro h
    have : -(b * v) = 0 := by rw [← hw1, h, sub_self]
    exact mul_ne_zero hb hvImpl.1 (neg_eq_zero.mp this)
  have isUnitIdentity {x : F} (hx : x ≠ 0) {p : HeightOneSpectrum (𝓞 F)} (hp : p ∉ heightOneSpectrum x) :
      p.valuation F x = 1 := by
    by_contra h
    exact hp ((valuationIff_6 hx).mpr h)
  set T := S ∪ heightOneSpectrum a ∪ heightOneSpectrum b
  have hT : ∀ p ∉ T, p.valuation F w = 1 ∧ p.valuation F (w - 1) = 1 := by
    intro p hp
    simp only [T, Finset.mem_union, not_or] at hp
    obtain ⟨⟨hpS, hpa⟩, hpb⟩ := hp
    refine ⟨?_, ?_⟩
    · rw [hw, map_mul, isUnitIdentity ha hpa, hu.2 p hpS, one_mul]
    · rw [hw1, Valuation.map_neg, map_mul, isUnitIdentity hb hpb, hvImpl.2 p hpS, one_mul]
  have hLogarithmicRadicalEqBy : logarithmicRadical w ≤ logIdeal_2 S + 2 * ht a + 2 * ht b := by
    calc logarithmicRadical w ≤ logIdeal_2 T := logarithmicRadicalLeLogIdeal T hT
      _ ≤ logIdeal_2 (S ∪ heightOneSpectrum a) + logIdeal_2 (heightOneSpectrum b) :=
          logIdealBound _ _
      _ ≤ logIdeal_2 S + logIdeal_2 (heightOneSpectrum a) + logIdeal_2 (heightOneSpectrum b) := by
          gcongr; exact logIdealBound _ _
      _ ≤ logIdeal_2 S + 2 * ht a + 2 * ht b := by
          gcongr
          · exact logIdealLeMul a
          · exact logIdealLeMul b
  have habc := hA F hd w hw0 hw1Impl
  have hu_le : ht u ≤ ht w + ht a := by
    have : u = w / a := by rw [hw]; field_simp
    rw [this]; exact logBound_11 w a
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hNormNonnegIdentity := valueNonneg_2 a
  have hMapEqZeroIffIdentity := valueNonneg_2 b
  have h0S := logIdealNonneg S
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have hLogIdentity_33 := abs_nonneg A
  nlinarith [mul_nonneg hLogIdentity_33 hNormNonnegIdentity, mul_nonneg hLogIdentity_33 hMapEqZeroIffIdentity, mul_nonneg hLogIdentity_33 h0S]

end Corollaries
