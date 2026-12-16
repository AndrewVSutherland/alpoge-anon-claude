module

public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}

private lemma normBoundInProof_242 {a b : ℤ_[p]} (h : b ∣ a) : ‖a‖ ≤ ‖b‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one c)

private lemma normedFieldToAbsoluteValue (hW : IsUnitCondition_2 W) :
    CorollariesCondition_8 (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) := by
  obtain ⟨h₂, h₄, h₆, hp, h₈⟩ := hW
  simp only [CorollariesCondition_8, baseChange, map_b₂, map_b₄, map_b₆, map_b₈]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (PadicInt.isUnit_iff.mp h₂ :)
  · exact normBoundInProof_242 h₄
  · exact normBoundInProof_242 h₆
  · exact (PadicInt.norm_lt_one_iff_dvd _).mpr hp
  · exact fun h => h₈ (PadicInt.coe_eq_zero.mp h)

private lemma maxMinEqMax_2 (R : (W.baseChange ℚ_[p]).toAffine.Point) :
    maxMin (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R =
      max (min ‖R.xRep 0‖ 1) √‖W.b₈‖ := by
  simp [maxMin, baseChange, map_b₈]

private lemma rMemNonsingularPoints (hsingImpl : PrimeWeierstrassCurveCondition_15)
    (hW : IsUnitCondition_2 W) {R : (W.baseChange ℚ_[p]).toAffine.Point}
    (hR : maxMin (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R = 1) :
    R ∈ nonsingularPoints W := by
  rcases R with _ | ⟨x, y, h⟩
  · exact zeroMemNonsingularPoints W
  rw [affineIff W h]
  intro hxy
  have hx := hsingImpl p W x y hW h.1 hxy
  have hb : √‖W.b₈‖ < 1 :=
    (Real.sqrt_lt' one_pos).mpr <|
      by simpa using (PadicInt.norm_lt_one_iff_dvd _).mpr hW.2.2.2.1
  rw [maxMinEqMax_2] at hR
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hR
  exact (max_lt ((min_le_left _ _).trans_lt hx) hb).ne hR

open Classical in
theorem hsingNormedField : CorollariesCondition_373 := by
  intro hPowEqMatrix hsingImpl p _ W P Q hW
  set v := NormedField.toAbsoluteValue ℚ_[p]
  have hvImpl : IsNonarchimedean v := IsUltrametricDist.norm_add_le_max
  have hl := hPowEqMatrix ℚ_[p] v _ hvImpl (normedFieldToAbsoluteValue hW) P Q _ _ rfl rfl
  have h₈ : 0 < ‖W.b₈‖ := norm_pos_iff.mpr hW.2.2.2.2
  have hr : 0 < √‖W.b₈‖ := Real.sqrt_pos.mpr h₈
  have hpos (R : (W.baseChange ℚ_[p]).toAffine.Point) : 0 < maxMin v _ R :=
    hr.trans_le ((le_max_right _ _).trans_eq (maxMinEqMax_2 R).symm)
  have hinImpl (R : (W.baseChange ℚ_[p]).toAffine.Point) (hR : ‖R.xRep 0‖ ^ 2 ≤ ‖W.b₈‖) :
      maxMin v _ R = √‖W.b₈‖ := by
    rw [maxMinEqMax_2]
    exact max_eq_right ((min_le_left _ _).trans (Real.le_sqrt_of_sq_le hR))
  refine ⟨fun hPQ => ?_, fun hP hQ => ?_⟩
  · have hst : maxMin v _ P = maxMin v _ Q := by
      rw [maxMinEqMax_2, maxMinEqMax_2, hPQ]
    have h1 : (1 : ℝ) ∈ ({maxMin v _ (P + Q), maxMin v _ (P - Q)} : Multiset ℝ) := by
      rw [hl, hst, min_self, max_self, div_self (hpos Q).ne']
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact .inr (rMemNonsingularPoints hsingImpl hW h1.symm)
    · exact .inl (rMemNonsingularPoints hsingImpl hW h1.symm)
  · have hb : v (W.baseChange ℚ_[p]).b₈ = ‖W.b₈‖ := by simp [v, baseChange, map_b₈]
    rw [hinImpl P hP, hinImpl Q hQ, hb, min_self, max_self, div_self hr.ne', Real.mul_self_sqrt h₈.le,
      div_self h₈.ne', max_eq_right (PadicInt.norm_le_one _)] at hl
    have h1 : maxMin v _ (P - Q) ∈ ({1, 1} : Multiset  ℝ) := by
      rw [← hl]
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at h1
    exact rMemNonsingularPoints hsingImpl hW                            h1

end Corollaries
