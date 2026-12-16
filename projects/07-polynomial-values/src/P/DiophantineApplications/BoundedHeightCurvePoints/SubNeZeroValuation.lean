module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ArithmeticCondition

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField IsDedekindDomain

private theorem minLeVAdd_4 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y z : F} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : v.valuation F z ≤ v.valuation F y) : min (vAdd v x) (vAdd v y) ≤ vAdd v z := by
  have differentiableOnEqExp : (v.valuation F z).log ≤ (v.valuation F y).log :=
    (WithZero.log_le_log ((map_ne_zero _).mpr hz) ((map_ne_zero _).mpr hy)).2 h
  exact (min_le_right _ _).trans (by unfold vAdd; exact neg_le_neg differentiableOnEqExp)

theorem subNeZeroValuation : NumberFieldHeightOneSpectrum_72 := by
  intro F _ _ v x y hx hy hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hvx : v.valuation F x ≠ 0 := (map_ne_zero _).mpr hx
  have hvy : v.valuation F y ≠ 0 := (map_ne_zero _).mpr hy
  constructor
  · rcases le_total (v.valuation F x) (v.valuation F y) with h | h
    · exact minLeVAdd_4 v hy hd
        ((Valuation.map_sub _ x y).trans (max_eq_right h).le)
    · rw [min_comm]
      exact minLeVAdd_4 v hx hd
        ((Valuation.map_sub _ x y).trans (max_eq_left h).le)
  · intro hNeInProof
    have hne' : v.valuation F x ≠ v.valuation F y := fun h => hNeInProof (by unfold vAdd; rw [h])
    rcases lt_or_gt_of_ne hne' with h | h
    · have differentiableOnEqExp := (WithZero.log_lt_log hvx hvy).2 h
      rw [min_eq_right (by unfold vAdd; exact (neg_lt_neg differentiableOnEqExp).le)]
      unfold vAdd
      rw [Valuation.map_sub_eq_of_lt_right _ h]
    · have differentiableOnEqExp := (WithZero.log_lt_log hvy hvx).2 h
      rw [min_eq_left (by unfold vAdd; exact (neg_lt_neg differentiableOnEqExp).le)]
      unfold vAdd
      rw [Valuation.map_sub_eq_of_lt_left _ h]

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
