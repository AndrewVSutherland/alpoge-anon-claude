import P.PointedCurveHeights.FunctionFieldModels.SchemeSetting
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.BGtDiscr

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field
open GenusImpl GenusImpl.NormalForms

theorem bGtImage : ArithmeticCondition_517 := by
  classical
  intro bGt image placeDistinct g r ε B hg h0 h1 form F E K _ _ _ _ _ _ _ j S hr genusImpl t good m hm
  obtain ⟨aevalEqAlgebraMap, reduce⟩ := placeDistinct F K g j hg genusImpl t
  have hpos : 0 < small g := by unfold small; positivity
  have hT : {w : FinitePlace F | w (small g) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hpos.ne')
  have key := image E m _ _ (form F E hr _ (S ∪ hT.toFinset) aevalEqAlgebraMap (fun w hw => by
    rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact reduce w (not_not.mp hw.2) (good w hw.1)) m hm)
  have hsum : primeSum ((S ∪ hT.toFinset : Finset _) : Set (FinitePlace F)) ≤
      primeSum (S : Set (FinitePlace F)) + r * small g := by
    have hu := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
      S.finite_toSet hT
    have hi := (bGt.1 F (S ∩ {w : FinitePlace F | w (small g) ≠ 1}) ∅).1
    have hb := CosSinDistCondition.NumberFieldIsIntegralCondition_2.finitePlaceLeFinrank (small g) hpos hT
    have hl : (finrank ℚ F : ℝ) * Real.log (small g) ≤ r * small g :=
      mul_le_mul (Nat.cast_le.mpr hr) (Real.log_le_self (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
        (Nat.cast_nonneg _)
    rw [Finset.coe_union, Set.Finite.coe_toFinset]
    unfold primeSum at hi hb ⊢
    linarith
  intro n η a b h₁ h₂ h₃ h₄ h₅
  refine (key n η a b h₁ h₂ h₃ h₄ h₅).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : (0 : ℝ) ≤ r * small g := by positivity
  nlinarith

end Arithmetic.MilnorWood.Field
