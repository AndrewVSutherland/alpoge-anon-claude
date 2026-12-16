module
public import P.BombieriLangHeights.ExplicitHeights.ExceptionalDistinct
public import P.BombieriLangHeights.ExplicitHeights.PairAlgebraicIndependentCondition

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairConditionValuationCondition

open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

theorem exceptionalDistinctOneNeZero_2 (hF : PairLiftCondition) (G : ℕ → ℕ) (h : RegularCondition G) :
    PairAlgebraicIndependentCondition_3 := by
  intro P m f _ differentiableOnEqExp hind
  obtain ⟨g, T, hb, hfr⟩ := hF P m 0 (P.n + 1) f differentiableOnEqExp
  obtain ⟨U, _, hU⟩ := exceptionalDistinct P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb hfr hind F _ (specialisesInProof P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end Arithmetic.ExplicitHeights.PairConditionValuationCondition
