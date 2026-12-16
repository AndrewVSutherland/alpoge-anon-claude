module
public import P.BombieriLangHeights.ExplicitHeights.LogHeightBound
public import P.BombieriLangHeights.ExplicitHeights.MvPolynomialNeAeval

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairConditionValuationCondition

open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

theorem pairCondition_3 (hF : PairLiftCondition) (G : ℕ → ℕ) (h : RegularConditionCondition G) :
    PairCondition_4 := by
  intro P m k N f differentiableOnEqExp ε hε
  obtain ⟨g₁, T, hb₁, hLogHeight_34⟩ := hF P m k N f differentiableOnEqExp
  obtain ⟨g, q, p, hg, hb, hfr, hpb, hq, hp⟩ :=
    mvPolynomialNeAeval_5 P T m k f ⌈1 / ε⌉₊ g₁ hb₁ hLogHeight_34
  obtain ⟨U, hU⟩ := logHeightBound_20 P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb hfr hpb hp F y hy with hE | hbdImpl
  · exact absurd hE hex
  · have hLeCeilIdentity : 1 / ε ≤ (g : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hg)
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at hLeCeilIdentity
      nlinarith
    have hy0 : 0 ≤ logHeight y / finrank ℚ F :=
      div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have key : ((k : ℝ) + 1 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        (k + ε) * (logHeight y / finrank ℚ F) :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith

end Arithmetic.ExplicitHeights.PairConditionValuationCondition
