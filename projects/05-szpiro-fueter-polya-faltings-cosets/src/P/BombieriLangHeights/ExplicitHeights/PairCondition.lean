module
public import P.BombieriLangHeights.ExplicitHeights.LogHeightBound
public import P.BombieriLangHeights.ExplicitHeights.MvPolynomialNeAeval

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairConditionValuationCondition

open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

theorem pairCondition_6 (hF : PairLiftCondition) (G : ℕ → ℕ) (h : PairMvPolynomialCondition G) :
    PairCondition_3 := by
  intro P m k N f differentiableOnEqExp d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := hF P m k N f differentiableOnEqExp
  obtain ⟨g, q, p, hg, hbg, hHex_3, hp, hq, hqp⟩ :=
    mvPolynomialNeAeval_5 P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := logHeightBound_20 P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have hLeCeilIdentity : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y finiteDimensionalInProof_43 hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg hHex_3 hp hqp F y hy with hex' | hle
  · rw [finiteDimensionalInProof_43] at hex'
    exact absurd hex' hex
  · rw [finiteDimensionalInProof_43] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

end Arithmetic.ExplicitHeights.PairConditionValuationCondition
