module
public import P.BombieriLangHeights.IdealSheafHeights.ExplicitInequalities
public import P.BombieriLangHeights.ExplicitHeights.PairCondition3
public import P.BombieriLangHeights.ExplicitHeights.ExistsElim

@[expose] public section

noncomputable section
namespace Arithmetic.CharZeroIntermediateFieldCondition_4

open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.ExplicitHeights Arithmetic.ExplicitHeights.PairConditionValuationCondition

theorem pairCondition_5 (G : ℕ → ℕ) (h : ProConditionPairConditionCondition G) :
    PairCondition_4 := by
  intro P m k N f differentiableOnEqExp ε hε
  obtain ⟨g₁, T, hb₁, hLogHeight_34⟩ := existsElim P m k N f differentiableOnEqExp
  obtain ⟨g, q, p, hg, hb, -, hpb, hq, hp⟩ :=
    mvPolynomialNeAeval_5 P T m k f ⌈1 / ε⌉₊ g₁ hb₁ hLogHeight_34
  obtain ⟨U, hU⟩ := logHeightBound_20 P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb differentiableOnEqExp hpb hp F y hy with hE | hbdImpl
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

theorem pairCondition_7 (G : ℕ → ℕ) (h : ProCondition_3 G) :
    PairCondition_3 := by
  intro P m k N f differentiableOnEqExp d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := existsElim P m k N f differentiableOnEqExp
  obtain ⟨g, q, p, hg, hbg, -, hp, hq, hqp⟩ :=
    mvPolynomialNeAeval_5 P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := logHeightBound_20 P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have hLeCeilIdentity : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y finiteDimensionalInProof_43 hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg differentiableOnEqExp hp hqp F y hy with hex' | hle
  · rw [finiteDimensionalInProof_43] at hex'
    exact absurd hex' hex
  · rw [finiteDimensionalInProof_43] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

theorem exceptionalDistinctOneNeZero (G : ℕ → ℕ) (h : PairCondition_7 G) :
    PairAlgebraicIndependentCondition_3 := by
  intro P m f _ differentiableOnEqExp hind
  obtain ⟨g, T, hb, -⟩ := existsElim P m 0 (P.n + 1) f differentiableOnEqExp
  obtain ⟨U, _, hU⟩ := exceptionalDistinct P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb differentiableOnEqExp hind F _ (specialisesInProof P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end Arithmetic.CharZeroIntermediateFieldCondition_4
