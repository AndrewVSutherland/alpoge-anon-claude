import P.CurvesOverFunctionFields.ChernInequality.ASubmodule

noncomputable section

namespace Arithmetic.Parshin.PowBoundAddBoundLamSqLeData

open Module

namespace valuationIdentity_5

theorem instConjActToConjAct (h x y a μ η r1 R G g : ℝ) (hη : 0 < η) (hOneBound_22 : η ≤ 1)
    (ha : 0 ≤ a) (hr1 : 1 ≤ r1) (hR : r1 ≤ R) (hG : G = μ * r1 + g) (hg : 0 ≤ g)
    (hABound_4 : μ ≤ a) (hμ : -η ≤ μ) (hx : h * r1 * x ≤ η + (μ * r1) ^ 2)
    (hy : h * y ≤ (μ + η) * g) :
    h * (x + y) ≤ a * G + η * (1 + R * (a + 1) + G + R) := by
  have h1 : h * x ≤ η + μ ^ 2 * r1 := by
    by_cases hc : h * x ≤ μ ^ 2 * r1
    · linarith
    · replace hc := (not_le.mp hc)
      have hc' : 0 ≤ h * x - μ ^ 2 * r1 := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hr1) hc']
  have h2 : μ ^ 2 ≤ a * μ + η * (a + η) := by
    have hAddIdentity_16 : 0 ≤ η * (a + η) := by positivity
    by_cases hm : 0 ≤ μ
    · nlinarith [mul_nonneg hm (sub_nonneg.2 hABound_4)]
    · replace hm := (not_le.mp hm)
      have e1 : -μ ≤ η := by linarith
      have e2 : a - μ ≤ a + η := by linarith
      have e3Impl : 0 ≤ a - μ := by linarith
      nlinarith [mul_le_mul e1 e2 e3Impl hη.le]
  have hr0 : 0 ≤ r1 := by linarith
  have h3 : μ ^ 2 * r1 ≤ a * μ * r1 + R * (η * (a + η)) := by
    have hAddIdentity_16 : 0 ≤ η * (a + η) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 hr0, mul_le_mul_of_nonneg_right hR hAddIdentity_16]
  have h4 : (μ + η) * g ≤ a * g + η * g := by nlinarith [mul_le_mul_of_nonneg_right hABound_4 hg]
  have h5 : η * g ≤ η * (G + η * R) := by
    have : g ≤ G + η * R := by nlinarith [mul_le_mul_of_nonneg_left hR hη.le]
    exact mul_le_mul_of_nonneg_left this hη.le
  have hR0Impl : 0 ≤ R := by linarith
  have h6Impl : η * (η * R) ≤ η * R := by
    have : η * R ≤ R := by nlinarith [mul_le_mul_of_nonneg_right hOneBound_22 hR0Impl]
    nlinarith [mul_le_mul_of_nonneg_left this hη.le]
  have h7 : R * (η * (a + η)) ≤ η * (R * (a + 1)) := by
    have : a + η ≤ a + 1 := by linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hR0Impl hη.le)
    nlinarith
  nlinarith

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

theorem totalDegreeLeA (Z : NumberFieldLogHeightCondition K W N) (A A₁ : Submodule K W) :
    ringHomEqSupport Z 0 A ⊤ = ringHomEqSupport Z 0 A A₁ + ringHomEqSupport Z 0 A₁ ⊤ := by
  simp only [ringHomEqSupport, map_sub, zero_mul, add_zero]
  ring

theorem topNonneg_3 (Z : NumberFieldLogHeightCondition K W N) (hZImpl : Z.ModelCondition) (A : Submodule K W) :
    0 ≤ ringHomEqSupport Z 0 A ⊤ := by
  have := hZImpl.pos A
  simp only [ringHomEqSupport, map_sub, zero_mul, add_zero]
  linarith

theorem rangeEqIdeal (hI : CardCarrier) (hF : ForAllDataSubmoduleCondition) (Z : NumberFieldLogHeightCondition K W N) (hZImpl : Z.ModelCondition) :
    ∀ k : ℕ, ∀ A : Submodule K W, finrank K W - finrank K A = k → ∀ a : ℝ,
      (∀ A'', A ≤ A'' → ringHomEqSupport Z 0 A A'' ≤ a * finrankLeMinpoly A A'') →
        Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * ringHomEqSupport Z 0 A ⊤ := by
  have := hZImpl.fin
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A hk a hA
  by_cases htop : A = ⊤
  · subst htop
    simp [ringHomEqSupport]
  obtain ⟨_, hs, -, -⟩ := hI K W N Z hZImpl
  have hlt : A < ⊤ := lt_top_iff_ne_top.2 htop
  have hFinrankIdentity_6 : finrank K A < finrank K (⊤ : Submodule K W) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hR1 : 1 ≤ finrankLeMinpoly A (⊤ : Submodule K W) := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Nat.succ_le_of_lt hFinrankIdentity_6
    simp only [finrankLeMinpoly]
    linarith
  have hG0Impl := topNonneg_3 Z hZImpl A
  have ha : 0 ≤ a := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have h1 := hA ⊤ le_top
    have := mul_neg_of_neg_of_pos hneg (by linarith : (0 : ℝ) < finrankLeMinpoly A ⊤)
    linarith
  set R := finrankLeMinpoly A (⊤ : Submodule K W) with hSubmoduleConditionEqMaxSubmodule
  set G := ringHomEqSupport Z 0 A ⊤ with hGdef
  set CutOutInWeightContainsSpecial : ℝ := 1 + R * (a + 1) + G + R with hKc
  have hK : 0 < CutOutInWeightContainsSpecial := by
    have : 0 ≤ R * (a + 1) := by positivity
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  set η := min 1 (ε / CutOutInWeightContainsSpecial) with antidiagonalTupleInProof_5
  have hη : 0 < η := lt_min one_pos (div_pos hε hK)
  have hOneBound_22 : η ≤ 1 := min_le_left _ _
  have hKBound_6 : η * CutOutInWeightContainsSpecial ≤ ε := by
    have : η ≤ ε / CutOutInWeightContainsSpecial := min_le_right _ _
    exact (le_div_iff₀ hK).1 this
  obtain ⟨A₁, μ, hA₁, torsionPoints, hμ, -, hupImpl, hdisc⟩ := hF K W N Z hZImpl A htop η hη
  have hFinrankEqSubmodule : finrank K A < finrank K A₁ := Submodule.finrank_lt_finrank_of_lt hA₁
  have hfin2 : finrank K A₁ ≤ finrank K W := Submodule.finrank_le A₁
  have hr1 : 1 ≤ finrankLeMinpoly A A₁ := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K A₁ := by
      exact_mod_cast Nat.succ_le_of_lt hFinrankEqSubmodule
    simp only [finrankLeMinpoly]
    linarith
  have hrR : finrankLeMinpoly A A₁ ≤ R := by
    have : (finrank K A₁ : ℝ) ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Submodule.finrank_mono (le_top : A₁ ≤ ⊤)
    simp only [hSubmoduleConditionEqMaxSubmodule, finrankLeMinpoly]
    linarith
  have hihImpl := ih (finrank K W - finrank K A₁) (by omega) A₁ rfl (μ + η) hupImpl
  have hABound_4 : μ ≤ a := by
    have h1 := hA A₁ hA₁.le
    rw [torsionPoints] at h1
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hidx := hs 0 le_rfl (Z.c A₁ - Z.c A)
  simp only [mul_zero, zero_mul, add_zero] at hidx
  have hTotalDegreeEqBy : Z.B Z.H (Z.c A₁ - Z.c A) = μ * finrankLeMinpoly A A₁ := by
    rw [← torsionPoints]
    simp only [ringHomEqSupport, zero_mul, add_zero]
  rw [hTotalDegreeEqBy] at hidx
  have hx : Z.B Z.H Z.H * finrankLeMinpoly A A₁ * (Z.ch A₁ - Z.ch A) ≤ η + (μ * finrankLeMinpoly A A₁) ^ 2 := by
    simp only [metricStrictBound] at hdisc
    nlinarith
  have hg0 := topNonneg_3 Z hZImpl A₁
  have hRangeEqBy_4 : G = μ * finrankLeMinpoly A A₁ + ringHomEqSupport Z 0 A₁ ⊤ := by
    rw [hGdef, totalDegreeLeA Z A A₁, torsionPoints]
  have key := instConjActToConjAct (Z.B Z.H Z.H) (Z.ch A₁ - Z.ch A) (Z.ch ⊤ - Z.ch A₁) a μ η (finrankLeMinpoly A A₁) R G
    (ringHomEqSupport Z 0 A₁ ⊤) hη hOneBound_22 ha hr1 hrR hRangeEqBy_4 hg0 hABound_4 hμ hx hihImpl
  have : Z.ch A₁ - Z.ch A + (Z.ch ⊤ - Z.ch A₁) = Z.ch ⊤ - Z.ch A := by ring
  rw [this] at key
  linarith

end valuationIdentity_5

theorem valuationIdentity_5 : CardCarrierCondition := by
  intro hI hF K W N _ _ _ _ _ Z hZImpl A a hA
  exact valuationIdentity_5.rangeEqIdeal hI hF Z hZImpl _ A rfl a hA

end Arithmetic.Parshin.PowBoundAddBoundLamSqLeData
