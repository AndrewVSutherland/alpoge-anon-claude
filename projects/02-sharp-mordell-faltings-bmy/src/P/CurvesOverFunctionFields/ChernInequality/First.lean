import P.CurvesOverFunctionFields.ChernInequality.ASubmodule

noncomputable section

namespace Arithmetic.Parshin.PowBoundAddBoundLamSqLeData

open Module

theorem first : AppendCondition := by
  intro hW K W N _ _ _ _ _ Z hZImpl A hA η hη
  have : Module.Finite K W := hZImpl.fin
  obtain ⟨C, hC0Impl, hC⟩ := hW K W N Z hZImpl (finrank K W)
  set n : ℝ := (finrank K W : ℝ) with hn
  have hn0Impl : 0 ≤ n := Nat.cast_nonneg _
  have mulNonneg_5 : ∀ A' A'' : Submodule K W, A' ≤ A'' → 0 ≤ finrankLeMinpoly A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_mono h
    simp only [finrankLeMinpoly]; linarith
  have hAEqBy_2 : ∀ A' A'' : Submodule K W, A' < A'' → 1 ≤ finrankLeMinpoly A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) + 1 ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_lt_finrank_of_lt h
    simp only [finrankLeMinpoly]; linarith
  have finrankBound_2 : ∀ A' A'' : Submodule K W, finrankLeMinpoly A' A'' ≤ n := by
    intro A' A''
    have h1 : (finrank K A'' : ℝ) ≤ n := by
      rw [hn]; exact_mod_cast Submodule.finrank_le A''
    have h2 : (0 : ℝ) ≤ finrank K A' := Nat.cast_nonneg _
    simp only [finrankLeMinpoly]; linarith
  have hSubmodule_6 : ∀ A' : Submodule K W, finrankLeMinpoly A' A' = 0 := by intro A'; simp [finrankLeMinpoly]
  have hSubmodule_8 : ∀ A' : Submodule K W, ringHomEqSupport Z 0 A' A' = 0 := by intro A'; simp [ringHomEqSupport]
  have adjoinEqPow : ∀ A' A'' : Submodule K W,
      ringHomEqSupport Z 0 A' A'' = Z.B Z.H (Z.c A'') - Z.B Z.H (Z.c A') := by
    intro A' A''; simp [ringHomEqSupport, map_sub]
  set d : ℝ := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c A) with hd
  have hd0Impl : 0 ≤ d := by have := hZImpl.pos A; linarith
  have curBound : ∀ A'', ringHomEqSupport Z 0 A A'' ≤ d := by
    intro A''; rw [adjoinEqPow]; have := hZImpl.pos A''; linarith
  set S : Set ℝ := (fun A'' => ringHomEqSupport Z 0 A A'' / finrankLeMinpoly A A'') '' {A'' | A < A''} with hS
  have hAtop : A < ⊤ := lt_top_iff_ne_top.mpr hA
  have hSneImpl : S.Nonempty := ⟨_, ⊤, hAtop, rfl⟩
  have hBddAboveEqBy : BddAbove S := by
    refine ⟨d, ?_⟩
    rintro x ⟨A'', hAEqLeTrans, rfl⟩
    have h1 := hAEqBy_2 A A'' hAEqLeTrans
    rw [div_le_iff₀ (by linarith)]
    have := curBound A''
    nlinarith
  set μs := sSup S with hμs
  have hByIdentity_378 : 0 ≤ μs := by
    have h1 : ringHomEqSupport Z 0 A ⊤ / finrankLeMinpoly A ⊤ ∈ S := ⟨⊤, hAtop, rfl⟩
    have h2 := le_csSup hBddAboveEqBy h1
    have h3 : 0 ≤ ringHomEqSupport Z 0 A ⊤ / finrankLeMinpoly A ⊤ := by
      apply div_nonneg
      · rw [adjoinEqPow]; exact hd0Impl
      · exact mulNonneg_5 A ⊤ le_top
    linarith
  have hallImpl : ∀ A'', A ≤ A'' → ringHomEqSupport Z 0 A A'' ≤ μs * finrankLeMinpoly A A'' := by
    intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [hSubmodule_8, hSubmodule_6]; simp
    · have h1 : ringHomEqSupport Z 0 A A'' / finrankLeMinpoly A A'' ∈ S := ⟨A'', h', rfl⟩
      have h2 := le_csSup hBddAboveEqBy h1
      have h3 := hAEqBy_2 A A'' h'
      exact (div_le_iff₀ (by linarith)).mp h2
  set η' : ℝ := min (η / (n + 1)) (min 1 (η / (C * n ^ 4 + 1))) with existsCongr
  have shortInProof_3 : 0 ≤ C * n ^ 4 := by positivity
  have hSubalgebraEqDivPos : 0 < η' := by
    simp only [existsCongr, lt_min_iff]
    refine ⟨by positivity, by norm_num, by positivity⟩
  have hInvMulCancelIdentity : η' * (n + 1) ≤ η := by
    have : η' ≤ η / (n + 1) := min_le_left _ _
    rwa [le_div_iff₀ (by linarith)] at this
  have hLeTransIdentity_105 : η' ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hPowEqBy_362 : η' * (C * n ^ 4 + 1) ≤ η := by
    have : η' ≤ η / (C * n ^ 4 + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have hAInProof_11 : η' ≤ η := by nlinarith
  obtain ⟨x, ⟨A₁, hA₁, rfl⟩, hx⟩ :=
    exists_lt_of_lt_csSup hSneImpl (show μs - η' < μs by linarith)
  have hr1 := hAEqBy_2 A A₁ hA₁
  set μ := ringHomEqSupport Z 0 A A₁ / finrankLeMinpoly A A₁ with hμ
  have hx' : μs - η' < μ := hx
  have hMulIdentity_228 : ringHomEqSupport Z 0 A A₁ = μ * finrankLeMinpoly A A₁ := by
    rw [hμ, div_mul_cancel₀]; linarith
  have hLeTransIdentity_61 : μ ≤ μs := by
    have := hallImpl A₁ hA₁.le
    rw [hμ, div_le_iff₀ (by linarith)]; exact this
  refine ⟨A₁, μ, hA₁, hMulIdentity_228, by linarith, ?_, ?_, ?_⟩
  · intro A'' h
    have h1 := hallImpl A'' h
    have h2 := mulNonneg_5 A A'' h
    nlinarith
  · intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [hSubmodule_8, hSubmodule_6]; simp
    · have hAEqLeTrans : A ≤ A'' := le_trans hA₁.le h
      have h1 := hallImpl A'' hAEqLeTrans
      have h2 : ringHomEqSupport Z 0 A₁ A'' = ringHomEqSupport Z 0 A A'' - ringHomEqSupport Z 0 A A₁ := by
        rw [adjoinEqPow, adjoinEqPow, adjoinEqPow]; ring
      have h3 : finrankLeMinpoly A₁ A'' = finrankLeMinpoly A A'' - finrankLeMinpoly A A₁ := by simp only [finrankLeMinpoly]; ring
      have h4 := hAEqBy_2 A₁ A'' h'
      have h5 := finrankBound_2 A A₁
      rw [h2, hMulIdentity_228]
      have h6Impl : (μs - μ) * finrankLeMinpoly A A₁ ≤ η' * n := by
        apply mul_le_mul (by linarith) h5 (by linarith) hSubalgebraEqDivPos.le
      have h7 : (η - η') * 1 ≤ (η - η') * finrankLeMinpoly A₁ A'' :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have h8Impl : (η - η') * finrankLeMinpoly A₁ A'' ≤ (μ + η - μs) * finrankLeMinpoly A₁ A'' :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h9Impl : μs * finrankLeMinpoly A A'' = μs * finrankLeMinpoly A₁ A'' + μs * finrankLeMinpoly A A₁ := by rw [h3]; ring
      nlinarith
  · have hhyp : ∀ A'', A ≤ A'' → A'' ≤ A₁ →
        finrankLeMinpoly A A₁ * ringHomEqSupport Z 0 A A'' ≤ finrankLeMinpoly A A'' * ringHomEqSupport Z 0 A A₁ + η' * n ^ 2 := by
      intro A'' h1 h2
      have g1 := hallImpl A'' h1
      have g2 := mulNonneg_5 A A'' h1
      have continuousLinearMapInProof := finrankBound_2 A A''
      have subgroupInProof_2 := finrankBound_2 A A₁
      have decayLog : finrankLeMinpoly A A₁ * ringHomEqSupport Z 0 A A'' ≤ finrankLeMinpoly A A₁ * (μs * finrankLeMinpoly A A'') :=
        mul_le_mul_of_nonneg_left g1 (by linarith)
      have liftExistsNatGe : μs * finrankLeMinpoly A A₁ ≤ ringHomEqSupport Z 0 A A₁ + η' * finrankLeMinpoly A A₁ := by
        rw [hMulIdentity_228]; nlinarith
      have impLieMem : finrankLeMinpoly A A'' * (μs * finrankLeMinpoly A A₁) ≤ finrankLeMinpoly A A'' * (ringHomEqSupport Z 0 A A₁ + η' * finrankLeMinpoly A A₁) :=
        mul_le_mul_of_nonneg_left liftExistsNatGe g2
      have subDep_3 : finrankLeMinpoly A A'' * finrankLeMinpoly A A₁ ≤ n * n :=
        mul_le_mul continuousLinearMapInProof subgroupInProof_2 (by linarith) hn0Impl
      have finrankPosTransLe : η' * (finrankLeMinpoly A A'' * finrankLeMinpoly A A₁) ≤ η' * (n * n) :=
        mul_le_mul_of_nonneg_left subDep_3 hSubalgebraEqDivPos.le
      nlinarith
    have key := hC 0 (η' * n ^ 2) le_rfl (by positivity) A A₁ hA₁.le (finrankBound_2 A A₁) hhyp
    have e1 : C * (η' * n ^ 2) ^ 2 ≤ η' * (C * n ^ 4) := by
      have : C * (η' * n ^ 2) ^ 2 = η' * (η' * (C * n ^ 4)) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ hSubalgebraEqDivPos.le
      nlinarith
    simp only [mul_zero, zero_mul, add_zero] at key
    nlinarith

end Arithmetic.Parshin.PowBoundAddBoundLamSqLeData
