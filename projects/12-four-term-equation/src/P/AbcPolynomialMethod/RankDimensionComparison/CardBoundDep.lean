import P.AbcPolynomialMethod.RankDimensionComparison.ArithmeticConstantFamilyCondition

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

section depInProof_174
variable {B : Type} [Fintype B]

theorem volumeBound_6 {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (CoeffEvalCondition τ c' N') ≤ volume.real (CoeffEvalCondition τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let signIdentity : Set (B → ℝ) := (fun x => x + e) ⁻¹' CoeffEvalCondition τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have hfarImpl : volume signIdentity = volume (CoeffEvalCondition τ c N) := measure_preimage_add_right _ _ _
  have consValFinOne : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : CoeffEvalCondition τ c' N' ⊆ signIdentity ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (singleLeSumMemUnivMem τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (signIdentity ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (hfarImpl ▸ volumeNeTop τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (CoeffEvalCondition τ c' N') ≤ volume.real (signIdentity ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real signIdentity + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [consValFinOne, measureReal_def, hfarImpl, measureReal_def]

theorem cardBound_305 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (coeffCondition B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have hvImpl := cardLeVolume (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

end depInProof_174

theorem valueNonneg_315 (b : ℕ) : 0 ≤ cVImpl b := by unfold cVImpl; positivity

theorem unfoldAddMul : ArithmeticConstantFamilyCondition_5 := by
  intro B _ N s hN hs hsN
  unfold cVImpl
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : coeffCondition B (N + s) ⊆ coeffCondition B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (volumeNeTop _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := volumeBound_6 (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (cardBound_305 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := volumeBound_6 (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (cardBound_305 hN hs hsN))

theorem evalBoundDep : ArithmeticConstantFamilyCondition_4 := by
  intro evalBoundInProof ι _ _ dep S
  have hC := valueNonneg_315 (eighthPowerGapRatio dep)
  have hb0Impl : (0 : ℝ) ≤ (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) := Nat.cast_nonneg _
  refine ⟨volumeLePts (ProbabilityTheoryInductionOnMinTheory.oneLeLam S) (fun _ => le_rfl) 0 _, ?_⟩
  have hN := S.valuePos_7
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.variableChangeEq ▸ S.factorialBoundValuePosLe
  have isIntegralAdjoin_72 : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) / S.P.N ≤
      (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hCardEqBy_51 : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (isIntegralAdjoin_72.trans (ProbabilityTheoryInductionOnMinTheory.cardBound_79 S))
    linarith
  refine (ptsLeVolume (ProbabilityTheoryInductionOnMinTheory.oneLeLam S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [ProbabilityTheoryInductionOnMinTheory.coeffConditionIdentity (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((evalBoundInProof (WittCoordinatePolynomials.elimInr dep) _ _ hN hb0Impl hCardEqBy_51).1.trans ?_) S.valuePos_41.le
  unfold isAdicCompleteIdeal_2
  rw [mul_assoc]
  gcongr

theorem evalBoundDep_2 : ArithmeticConstantFamilyCondition_9 := by
  intro evalBoundInProof ι _ _ dep S
  have hC := valueNonneg_315 (eighthPowerGapRatio dep)
  have hb0Impl : (0 : ℝ) ≤ (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) := Nat.cast_nonneg _
  set b : ℝ := ((Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℕ) : ℝ) with hBEqMatrix
  set s := 4 * b * S.P.Δ with hs
  have hN := S.valuePos_7
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.variableChangeEq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [ProbabilityTheoryInductionOnMinTheory.cardBound_79 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) (S.P.N - s)) ≤
      volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) :=
    volumeBound le_rfl (by linarith)
  refine ⟨volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) (S.P.N - s)),
    volumeLePts (ProbabilityTheoryInductionOnMinTheory.oneLeLam S) (fun _ => le_rfl) 0 _, measureReal_nonneg, hle, ?_⟩
  have h := (evalBoundInProof (WittCoordinatePolynomials.elimInr dep) _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : cVImpl (eighthPowerGapRatio dep) * (s / (S.P.N - s)) * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) (S.P.N - s)) ≤
      cVImpl (eighthPowerGapRatio dep) * (8 * b * S.P.ε) * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) := by gcongr
  have e : maxInProof_40 (eighthPowerGapRatio dep) = cVImpl (eighthPowerGapRatio dep) * (8 * b) := rfl
  rw [e]
  linarith

theorem evalBoundDep_3 : ArithmeticConstantFamilyCondition_10 := by
  intro evalBoundInProof ι _ _ dep S τ c hτ
  have hC := valueNonneg_315 (eighthPowerGapRatio dep)
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.factorialBoundValuePosLe]
  have hε := S.ok.ε_pos
  have cardBound_2 := (evalBoundInProof (WittCoordinatePolynomials.elimInr dep) S.P.N (4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) S.valuePos_7
    (by positivity) (by linarith [ProbabilityTheoryMeasureRealMonoTheory.cardBound_75 S, S.valuePos_7])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ / S.P.N =
      4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε := by
    rw [S.ok.variableChangeEq, div_eq_iff S.valuePos_7.ne']
    ring
  rw [ratio] at cardBound_2
  have injectiveEqAlgebraMap := mul_le_mul_of_nonneg_left cardBound_2 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (ProbabilityTheoryMeasureRealMonoTheory.volumeLeAnalyticAt_2 S)
    (show 0 ≤ cVImpl (eighthPowerGapRatio dep) * (4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) by positivity)
  have e : maxInProof_26 (eighthPowerGapRatio dep) = 8 * (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * cVImpl (eighthPowerGapRatio dep) := rfl
  rw [e]
  unfold ProbabilityTheoryMeasureRealMonoTheory.zMod_7
  linarith

theorem cardBoundDep : ArithmeticConstantFamilyCondition_6 := by
  intro cardBound_2 ι _ _ dep C₀ S t h τ c c' hτ hc
  have hC : 0 ≤ maxInProof_26 (eighthPowerGapRatio dep) := by
    unfold maxInProof_26; have := valueNonneg_315 (eighthPowerGapRatio dep); positivity
  have hε := S.ok.ε_pos
  have hl := S.analyticAtPos
  have count := mul_le_mul_of_nonneg_right (ptsLeVolume (w := fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2)
    (fun β => ProbabilityTheoryInductionOnMinTheory.oneLeLam S _) hτ.1 c S.P.N) (CompleteRankLattice.padicValRatNonneg (S.oneLeValuation t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (ProbabilityTheoryMeasureRealMonoTheory.mulBoundInProof_122 h)).2 (measureReal_nonneg (μ := volume)
    (s := CoeffEvalCondition τ (c + Fintype.card (WittCoordinatePolynomials.elimInr dep)) (S.P.N + Fintype.card (WittCoordinatePolynomials.elimInr dep))))
  have wide : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * 1 ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have isOpenMemTarget := (ProbabilityTheoryMeasureRealMonoTheory.zModBound_5 S τ hc (N₁ := S.P.N + Fintype.card (WittCoordinatePolynomials.elimInr dep)) (by linarith)).trans
    (cardBound_2 dep S τ c' hτ)
  have small : maxInProof_26 (eighthPowerGapRatio dep) * S.P.ε * S.X.analyticAtInProof S.P ≤ maxInProof_26 (eighthPowerGapRatio dep) * 1 * S.X.analyticAtInProof S.P := by
    gcongr; exact ProbabilityTheoryMeasureRealMonoTheory.oneBound_44 S
  have bound : ProbabilityTheoryMeasureRealMonoTheory.zMod_7 S τ (c + Fintype.card (WittCoordinatePolynomials.elimInr dep))
      (S.P.N + Fintype.card (WittCoordinatePolynomials.elimInr dep)) ≤ (2 + maxInProof_26 (eighthPowerGapRatio dep)) * S.X.analyticAtInProof S.P := by
    linarith [ProbabilityTheoryMeasureRealMonoTheory.zModBound S τ c']
  have injectiveEqAlgebraMap := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold maxInProof_35
  unfold ProbabilityTheoryMeasureRealMonoTheory.zMod_7 ProbabilityTheoryMeasureRealMonoTheory.logLeFinrank SubringGenEvalCanData.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith

end Arithmetic.E.ConstantFamily
