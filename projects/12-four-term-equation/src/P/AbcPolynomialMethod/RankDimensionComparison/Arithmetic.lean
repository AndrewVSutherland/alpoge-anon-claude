import P.AbcPolynomialMethod.RankDimensionComparison.ComputableComparisonConstant

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)

theorem totInProof (h1 : ArithmeticConstantFamilyCondition_5) (h2 : ArithmeticConstantFamilyCondition_11) (h3 : ArithmeticConstantFamilyCondition_4) (h4 : ArithmeticConstantFamilyCondition_9) (h5 : ArithmeticConstantFamilyCondition_10) (h6Impl : ArithmeticConstantFamilyCondition_6)
    (h7 : ArithmeticConstantFamilyCondition_13) (h8Impl : ArithmeticConstantFamilyCondition_8) (h9Impl : ArithmeticConstantFamilyCondition) (h10Impl : ArithmeticConstantFamilyCondition_2) (h11Impl : ArithmeticConstantFamilyCondition_3) (h12 : ArithmeticConstantFamilyCondition_7) : DepMaxCondition := by
  have polynomialMvPolynomial_3 : VolumeRealCondition := h1
  have caImpl : DepVolumeCondition := h3 polynomialMvPolynomial_3
  have cl : DepPtsCondition := h4 polynomialMvPolynomial_3
  have la : DepElimInrCondition := h5 polynomialMvPolynomial_3
  have cn : DepGeneralPositionCondition := h6Impl la
  have tot : DepDepConditionCondition_4 := h7 caImpl
  have basInProof : DepDepConditionCondition_7 := h8Impl cl
  have existsAlgebraicIndepOnInjective : DepMaxCondition_2 := h9Impl tot basInProof
  have lt : DepDepConditionCondition_2 := h10Impl existsAlgebraicIndepOnInjective la cn
  have lc : DepDepConditionCondition_3 := h11Impl existsAlgebraicIndepOnInjective tot cn
  have gen : DepDepConditionCondition_6 := @h2
  intro ι _ _ dep
  exact h12 @gen @lt @lc @existsAlgebraicIndepOnInjective @tot dep

theorem arithmeticInProof_351 (h0 : G.DepPrimeNeZeroDepData) (h1 : ArithmeticConstantFamilyCondition_5) (h2 : ArithmeticConstantFamilyCondition_11) (h3 : ArithmeticConstantFamilyCondition_4) (h4 : ArithmeticConstantFamilyCondition_9) (h5 : ArithmeticConstantFamilyCondition_10) (h6Impl : ArithmeticConstantFamilyCondition_6)
    (h7 : ArithmeticConstantFamilyCondition_13) (h8Impl : ArithmeticConstantFamilyCondition_8) (h9Impl : ArithmeticConstantFamilyCondition) (h10Impl : ArithmeticConstantFamilyCondition_2) (h11Impl : ArithmeticConstantFamilyCondition_3) (h12 : ArithmeticConstantFamilyCondition_7) (h13 : CardMaxSqrtCondition)
    (depCondition_6 : DepCondition_14) (depInProof_131 : MaxMinMaxCondition) (expInProof_148 : ArithmeticConstantFamilyCondition_12) (depInProof_132 : ComparisonConstantComputable) (memComplSingletonIff_4 : ComputableComparisonConstant) : Arithmetic.E.ComputableMonotoneCondition_3 := by
  have hzeroDep_2 : DepMaxCondition := totInProof h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl h11Impl h12
  have hnum : ComparisonConstantMaxCondition := expInProof_148 depInProof_131
  refine ⟨comparisonConstantDiagonal, memComplSingletonIff_4, fun a c hac => depInProof_132 _ _ _ _ _ _ (Nat.pow_le_pow_left hac 2) hac hac, ?_⟩
  intro ι _ _ dep n k hNeInProof hDepPos_3 hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hNeInProof) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeInProof
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  haveI : Nonempty (PrimePowerModules.WittCoordinatePolynomials.elimInr dep) := by
    obtain ⟨l⟩ := hNeInProof
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ eighthPowerGapRatio dep := Fintype.card_pos
  have hbkImpl : eighthPowerGapRatio dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : PrimePowerModules.WittCoordinatePolynomials.elimInr dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc eighthPowerGapRatio dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hordImpl : ∀ β : PrimePowerModules.WittCoordinatePolynomials.elimInr dep, PrimePowerModules.WittCellGeometry.fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, polynomialInProof_120⟩ := depInProof_131.2 (eighthPowerGapRatio dep) k hk
  obtain ⟨hC0Impl, -⟩ := depInProof_131.1 (eighthPowerGapRatio dep) hb1
  obtain ⟨-, hN, hAF, hFInProof_2, hIntermediateFieldIdentity_2⟩ := hnum (eighthPowerGapRatio dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ maxSqrt (eighthPowerGapRatio dep) n (minMax_2 (eighthPowerGapRatio dep) k) := (hnum (eighthPowerGapRatio dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hvImpl, par⟩ := h13 (PrimePowerModules.WittCoordinatePolynomials.elimInr dep) (PrimePowerModules.WittCellGeometry.fIff dep) n
    (minMax_2 (eighthPowerGapRatio dep) k) hε0 hDep_5 hn1 hordImpl
  have core := depCondition_6 h0 dep n k hNeInProof hDepPos_3 hk (maxInProof_15 (eighthPowerGapRatio dep)) (minMax_2 (eighthPowerGapRatio dep) k) hε0 hC0Impl (hzeroDep_2 dep) hSubMemPow hDep_5 polynomialInProof_120
    (maxSqrt (eighthPowerGapRatio dep) n (minMax_2 (eighthPowerGapRatio dep) k)) (maxSqrt_2 (eighthPowerGapRatio dep) n (minMax_2 (eighthPowerGapRatio dep) k))
    (maxMaxSqrt (eighthPowerGapRatio dep) n (minMax_2 (eighthPowerGapRatio dep) k)) (maxMaxSqrt_2 (eighthPowerGapRatio dep) n (minMax_2 (eighthPowerGapRatio dep) k)) hA hvImpl par
  have hmono : (comparisonConstant (eighthPowerGapRatio dep) n k : ℝ) ≤ comparisonConstantDiagonal k := by
    exact_mod_cast depInProof_132 _ _ _ _ _ _ hbkImpl hn le_rfl
  refine ⟨⟨maxSqrt (eighthPowerGapRatio dep) n (minMax_2 (eighthPowerGapRatio dep) k), minMax_2 (eighthPowerGapRatio dep) k, hA, hε0⟩, hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show minMax_2 (eighthPowerGapRatio dep) k / maxSqrt (eighthPowerGapRatio dep) n (minMax_2 (eighthPowerGapRatio dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstantDiagonal k : ℝ) * (minMax_2 (eighthPowerGapRatio dep) k / maxSqrt (eighthPowerGapRatio dep) n (minMax_2 (eighthPowerGapRatio dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hIntermediateFieldIdentity_2.trans hmono).trans hσ
    obtain ⟨hl, hZModIdentity_6⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hZModIdentity_6⟩
    calc (1 : ℝ) ≤ comparisonConstant (eighthPowerGapRatio dep) n k * (maxMaxSqrt (eighthPowerGapRatio dep) n (minMax_2 (eighthPowerGapRatio dep) k) / 2) := hFInProof_2
      _ ≤ comparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end Arithmetic.E.ConstantFamily
