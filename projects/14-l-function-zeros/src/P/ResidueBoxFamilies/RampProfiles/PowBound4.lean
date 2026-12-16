module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMatrix4
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMatrix10
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMatrix9
public import P.ResidueBoxFamilies.RampProfiles.MatrixGt3
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMatrix5
public import P.ResidueBoxFamilies.RampProfiles.MatrixIdentity
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem powBoundInProof_542 (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → MatrixInProof)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n →
    (∀ α, (a α).SubringLamCondition m 0 (logInProof_3 η)) → (∀ α, (b α).SubringLamCondition r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q₂ : ℝ) * sc.T ^ 10 ≤ q →
    (q₁' : ℝ) * sc.T ^ 10 ≤ q₁ → (q₁' : ℝ) * sc.T ^ 10 ≤ q₂ → (q₃ : ℝ) * sc.T ^ 10 ≤ q₁' → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    Real.log q ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ → 0 ≤ D → D ≤ h * sc.T → subringInProof_5 = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ neZeroSubring → 0 ≤ e → e ≤ 1 → neZeroSubring ≤ sc.T ^ (1 / 100 : ℝ) →
    NeZeroMatrixSubringBoxData w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring em →
    Nonempty (NeZeroMatrixSubringBoxData_2 w sc h η σ q q₂ q₃ a b (1 / 2) (1 / 2) (D + sc.T ^ c) (R + Θ ^ C)
      (o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card σ)) (e + ResidueFamilyEstimates.oneInProof sc 9) (3 * sc.n * Real.log sc.Y) (U - c * Real.log sc.T) (δ + ResidueFamilyEstimates.oneInProof sc 9)
      (C * δ₁ + C * em + ResidueFamilyEstimates.oneInProof sc 9) subringInProof_5 (neZeroSubring + 20) em) := by
  obtain ⟨hScIdentity_24, C₁, h₁⟩ := PowLeNamesTheory.existsNeZeroMatrix_4 hH
  obtain ⟨hPowBound_159, C₂, h₂⟩ := PowLeNamesTheory.existsNeZeroMatrix_5 hH
  obtain ⟨hArtinLSeriesLog, h₃⟩ := PowLeNamesTheory.existsNeZeroMatrix_2 hH
  obtain ⟨hSide_5, h₄⟩ := PowLeNamesTheory.matrixGt_26 hH
  obtain ⟨hPowBoundMatrix, C₅, h₅⟩ := PowLeNamesTheory.existsNeZeroMatrix_3 hH
  obtain ⟨hMatrixIdentity_240, h₆⟩ := PowLeNamesTheory.matrixIdentity_262 hH
  refine ⟨hScIdentity_24 + hPowBound_159 + hArtinLSeriesLog + hSide_5 + hPowBoundMatrix + hMatrixIdentity_240, max (max C₁ C₅) (max C₂ 1), (le_max_right C₂ 1).trans (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨diagonalInProof_6, hCBound_3⟩ := h₅ ce (by omega)
  obtain ⟨c₆, hJumpEqJumpLift⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + c₆, ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em
    x1 x2Impl powBoundInProof_2 powBoundInProof_8 valuePos_6 powBoundAddBoundLe mulLePow_7 powBoundInProof_43 powBoundInProof_63 addBound_49 powBoundInProof_88 cardBound_24 powBoundInProof_93 mulBoundInProof_31 mulLePow_18 powLeLamSubmodule submoduleBound_12 lamSubmoduleBound logLamLe_2 powBoundInProof_106 logLamLe logLeLam logBound_56 powBoundInProof_111 powBoundInProof_103 mulBoundInProof_30 lamLePow topSetoidLe powBoundValuePos powBoundValuePos_2 hPowEqOneLePow_51 powBoundValuePos_3 Y
  have H : PowLeNamesTheory.OrderReductionHypotheses ce (c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + c₆) Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁
      subringInProof_5 neZeroSubring em :=
    ⟨x1, x2Impl, powBoundInProof_2, powBoundInProof_8, valuePos_6, powBoundAddBoundLe, mulLePow_7, powBoundInProof_43, powBoundInProof_63, addBound_49, powBoundInProof_88, cardBound_24, powBoundInProof_93, mulBoundInProof_31, mulLePow_18, powLeLamSubmodule, submoduleBound_12, lamSubmoduleBound, logLamLe_2, powBoundInProof_106, logLamLe, logLeLam, logBound_56, powBoundInProof_111, powBoundInProof_103, mulBoundInProof_30, lamLePow, topSetoidLe, powBoundValuePos, powBoundValuePos_2, hPowEqOneLePow_51, powBoundValuePos_3⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) x2Impl.ge
  obtain ⟨hMinGt, minInProof_12, hPowEqOne, minInProof_13, valuationAlgebraMap_5⟩ := k₃ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y
  exact ⟨{
    y := ResidueFamilyEstimates.famZMod_4 (1 / 2) (fun _ : σ => q₂) Y.y
    rat := FamilyOperations.rationalPoint (k₁ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ ((le_max_left C₁ C₅).trans (le_max_left _ (max C₂ 1))); linarith) le_rfl le_rfl
    filterLeB := (k₂ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y).trans
      (mul_le_mul_of_nonneg_right ((le_max_left C₂ 1).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
    isOpenMemTarget := ⟨hMinGt, minInProof_12, hPowEqOne, minInProof_13, valuationAlgebraMap_5⟩
    abv := k₄ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y
    upper := fun ζ hζ => FamilyOperations.actInProof (hCBound_3 _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y ζ hζ) (by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h₁' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) lamLePow
      have h₂' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) topSetoidLe
      linarith)
    mod := hJumpEqJumpLift _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y }⟩

end ArtinLSeries.RampProfiles
