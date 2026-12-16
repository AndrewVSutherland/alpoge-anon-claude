module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses2
public import P.ResidueBoxFamilies.RampProfiles.SubringIdentityIdentity
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMatrix8
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMatrix3
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMatrix2
public import P.ResidueBoxFamilies.RampProfiles.MatrixGt
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMatrix
public import P.ResidueBoxFamilies.RampProfiles.MatrixIdentity2
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem existsNeZeroSubring (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 0 < β → β ≤ 1 / 500 →
    0 < η → η ≤ 1 / 10000 → 1 ≤ r → ExpCondition_2 η m g → (∀ α k, ExpCondition_12 η β k → r ≤ g α k) → k₀ ≤ 0 → (m : ℝ) ≤ sc.n →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ → Real.log q ≤ Θ →
    1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → subringInProof_5 = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ neZeroSubring → 0 ≤ e → e ≤ 1 → neZeroSubring ≤ sc.T ^ (1 / 100 : ℝ) →
    NeZeroMatrixSubringBoxData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2))
      (fun α => matrixInProof_139 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring em →
    ∃ S : NeZeroMatrixToNNRealData w sc h η β r σ₀ q q₁ (fun α => matrixInProof_197 r (g α.1) α.2) k₀ (10 * (D + sc.T ^ c))
        (10 * R + Θ ^ C) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1)))) (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T)
        (10 * δ + ResidueFamilyEstimates.oneInProof sc 9) (C * δ₁ + C * em + ResidueFamilyEstimates.oneInProof sc 9) subringInProof_5 (10 * neZeroSubring + 300) (10 * em),
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), NeZeroFamZModCellData w sc q ((matrixInProof_197 r (g α.1) α.2).of_applyInProof h η),
        (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) ∧
        CondSuccCondition S.y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
          ((10 * e + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨hScIdentity_24, C₁, h₁⟩ := PowLeNamesTheory_2.existsNeZeroMatrix_4 hH
  obtain ⟨hPowBound_159, C₂, h₂⟩ := PowLeNamesTheory_2.existsNeZeroMatrix_5 hH
  obtain ⟨hArtinLSeriesLog, h₃⟩ := PowLeNamesTheory_2.existsNeZeroMatrix_2 hH
  obtain ⟨hSide_5, C₄, h₄⟩ := PowLeNamesTheory_2.matrixGt_26 hH
  obtain ⟨hPowBoundMatrix, C₅, h₅⟩ := PowLeNamesTheory_2.existsNeZeroMatrix_3 hH
  obtain ⟨hMatrixIdentity_240, h₆⟩ := PowLeNamesTheory_2.matrixIdentity_262 hH
  refine ⟨hScIdentity_24 + hPowBound_159 + hArtinLSeriesLog + hSide_5 + hPowBoundMatrix + hMatrixIdentity_240, max (max C₁ C₂) (max (max C₄ C₅) 1), le_trans (le_max_right _ _) (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨diagonalInProof_6, hCBound_3⟩ := h₅ ce (by omega)
  obtain ⟨c₆, hJumpEqJumpLift⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + c₆, ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em hS hSt hβ hβ' hη existsCongr hr hDepPos_3 hIcoInclusion hk
    hm hexpImpl hq₁ maxInProof_135 hlq hR₁ hR hNeInProof hrn hValuationIdentity_2 hFactorialIdentity hD hONonneg_3 ho hδ hU₁ hU₂ hδ₁ hem hRestrictScalarsEqBy he₀ he₁ hΛ Y
  have H : PowLeNamesTheory_2.OrderReductionHypotheses ce (c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + c₆) Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em :=
    ⟨hS, hSt, hβ, hβ', hη, existsCongr, hr, hDepPos_3, hIcoInclusion, hk, hm, hexpImpl, hq₁, maxInProof_135, hlq, hR₁, hR, hNeInProof, hrn, hValuationIdentity_2, hFactorialIdentity, hD, hONonneg_3,
      ho, hδ, hU₁, hU₂, hδ₁, hem, hRestrictScalarsEqBy, he₀, he₁, hΛ⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hSt.ge
  have hC₁ : C₁ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hValueNonneg_45 : C₄ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hOneBound_52 : C₅ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨ζ, hζ, valuationAlgebraMap_5⟩ := k₃ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y
  refine ⟨{
    hAddBound_3 := fun α j k => PowLeNamesTheory_2.addBound_383 r hr (g α.1) α.2 j k
    hLe_24 := fun α j k => PowLeNamesTheory_2.pushNegMulNonposOfNonposOfNonnegLe r hη k₀ (g α.1) (fun k hk => hDepPos_3.2 α.1 k hk) α.2 j k
    hValueEqZero_3 := fun α j k hk => PowLeNamesTheory_2.valueEqZero_683 r (g α.1) (fun k hk => hDepPos_3.2 α.1 k hk) α.2 j k hk
    hSubringIdentityIdentity := fun α j k hk => PowLeNamesTheory_2.subringIdentityIdentity_31 r hr (g α.1) α.2 j k (hIcoInclusion α.1 k hk)
    y := PowLeNamesTheory_2.famBox_8 q₁ Y.y
    rat := FamilyOperations.rationalPoint (k₁ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ hC₁; linarith) le_rfl le_rfl
    filterLeB := le_trans (k₂ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y)
      (mul_le_mul_of_nonneg_right hC₂ (Real.sqrt_nonneg _))
    abv := ArtinLSeries.BoxShearEstimates.artinLSeriesAct (by
        have := mul_le_mul_of_nonneg_right hValueNonneg_45 (Nat.cast_nonneg (α := ℝ) r)
        linarith) le_rfl
      (k₄ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y)
    upper := fun ζ₁ hζ₁ => FamilyOperations.actInProof
      (hCBound_3 _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y ζ₁ hζ₁) (by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have h₁' := mul_le_mul_of_nonneg_right hOneBound_52 hδ₁
        have h₂' := mul_le_mul_of_nonneg_right hOneBound_52 hem
        linarith)
    mod := hJumpEqJumpLift _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y
    hPowLeQ := hq₁ }, ζ, hζ, valuationAlgebraMap_5⟩

end ArtinLSeries.RampProfiles
