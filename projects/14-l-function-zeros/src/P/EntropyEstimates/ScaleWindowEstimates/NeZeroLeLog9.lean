module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog14
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog11
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog6
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem neZeroLeLog_6 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
      (𝓔.Nonempty → |FamilyOperations.submoduleInProof_46 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) ^ 2 -
            ∑ α : matrixInProof_2 κ m, rangeIoi sc.n (icoIndicator_2 g i₀ kl hMap α) (icoIndicator_2 g i₀ kl hMap α)| ≤ ResidueFamilyEstimates.oneInProof sc 6) ∧
        FamilyOperations.submoduleInProof_46 (FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) ≤ ResidueFamilyEstimates.oneInProof sc 5 ∧
        ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
        (∀ (α : matrixInProof_2 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
          Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AtTopMeasureCondition sc Q₂ (icoIndicator_2 g i₀ kl hMap α))) →
        ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_2 g i₀ kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
          Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
            (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (ResidueFamilyEstimates.oneInProof sc 5) := by
  obtain ⟨addSubgroupLam, cn, hn⟩ := neZeroLeLog_19 hH
  obtain ⟨Cc, cc, hc⟩ := neZeroLeLog_10 hH
  obtain ⟨submoduleResidueField, cl, hl⟩ := neZeroLeLog_18 hH
  refine ⟨addSubgroupLam + Cc + submoduleResidueField, cn + cc + cl, ?_⟩
  generalize hCdef : addSubgroupLam + Cc + submoduleResidueField = C
  generalize hCEqAdd : cn + cc + cl = c
  intro w sc g hE ε Θ r κ m N inlInr ϖ i₀ kl hMap hS 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 Q hAevalGtElim hQ1Impl hQ2Impl J
  refine ⟨fun hNeInProof => hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) 𝓔 hNeInProof hinj qInProof
      hToRingEquivEqBy hLogLePow_15 Q (fun i => powLeQ_2 sc (Nat.cast_nonneg _) (by omega) (hQ1Impl i)) hQ2Impl J,
    hc w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) 𝓔 hinj qInProof
      hToRingEquivEqBy hLogLePow_15 Q (fun i => powLeQ_2 sc (Nat.cast_nonneg _) (by omega) (hQ1Impl i)) hQ2Impl J, ?_⟩
  intro N₁ hProdNeZeroIffDistinct_2 hN₁ hN₁' hNeZeroMeasurableCondition ζ hζ
  exact hl w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) 𝓔 hinj qInProof
    hToRingEquivEqBy hLogLePow_15 Q (fun i => powLeQ_2 sc (Nat.cast_nonneg _) (by omega) (hQ1Impl i)) hQ2Impl J N₁ hN₁
    (le_trans (powBoundInProof_261 sc hS.ε_pos (by omega) (by omega)) hN₁') hNeZeroMeasurableCondition ζ hζ

end ArtinLSeries.Filter
