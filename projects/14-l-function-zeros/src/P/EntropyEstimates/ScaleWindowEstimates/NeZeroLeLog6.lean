module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.ResidueBoxFamilies.OrderReduction.NeZeroLeLog
public import P.EntropyEstimates.ScaleWindowEstimates.FamProj

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem neZeroLeLog_18 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : matrixInProof_2 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AtTopMeasureCondition sc Q₂ (icoIndicator_2 g i₀ kl hMap α))) →
    ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_2 g i₀ kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (ResidueFamilyEstimates.oneInProof sc 5) := by
  obtain ⟨C, c, hp⟩ := BijectiveByContradictionTheory.neZeroLeLog_13 hH
  refine ⟨C, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 Q _ hQ1Impl hQ2Impl J N₁ _ hN₁ hN₁' hNeZeroMeasurableCondition ζ hζ
  have hbij : ∀ D : matrixInProof_2 κ m → ZMod N₁, Function.Bijective fun x : CoeffEvalCondition 𝓔 N => zMod_15 x D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y => (y.1, fun α => y.2 α - (((D α).val : ℕ) : ZMod N)), fun x => ?_, fun y => ?_⟩
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [zMod_15, zMod_2]
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [zMod_15, zMod_2]
  exact BijectiveByContradictionTheory.famProj (hMap_290 := fun x D => zMod_15 x D) hbij (fun _ _ => rfl)
    (hp w sc g hE ε Θ r κ m N ϖ i₀ kl hMap hS 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 Q hQ1Impl hQ2Impl J N₁ hN₁ hN₁' hNeZeroMeasurableCondition ζ hζ)

end ArtinLSeries.Filter
