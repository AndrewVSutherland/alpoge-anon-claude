module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
import P.EntropyEstimates.ScaleWindowEstimates.ActFam
import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
import P.ResidueBoxFamilies.CoefficientNets.ExistsNeZeroMatrix
import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroMatrix
import P.EntropyEstimates.ScaleWindowEstimates.NeZeroGe
import P.EntropyEstimates.ScaleWindowEstimates.MulBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.MeasureTheoryRpowLeRpowTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem neZeroBound_3 : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (FamImpl.filterLocal (5 * m : ℝ≥0))
        (ResidueFamilyEstimates.oneInProof sc 6) := by
  obtain ⟨C₁, c₁, hCutEqMin⟩ := mulLeCoeffCondition
  obtain ⟨c₂, hfl⟩ := HrightRLeTheory.existsNeZeroMatrix_12
  obtain ⟨C₃, c₃, hinImpl⟩ := HrangeHRTheory.existsNeZeroMatrix_13
  obtain ⟨c₄, hPowBound_161⟩ := OneLeDivCoeNatCastTheory.neZeroGe
  obtain ⟨diagonalInProof_6, hfac⟩ := DualDualConeConditionFreeRingData.mulBoundInProof_142 (C₁ + 1)
  refine ⟨C₁ + C₃, c₁ + c₂ + c₃ + c₄ + diagonalInProof_6, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hLogLeZ 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 R hR1 hR2Impl N₁ _ hN₁
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hLogLeZ.leTransLe]
  obtain ⟨hByIdentity_8, hErrBound⟩ := hfac _ (by omega) sc g hE ε Θ r κ m N ϖ i₀ kl hMap _ hLogLeZ
  have hPowLeT : Θ ^ c₁ ≤ sc.T := (hLogLeZ.mono le_rfl (by omega : c₁ ≤ c₁ + c₂ + c₃ + c₄ + diagonalInProof_6)).hPowBound_7
  have hToNNRealEqBy_2 : (ϖ : ℝ) * Θ ^ C₁ ≤ R := le_trans (powBoundInProof_232 ϖ hOneStrictBound_2 (by omega)) hR1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneStrictBound_2) hPowLeT
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hOneStrictBound_5 : (1 : ℝ≥0) ≤ ϖ := by
    have h : (1 : ℝ) ≤ ϖ := le_trans coefficientNormInProof hByIdentity_8
    exact_mod_cast h
  have hz : ∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := fun v =>
    hinImpl _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl hMap _ hLogLeZ (by omega) 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 R hR1 v
  have hp := hPowBound_161 _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl hMap _ hLogLeZ N₁
  have hle : ∀ v, Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (famInProof (w := w) m v (matrixInProof_47 𝓔 N)) (FamImpl.filterLocal (m : ℝ≥0))
      (ResidueFamilyEstimates.oneInProof sc 5) := fun v =>
    hfl _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl hMap _ hLogLeZ 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 N₁ hN₁ v
  have key := hCutEqMin w sc g (hE.mono (by omega)) Θ hLogLeZ.leTransLe hPowLeT ϖ R hOneStrictBound_5 hToNNRealEqBy_2 hR2Impl
    (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (fun v => famInProof (w := w) m v (matrixInProof_47 𝓔 N)) (m : ℝ≥0) (ResidueFamilyEstimates.oneInProof sc 5) hle
    (valueNonneg_13 sc 5) hByIdentity_8 (sc.T)⁻¹ (inv_nonneg.mpr hT0Impl.le) (by rw [inv_mul_cancel₀ hT0Impl.ne']) hz hp
  refine Le.lamInProof_2 key ?_
  push_cast at hErrBound
  linarith

end ArtinLSeries.Filter.MeasureTheoryRpowLeRpowTheory
