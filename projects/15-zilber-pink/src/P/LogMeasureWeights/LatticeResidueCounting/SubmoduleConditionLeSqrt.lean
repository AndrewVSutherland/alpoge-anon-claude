module
public import P.LogMeasureWeights.LatticeResidueCounting.ReprExpectEqSumDivCard
public import P.LogMeasureWeights.LatticeResidueCounting.LocNIdentity
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleZModLamOnePointData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.LogMeasureWeights.LatticeResidueCounting.SqrtLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.KerDefSuccPredEqOfPosTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}
  (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ)

theorem logLeCard_3 (w : PairMemDomUpperData L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    2 * Real.log ((Y : ℝ) * w.cardInProof_5 Y N') ≤
      2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2 := by
  have hle : Y * w.cardInProof_5 Y N' ≤ (Y * N') ^ Fintype.card w.D := by
    unfold PairMemDomUpperData.cardInProof_5
    exact Nat.mul_div_le _ _
  have hq : (1 : ℝ) ≤ ((Y * N' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have key : Real.log ((Y : ℝ) * w.cardInProof_5 Y N') ≤
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    rcases Nat.eq_zero_or_pos (Y * w.cardInProof_5 Y N') with h0 | hpos
    · have h0Impl : (Y : ℝ) * w.cardInProof_5 Y N' = 0 := by exact_mod_cast h0
      rw [h0Impl, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ hq)
    · apply Real.log_le_log (by exact_mod_cast hpos)
      exact_mod_cast hle
  linarith

theorem cardBound_47 (w : PairMemDomUpperData L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.cardInProof_5 Y N' := by
  unfold PairMemDomUpperData.cardInProof_5
  obtain ⟨e, he⟩ : ∃ e, Fintype.card w.D = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos w.cardPos).symm⟩
  rw [he, pow_succ, show (Y * N') ^ e * (Y * N') = Y * (N' * (Y * N') ^ e) by ring,
    Nat.mul_div_cancel_left _ (by omega)]
  have h1 : 1 ≤ (Y * N') ^ e := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  nlinarith

theorem setoidLeSqrt (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    radius (w.W.F (PartitionPath.F (Setoid.ker (T.IntermediateFieldFiniteDimensional_2 β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have hkerImpl : Setoid.ker (T.IntermediateFieldFiniteDimensional_2 β N' l) = Setoid.ker (T.subringInProof β N' l) := by
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    exact ((haveICountable L).injective.eq_iff).symm
  rw [hkerImpl]
  show radius (entropyFiltration w.W (T.subringInProof β N' l)) ≤ _
  exact (T.subringLeSqrt w.W β hY hN l).trans (Real.sqrt_le_sqrt (logLeCard_3 w hY hN))

theorem submoduleConditionLeSqrt (w : PairMemDomUpperData L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ)
    (hθ₁ : θ ≤ 1) (g : mixedRenamingGroup) :
    radius (w.W.F (((PartitionPath.negativeStep ⊤ (w.cardInProof_6 Y N')).dilate θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have hR := submoduleSizeLeSqrt w.W hY (cardBound_47 w hY hN)
  have hp : (((PartitionPath.negativeStep ⊤ (w.cardInProof_6 Y N')).dilate θ).move g.1).IsFinitelySupportedFiltration :=
    ZeroFreeHalfPlane.FalseEqTrueOfCompIffTheory.submoduleConditionEvalIff Y (w.cardInProof_5 Y N') hθ g
  have hs : ((PartitionPath.negativeStep ⊤ (w.cardInProof_6 Y N')).dilate θ).IsFinitelySupportedFiltration :=
    aevalIffImpMap.scale (submoduleCondition _) (by exact_mod_cast hθ)
  rw [(GaussianGeometry.normIdentity _ hp).2, hs.moveEqNorm g.2, (submoduleCondition _).evalIffEqNorm (by exact_mod_cast hθ),
    ← (GaussianGeometry.normIdentity w.W (submoduleCondition _)).2]
  have h0 : 0 ≤ radius (w.W.F (PartitionPath.negativeStep ⊤ (w.cardInProof_6 Y N'))) := dist_nonneg
  calc (θ : ℝ) * radius (w.W.F (PartitionPath.negativeStep ⊤ (w.cardInProof_6 Y N')))
      ≤ 1 * radius (w.W.F (PartitionPath.negativeStep ⊤ (w.cardInProof_6 Y N'))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
    _ = radius (negCoordinateFiltration w.W (w.cardInProof_6 Y N')) := one_mul _
    _ ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.cardInProof_5 Y N')) := hR.2.2
    _ ≤ _ := Real.sqrt_le_sqrt (logLeCard_3 w hY hN)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.KerDefSuccPredEqOfPosTheory
