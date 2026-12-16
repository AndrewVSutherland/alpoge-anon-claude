module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData
public import P.GaloisPrimeEstimates.WitnessPrimePowers.ExistsLogLab

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition.ValLastIfFalseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem measurableCondition_42 (n : ℕ) : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem leRflLeOne (g : TendstoFinsetSumCondition) (n iA tA j i : ℕ) : (leRfl_14 g n iA tA j).f i ≤ 1 := by
  unfold leRfl_14
  split_ifs
  · simp only [TendstoFinsetSumCondition.leRfl]
    split_ifs <;> omega
  · simp [leRfl_9]

theorem unfoldLe_11 (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : ifNeg n iL f j i ≤ f i := by
  unfold ifNeg
  split_ifs <;> omega

theorem measurableCondition_28 {g : TendstoFinsetSumCondition} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (valuationSubringInProof L)} (iA tA : κ → ℕ)
    (S : κ → DepTauCardDepData g) (hS : ∀ α i, (S α).f i ≤ n) (hn : 1 ≤ n) (x : Ps × κ × Fin (2 * n + 1))
    (τ' : L ≃ₐ[ℚ] L) : MeasurableCondition n (inlLeRfl (Ps := Ps) g σ n iA tA S (Sum.inr x, τ')) := by
  simp only [inlLeRfl]
  split_ifs with hσ
  · exact measurableCondition_42 n
  · refine DepTauCardDepData.measurableConditionOfApply _ fun i => ?_
    have h1 := leRflLeOne g n (iA x.2.1) (tA x.2.1) (x.2.2.1 + 1) i
    have h2 := (unfoldLe_11 n (logInProof_30 g (iA x.2.1) (quantitativeInProof x.1.1)) (S x.2.1).f (x.2.2.1 + 1) i).trans
      (hS x.2.1 i)
    simp only [univInProof, leRfl_2, leRfl_9]
    split_ifs with ha hb hb
    · exact absurd (hb.symm.trans ha) hσ
    · omega
    · omega
    · omega

theorem inrOfApply {g : TendstoFinsetSumCondition} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (valuationSubringInProof L)} (iA tA : κ → ℕ)
    (S : κ → DepTauCardDepData g) (T : ℝ) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) :
    (logLeFloor g T).LamCondition (inlLeRfl (Ps := Ps) g σ n iA tA S (Sum.inr x, τ')) := by
  simp only [inlLeRfl]
  split_ifs with hσ
  · exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact disjointSpanExp (DepTauCardDepData.ofApply_2 _)

theorem inrInProof_15 {g : TendstoFinsetSumCondition} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (valuationSubringInProof L)} (iA tA : κ → ℕ)
    (S : κ → DepTauCardDepData g) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) (m : ℕ) (μ : ℝ) :
    inlLeRfl (Ps := Ps) g σ n iA tA S (Sum.inr x, τ') m μ ≤ 1 := by
  simp only [inlLeRfl]
  split_ifs with hσ
  · simp
  · exact DepTauCardDepData.ofApplyLeOne _ m μ

theorem inrLast {g : TendstoFinsetSumCondition} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (valuationSubringInProof L)} (iA tA : κ → ℕ)
    (S : κ → DepTauCardDepData g) (hS : ∀ α i, (S α).f i ≤ n) (p : Ps) (α : κ) (τ' : L ≃ₐ[ℚ] L) :
    inlLeRfl (Ps := Ps) g σ n iA tA S (Sum.inr (p, α, Fin.last (2 * n)), τ') = 0 := by
  simp only [inlLeRfl, Fin.val_last]
  split_ifs with hσ
  · rfl
  · have h0 := univEqZero_2 g σ n (iA α) (tA α) (logInProof_30 g (iA α) (quantitativeInProof (p : valuationSubringInProof L))) (S α) (hS α) τ'
    funext m μ
    simp only [DepTauCardDepData.of_applyInProof, h0, Nat.not_lt_zero, if_false, Finset.sum_const_zero, Pi.zero_apply]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition.ValLastIfFalseTheory
