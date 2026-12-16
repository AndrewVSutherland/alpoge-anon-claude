module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open ToNNRealOneIntegrableFinsetSumTheory

theorem powLeCard_12 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : MixedSampleSpace → expIdentity E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → IntegralIdentityLogCondition E.w E.sc m q → IsUniformLocal X →
      radius (E.A • E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) q X) ^ 2 ≤
        E.localResolutionData_2 * (E.kernelInProof.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 5, ?_⟩
  intro E hE m r q _ σ X hm hrm realInProof_34 hmn hσ hMulEqSubMem hr hq hX
  have algebraMapInProof_146 : ∀ j, 0 ≤ σ j := fun j => by
    linarith [hσ (le_max_left j r), hr (max j r) (le_max_right j r)]
  have hon : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) :=
    subringInProof_53 E (fun τ j k => oneBound_37 E r (fun _ _ k => hMulEqSubMem k) τ j k)
      (fun τ j k => addBound_53 E r (fun _ _ => hσ) τ j k)
      (fun τ j k hk => valueEqZero_107 E _ (le_trans hrm hk) τ j)
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) :=
    ⟨hm, hmn, E.g, E.logBound, E.hMulLeB, hon⟩
  have hcR : k + 5 ≤ E.matrixInProof_11 := hE.1
  have h1 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow E.ℛ (by omega) (by omega) addBoundCls addBoundCls hq hX
  rw [RadialMetricAction.matrixEqPow] at h1
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < E.sc.T := by linarith
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hAlgebraMapEqBy_3 : 0 < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hZ1 (by omega : k + 5 ≠ 0)) hE.2.1
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have hp : E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 4))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos hLtOfLtOfLeIdentity _) hp)) (sq_nonneg _)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [show k + 4 = (k + 2) + 2 by ring, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_pos hLtOfLtOfLeIdentity 2).ne', mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (pow_pos hAlgebraMapEqBy_3 _) (pow_le_pow_left₀ hAlgebraMapEqBy_3.le hZT _)
  have hy2 : radius (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) q X) ^ 2 ≤
      rangeIoi_5 m (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) + (E.Z ^ (k + 2))⁻¹ := by
    have := (abs_le.mp h1).2
    linarith
  have transvectionInProof_6 := powEqRange_5 E (fun _ => σ) hrm (fun _ j => algebraMapInProof_146 j) (fun _ j => hMulEqSubMem j)
  rw [Finset.sum_const, nsmul_eq_mul] at transvectionInProof_6
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold LocalResolutionData.A
    exact Real.coe_toNNReal _ (mul_nonneg E.g.hValuePos.le hAlgebraMapEqBy_3.le)
  have hPowEqPowAdd : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, mul_comm ((E.Z ^ k)⁻¹), ← mul_assoc, mul_inv_cancel₀ (pow_pos hAlgebraMapEqBy_3 2).ne', one_mul]
  rw [RadialMetricAction.valuationIdentity_3, mul_pow]
  calc (E.A : ℝ) ^ 2 * radius (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) q X) ^ 2 ≤
        (E.A : ℝ) ^ 2 * (rangeIoi_5 m (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) +
          (E.Z ^ (k + 2))⁻¹) := mul_le_mul_of_nonneg_left hy2 (sq_nonneg _)
    _ = E.localResolutionData_2 * (E.kernelInProof.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
        rw [mul_add, transvectionInProof_6, ← hPowEqPowAdd, hA]
        ring

end ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory

end
