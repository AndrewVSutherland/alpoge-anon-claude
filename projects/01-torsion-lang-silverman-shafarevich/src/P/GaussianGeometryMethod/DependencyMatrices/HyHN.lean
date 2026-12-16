import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial

theorem hyHi : ArithmeticConditionTypCondition := by
  intro varArithmetic hyInProof_3 A d n K hK σ _ _ Z a b y y' e e' i i' c c' hF hy hy' hi hi' hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, symplecticGroupInProof_18, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hRD, hNM, -, -, hfinComp, -, -⟩ :=
    varArithmetic.rep
  have hL := hyInProof_3 K hK
  have hπ := hK.arithmeticOrder.1
  have hμ := hK.valueNonneg_10
  have hByIdentity_2 := hK.lamBinEntropy_2.2.1
  have hHy := hK.lamBinEntropy_2.1
  have hPowIdentity_49 : 0 ≤ (c : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c) hμ
  have hMulEqMulNonneg_56 : 0 ≤ (c' : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c') hμ
  have hTraceIntermediateField : 0 ≤ K.S.algebraicIndependentEqZero := Real.sqrt_nonneg _
  have hTrdegIdentity := hK.oneBound_26
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.powLeF (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.oneLeLam 59
    push_cast at h₁
    linarith
  have hAddLeFoldl : (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.lamBinEntropy_2 < K.S.W.card := by
    refine hK.xLtCard ?_
    calc (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.lamBinEntropy_2 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have hLevelEqBy_4 : (c : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ hAddLeFoldl
    linarith
  have hLevelEqBy_3 : (c' : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ hAddLeFoldl
    linarith
  have hQ1Impl : 1 ≤ K.Q := le_trans (by norm_num) hK.hLe_4
  have hPowEqLeTrans_18 : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right c c') (hc.trans (pow_le_pow_right₀ hQ1Impl (by norm_num)))
  have hPowEqLeTrans_105 : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left c' c) (hc.trans (pow_le_pow_right₀ hQ1Impl (by norm_num)))
  have hlowImpl := hL.low c y hy.1 hPowEqLeTrans_18
  have hLowIdentity_3 := hL.low c' y' hy'.1 hPowEqLeTrans_105
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ (j : ℝ) * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have r : SubmoduleFinrankBoundCondition K.S Z a y e (10 * K.π) (c * K.μ) :=
    symplecticGroupInProof_18 K.S Z (fun P E => K.S.ζ P E a) y e _ _ e _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : SubmoduleFinrankBoundCondition K.S Z b y' e' (10 * K.π) (c' * K.μ) :=
    symplecticGroupInProof_18 K.S Z (fun P E => K.S.ζ P E b) y' e' _ _ e' _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := hRD K.S Z a b y y' e e' _ _ _ _ r r' hlowImpl hLowIdentity_3 hF hAddLeFoldl
  have hN := hNM K.S Z a y e _ _ _ r hF hLevelEqBy_4
  have hN' := hNM K.S Z b y' e' _ _ _ r' hF hLevelEqBy_3
  have hI := hfinComp K.S Z a b y y' e e' _ _ _ _ r r' hlowImpl hLowIdentity_3 hF hAddLeFoldl
  have heImpl : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : radius y ≤ valuationLtOne K.S a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans (by linarith), ?_, hN.2.1, hN.2.2, ?_⟩
  · refine hI.trans ?_
    have h₁ : e' * radius y ≤ e' * (valuationLtOne K.S a 0 + e) := mul_le_mul_of_nonneg_left hny heImpl
    have h₂ : K.S.algebraicIndependentEqZero ^ 2 / 2 ≤ 1 := by nlinarith
    nlinarith
  · simp [valuationLtOne, singleIdentityLeD]

end Arithmetic.E.RuleSystemTransfer
