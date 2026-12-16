import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

theorem hyHi : ArithmeticConditionTypCondition := by
  intro parInProof_21 fderivInProof_19 lamInProof_85 hyInProof_4 hyInProof_3 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.valueNonneg_10
  have hByIdentity_2 := hK.leMulOfOneLeLeftMulLeMulOfNonnegLe
  have hTraceIntermediateField : 0 ≤ K.S.algebraicIndependentEqZero := Real.sqrt_nonneg _
  have hTrdegIdentity := hK.oneBound_26
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.powLeF (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.oneLeLam 59
    push_cast at h₁
    linarith
  have hAddLeFoldl : (c : ℝ) * K.μ + c' * K.μ + K.S.lamBinEntropy_2 < K.S.card := by
    refine hK.xLtCard ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.lamBinEntropy_2 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have hPowIdentity_34 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num))
  have hlowImpl := (hyInProof_3 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') hPowIdentity_34)
  have hLowIdentity_3 := (hyInProof_3 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) hPowIdentity_34)
  have hπ := hK.arithmeticOrder.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.subsemiringMvPolynomial Z w d x f j m →
      K.S.SubmoduleFinrankBoundCondition Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (parInProof_21 K.S).mono hx.2 le_rfl fun P hP hR => (lamInProof_85 K.S P Z w d x f _ hP hR).isOpenMemTarget x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := hyInProof_4 K.S Z w a b y y' e e' _ _ _ hF hlowImpl hLowIdentity_3 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') hAddLeFoldl
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (fderivInProof_19 K.S a b).2.2⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
