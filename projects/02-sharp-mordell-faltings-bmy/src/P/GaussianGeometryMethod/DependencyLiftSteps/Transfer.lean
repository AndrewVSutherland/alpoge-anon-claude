import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

namespace ArithmeticCondition_8

variable {A : SubmoduleMaskElimMaskData} {n : ℕ}

theorem supportMonomial_30 (U : A.M.Sub Unit) : BinaryForms.IsIntegerStepWithin (L2Filtration.ofLatticeElement U : A.M.F) 1 := by
  refine ⟨fun a => ?_, L2Filtration.stepEqTop U (by norm_num),
    L2Filtration.stepEqBot_3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2Filtration.stepEqBot_2, h₀, h₁]

theorem mulIdentity_426 (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.natAbsEqMul_2 (N : ℝ≥0) 0 y
  rw [L2Filtration.natAbsEqX] at e
  rw [e, NNReal.coe_natCast]

theorem isometryDistEqEq_3 (g : subgroupEquiv) (y : A.M.F) : radius (A.toMassActSubmoduleSystemChainData.actFiltration g y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := by
  have e : (A.toMassActSubmoduleSystemChainData.actFiltration g y).shiftByNegFirstMoment = A.toMassActSubmoduleSystemChainData.actFiltration g y.shiftByNegFirstMoment := by
    rw [L2Filtration.shiftByNegFirstMoment, A.toMassActSubmoduleSystemChainData.subgroupEquivMatrixEq]; rfl
  rw [e, RadialMetricAction.radius, RadialMetricAction.radius, ← (A.toMassActSubmoduleSystemChainData.isometryInProof_2 g).dist_eq y.shiftByNegFirstMoment 0,
    A.toMassActSubmoduleSystemChainData.existsFilter]

end ArithmeticCondition_8

namespace RealDepData.LamLowDepData
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (h : K.LamLowDepData)
include h

private theorem divLeSelfValuePosLe_2 : K.S.lamBinEntropy ≤ K.D₀ :=
  h.lamBinEntropy.trans ((div_le_self h.valuePos_3.le (h.oneLeLam 60)).trans h.low.2.2.1)

private theorem hcMono {c : ℕ} {y : A.M.F} (hy : K.SubmoduleCondition_8 c y) (hc : c ≤ K.Q ^ 200) :
    K.S.SubmoduleCondition y := by
  obtain ⟨xEqZero, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have realInProof_37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  refine ⟨xEqZero, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.valuePos_12.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powStrictBound_2 200).le realInProof_37) h.valuePos_12.le
    _ ≤ K.S.TrdegOverCondition := h.low.2.1

private theorem ackBoundCastNonneg {y : A.M.F} (hy : K.SubmoduleSubmoduleConditionCondition y) : K.S.SubmoduleCondition y := by
  obtain ⟨xEqZero, hI, hD⟩ := hy
  have ackBound_4 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)
  refine ⟨xEqZero, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBound_4)
          h.valuePos_12.le
    _ ≤ K.S.TrdegOverCondition := h.low.2.1

private theorem valuePosAckBound (transfer : HeightTransferImpl) : LowMidMonoBotData K := by
  have D0Impl := h.valuePos_12
  have ackBound_4 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have realInProof_37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  have lamBinEntropy := h.divLeSelfValuePosLe_2
  refine ⟨fun c y hy hc => h.hcMono hy hc, ?mid, fun y hy => h.ackBoundCastNonneg hy, ?mono, ?mv, ?box,
    ?smul, ?cardGt_2, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨xEqZero, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' D0Impl.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powStrictBound_2 10).le realInProof_37) D0Impl.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) D0Impl.le)⟩
  case mv =>
    intro g y xEqZero
    have hD : A.D (g • y) = A.D y := A.actNatAbsEq g xEqZero
    refine ⟨hD, ArithmeticCondition_8.isometryDistEqEq_3 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hI g, hD ▸ hDy⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.hcMono hy hc) (h.hcMono hy' hc')).1
    obtain ⟨xEqZero, hI, hD⟩ := hy
    obtain ⟨closeInProof, hI', hD'⟩ := hy'
    refine ⟨xEqZero.box closeInProof, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    refine ⟨xEqZero.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [ArithmeticCondition_8.mulIdentity_426, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case cardGt_2 =>
    intro y hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    refine ⟨xEqZero.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, ArithmeticCondition_8.mulIdentity_426]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero.2 l, (K.S.bGt.box.step y _ l xEqZero hI).trans hD⟩
  case ind =>
    intro N T x hT hdegImpl hN hx
    have hOneLeLog := h.hcMono hx (h.oneLePow 200)
    obtain ⟨fx, hIdealDistinct, hDx⟩ := hx
    have primeInProof : A.RangeStepCondition ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) := (SubmoduleMaskElimMaskData.RangeStepCondition.adjoinEqTop hT).smul _
    have hSupportMonomialIdentity : BinaryForms.IsIntegerStepWithin ((N : ℝ≥0) • L2Filtration.ofLatticeElement T : A.M.F) (N * 1) :=
      (ArithmeticCondition_8.supportMonomial_30 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have hSubmonoidIdentity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.powStrictBound_2 9).le D0Impl.le
    have hValuationEqOne : A.D ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [ArithmeticCondition_8.mulIdentity_426, A.degIdentity]
      calc (N : ℝ) * -A.asIdealEqP T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left hdegImpl (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' hSubmonoidIdentity
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have hMulEqZeroIdentity : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBound_4) D0Impl.le
    have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.powBoundInProof_13 (i := 0) (j := 10) (by norm_num))
    have hPowEqLeMulOfPosLeft_2 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have boundedDegree_139 : K.SubmoduleSubmoduleConditionCondition ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) :=
      ⟨primeInProof, hSupportMonomialIdentity.mono (by rw [mul_one]; exact hN.trans hPowEqLeMulOfPosLeft_2), hValuationEqOne.trans hMulEqZeroIdentity⟩
    refine ⟨boundedDegree_139, ?_⟩
    have hB := (transfer K.S x _ hOneLeLog (h.ackBoundCastNonneg boundedDegree_139)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hAevalNeZero_4
    refine ⟨fx.box primeInProof, (hIdealDistinct.box hSupportMonomialIdentity).mono (by omega), ?_⟩
    have colIdentityMemValuationSubring : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left D0Impl.le (one_le_mul_of_one_le_of_one_le (h.oneLeLam 9) realInProof_37)
    have hPowEqBy_90 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.powLeF (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e ackBound_4) D0Impl.le
    rw [Nat.cast_one, one_mul] at hDx
    linarith
  case zero =>
    refine ⟨SubmoduleMaskElimMaskData.RangeStepCondition.aevalIff, by rw [zero_mul]; exact BinaryForms.IsIntegerStepWithin.aevalIff, ?_⟩
    rw [A.depEqOne, Nat.cast_zero, zero_mul]

end RealDepData.LamLowDepData

theorem transferInProof : HeightTransferDepConditionCondition_4 := fun transfer _ _ _ h => h.valuePosAckBound transfer

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
