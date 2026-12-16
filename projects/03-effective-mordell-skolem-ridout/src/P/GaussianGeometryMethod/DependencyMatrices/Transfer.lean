import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ}

theorem supportMonomial_30 (U : A.M.Sub Unit) : BinaryForms.IsIntegerStepWithin (L2Filtration.ofLatticeElement U : A.M.F) 1 := by
  refine ⟨fun a => ?_, L2Filtration.stepEqTop U (by norm_num), L2Filtration.stepEqBot_3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2Filtration.stepEqBot_2, h₀, h₁]

theorem mulIdentity_426 (N : ℕ) (y : A.M.F) : d.D ((N : ℝ≥0) • y) = N * d.D y := by
  have e := d.natAbsEqMul_2 (N : ℝ≥0) 0 y
  rw [L2Filtration.natAbsEqX] at e
  rw [e, NNReal.coe_natCast]

theorem degBoundInProof_13 {y : A.M.F} {R : ℕ} (xEqZero : A.IsFiniteStepGenerated y) (hy : BinaryForms.IsIntegerStepWithin y R) (l : ℤ) :
    -d.deg (y.step l) ≤ d.D y := by
  have sum := d.iocIdentity_2 (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv A) xEqZero hy
  simp only [d.trivIdentity, d.trivEqDeg] at sum
  rw [sum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (f := fun i : ℤ => -d.deg (y.step i))
      (fun i _ => neg_nonneg.2 (d.nonpos _ (xEqZero.2 _))) hl
  · have zero : -d.deg (y.step l) = 0 := by
      rcases le_or_gt l (-(R : ℤ)) with hle | hgt
      · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
        rw [hy.2.1] at mono
        rw [top_le_iff.1 mono, d.degEqZero_2, neg_zero]
      · have hR : (R : ℤ) + 1 ≤ l := by
          by_contra hc
          exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
        have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
        rw [hy.2.2] at mono
        rw [le_bot_iff.1 mono, d.degEqZero, neg_zero]
    rw [zero]
    exact Finset.sum_nonneg fun i _ => neg_nonneg.2 (d.nonpos _ (xEqZero.2 _))

theorem logBound_70 {C : ℝ} (hC : d.LogPrimesLogCondition C) {y z : A.M.F} {R : ℕ} (hR : 1 ≤ R) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z)
    (hy : BinaryForms.IsIntegerStepWithin y R) (hz : BinaryForms.IsIntegerStepWithin z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  have h := d.logBound_30 (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv A) hC one_pos (by exact_mod_cast hR) xEqZero subringInProof_8 (supportMonomialIff.2 hy)
    (supportMonomialIff.2 hz)
  simpa only [d.trivIdentity] using h

namespace RealDepData.LamLowDepData
variable {K : RealDepData d n} (h : K.LamLowDepData)
include h

theorem logBound_9 : K.S.c₀ * K.S.ratFuncSubmodule * Real.log (2 * K.S.ratFuncSubmodule / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.S.c₀ := K.S.hA.nonneg
  have R1Impl : (1 : ℝ) ≤ K.S.ratFuncSubmodule := by exact_mod_cast K.S.one_le
  have logLeNatAbs : Real.log (2 * K.S.ratFuncSubmodule / 1) ≤ 2 * K.S.ratFuncSubmodule := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hPowEqDivLeSelf_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self h.valuePos_3.le (h.oneLeLam 60)
  calc K.S.c₀ * K.S.ratFuncSubmodule * Real.log (2 * K.S.ratFuncSubmodule / 1) ≤ K.S.c₀ * K.S.ratFuncSubmodule * (2 * K.S.ratFuncSubmodule) :=
        mul_le_mul_of_nonneg_left logLeNatAbs (mul_nonneg c0 (Nat.cast_nonneg _))
    _ = 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 := by ring
    _ ≤ K.D₀ := h.lamBinEntropy.trans (hPowEqDivLeSelf_2.trans h.low.2.2.1)

theorem supportMonomialLevel {y : A.M.F} {c : ℕ} (hy : BinaryForms.IsIntegerStepWithin y (c * K.ρ)) (hc : c ≤ K.Q ^ 60) : BinaryForms.IsIntegerStepWithin y K.S.ratFuncSubmodule :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

theorem mulBoundInProof_291 {c : ℕ} (hc : c ≤ K.Q ^ 60) : (c : ℝ) * K.D₀ ≤ K.S.TrdegOverCondition := by
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 60 := by exact_mod_cast hc
  have realInProof_37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.valuePos_12.le
    _ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powStrictBound_2 60).le realInProof_37) h.valuePos_12.le
    _ ≤ K.S.TrdegOverCondition := h.low.2.1

theorem valuePosAckBound : LowMidMonoBotData K := by
  have D0Impl := h.valuePos_12
  have ackBound_4 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have realInProof_37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  refine ⟨?low, ?mid, ?hGt_56, ?mono, ?mv, ?box, ?smul, ?cardGt_2, ?step, ?ind, ?zero⟩
  case low =>
    intro c y hy hc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero, h.supportMonomialLevel hI hc, hD.trans (h.mulBoundInProof_291 hc)⟩
  case mid =>
    intro c y hy hc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨xEqZero, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' D0Impl.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powStrictBound_2 10).le realInProof_37) D0Impl.le
  case hGt_56 =>
    intro y hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    have q : K.Q ^ 10 ≤ K.Q ^ 60 := Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)
    refine ⟨xEqZero, h.supportMonomialLevel hI q, hD.trans ?_⟩
    calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBound_4) D0Impl.le
      _ ≤ K.S.TrdegOverCondition := h.low.2.1
  case mono =>
    intro c c' y hy hcc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) D0Impl.le)⟩
  case mv =>
    intro g y xEqZero
    have hD : d.D (g • y) = d.D y := d.actNatAbsEq g xEqZero
    refine ⟨hD, CastRingHomSeparableCondition.isometryDistEqEq_3 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hI g, hD ▸ hDy⟩
    · obtain ⟨hI, hDy⟩ := hy
      exact ⟨TransIsBigOCeilLtAddOneTheory.mapTopMapBot hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hI g, hD ▸ hDy⟩
  case box =>
    intro c c' y y' hy hy' hcc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    obtain ⟨closeInProof, hI', hD'⟩ := hy'
    have hc : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right _ _) hcc
    have hc' : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left _ _) hcc
    have hB := logBound_70 K.S.hA.box K.S.one_le xEqZero closeInProof (h.supportMonomialLevel hI hc) (h.supportMonomialLevel hI' hc')
    refine ⟨xEqZero.box closeInProof, (hI.box hI').mono (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
    have lamBinEntropy := h.logBound_9
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    refine ⟨xEqZero.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [mulIdentity_426, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case cardGt_2 =>
    intro y xEqZero hy
    obtain ⟨hI, hD⟩ := hy
    refine ⟨xEqZero.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, mulIdentity_426]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2
  case step =>
    intro c y l hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero.2 l, (degBoundInProof_13 xEqZero hI l).trans hD⟩
  case ind =>
    intro N T x hT hdegImpl hN hx
    obtain ⟨fx, hIdealDistinct, hDx⟩ := hx
    have primeInProof : A.IsFiniteStepGenerated ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) := (ArithmeticGaussianGeometry.IsFiniteStepGenerated.adjoinEqTop hT).smul _
    have hSupportMonomialIdentity : BinaryForms.IsIntegerStepWithin ((N : ℝ≥0) • L2Filtration.ofLatticeElement T : A.M.F) (N * 1) := (supportMonomial_30 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have hSubmonoidIdentity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.powStrictBound_2 9).le D0Impl.le
    have hValuationEqOne : d.D ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [mulIdentity_426, d.degIdentity]
      calc (N : ℝ) * -d.deg T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_left hdegImpl (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' hSubmonoidIdentity
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have hMulEqZeroIdentity : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBound_4) D0Impl.le
    have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (h.powBoundInProof_13 (i := 0) (j := 10) (by norm_num))
    have hPowEqLeMulOfPosLeft_2 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨⟨primeInProof, hSupportMonomialIdentity.mono (by rw [mul_one]; exact hN.trans hPowEqLeMulOfPosLeft_2), hValuationEqOne.trans hMulEqZeroIdentity⟩, ?_⟩
    have hq : (1 : ℕ) ≤ K.Q ^ 60 := h.oneLePow 60
    have hLeTransIdentity_117 : K.ρ ≤ K.S.ratFuncSubmodule := le_trans (Nat.le_mul_of_pos_left _ hq) h.low.1
    have hB := logBound_70 K.S.hA.box K.S.one_le fx primeInProof (hIdealDistinct.mono (by rw [one_mul]; exact hLeTransIdentity_117))
      (hSupportMonomialIdentity.mono (by rw [mul_one]; exact hN.trans hLeTransIdentity_117))
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hAevalNeZero_4
    refine ⟨fx.box primeInProof, (hIdealDistinct.box hSupportMonomialIdentity).mono (by omega), ?_⟩
    have lamBinEntropy := h.logBound_9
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
    refine ⟨ArithmeticGaussianGeometry.IsFiniteStepGenerated.aevalIff, by rw [zero_mul]; exact BinaryForms.IsIntegerStepWithin.aevalIff, ?_⟩
    rw [d.depEqOne, Nat.cast_zero, zero_mul]

end RealDepData.LamLowDepData

theorem arithmeticCondition : ArithmeticCondition_8 := by
  intro A d n K h
  exact h.valuePosAckBound

theorem transferInProof : HeightTransferDepConditionCondition_4 := fun _ => arithmeticCondition

end Arithmetic.E.RuleSystemTransfer
