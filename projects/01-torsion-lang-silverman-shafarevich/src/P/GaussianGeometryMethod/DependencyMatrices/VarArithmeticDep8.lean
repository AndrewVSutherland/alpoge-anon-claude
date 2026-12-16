import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

section
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem addBound_196 {K : RealDepData d n} (hK : K.LamLowDepData) : K.realInProof_2 + K.S.memOfValuationLeOne ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundInProof_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powStrictBound_2 60).le
  show _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem divLeSelfValuePosLe {K : RealDepData d n} (hK : K.LamLowDepData) : K.L ≤ K.J :=
  div_le_self hK.valuePos_3.le (hK.oneLeLam 13)

theorem depInProof_114 {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.LamLowDepData) (pderivGt : RangeInclusionDepDepData K dep τ)
    (R : DepSubmoduleSubgroupEquivDepData K dep τ) (β : FamElimInrDepNilData dep) (i : ℕ) (hi : i + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) :
    K.SubmoduleFactorialBoundCardSizesData R.Z (logHeightLeFinrank_2 K dep) (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i) (depInProof_5 K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (pderivGt.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity β)).2.1
  have hi0Impl : i ≤ K.Q ^ 13 + 1 := (Nat.le_succ i).trans hi1
  refine ⟨R.hElimGt, fun δ => (pderivGt.size δ).2, pderivGt.card.1, ?_, ?_, R.toPDet.1, R.toPDet.2, ?_, pderivGt.sum.2.1⟩
  · intro h
    have := (pderivGt.inlInjEqEq β β (i + 1) i hi1 hi0Impl h).2
    omega
  · rw [pderivGt.hDepEqAdd β i hi0Impl, pderivGt.hDepEqAdd β (i + 1) hi1]
    have h1 := addBound_196 hK
    have h2 := hK.logDetEqMax.2.1
    push_cast
    linarith
  · have e1 : (fun j => depInProof_5 K dep τ (zModGtSub K dep β (i + 1), j)) = depInProof_3 (G.FamElimInrDepNilData.matrixDep β) (i + 1) :=
      funext fun j => pderivGt.hDepIdentity_2 β (i + 1) j hi
    have e0 : (fun j => depInProof_5 K dep τ (zModGtSub K dep β i, j)) = depInProof_3 (G.FamElimInrDepNilData.matrixDep β) i :=
      funext fun j => pderivGt.hDepIdentity_2 β i j (Nat.le_of_succ_le hi)
    rw [e1, e0]
    exact pderivGt.lamBound_6 β i
end

theorem varArithmeticDep_2 : HeightTransferDepConditionCondition := by
  intro varArithmetic liouvilleInProof arithmeticCondition liouvilleInProof_17 A d n ι _ _ K dep τ hK hS R finrankBound_7 M hFinrankBoundBound hM hMb
  obtain ⟨-, -, -, -, -, -, -, primesCondition_2, hBHq, primesCard, cardTransLt, arithmeticInProof_110, -, filterPrimes_3, -⟩ := varArithmetic.leAddRightGood
  obtain ⟨-, -, -, transfer, -⟩ := varArithmetic.rep
  have hN := hK.num
  have pderivGt := liouvilleInProof K dep τ hN hS
  have matrixIdentity_5 := arithmeticCondition K hN
  have hμ := hN.valueNonneg_10
  have stepsInProof := primesCard K.S (Finset.univ : Finset (DepMatrixCarrier K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + logHeightLeFinrank_2 K dep (zModGtSub K dep x.1 x.2) + K.realInProof_2 ≤ logHeightLeFinrank_2 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → SubgroupEquivSubmoduleCondition (A := A) (q := P) R.Z ((A.pl P).isUnitIffEval ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (zModGtSub K dep x.1 ((x.2 : ℕ) + 1))
          (v (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (zModGtSub K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.erImpl 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity x.1)
      · exact primesCondition_2 K.S _ _ _ _ (liouvilleInProof_17 K hK R.Z (logHeightLeFinrank_2 K dep) _ _ (depInProof_5 K dep τ) R.yp
          (depInProof_114 hN pderivGt R x.1 x.2 hx)) le_rfl fun P _ h _ => h
      · exact primesCondition_2 K.S 0 _ _ _ (arithmeticInProof_110 K.S _ fun P _ h => absurd h hx) hμ fun P _ h => h
  have hy₀ : K.S.SubmoduleCondition (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    refine matrixIdentity_5.low _ _ (matrixIdentity_5.smul (K.Q ^ 24) 1 R.y₀ R.depInProof_9.1) ?_
    rw [mul_one]
    exact Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num)
  have argumentInProof_3 := primesCard K.S finrankBound_7.toFinset K.S.lamBinEntropy_2
    (fun ω P => A.scalarColumnImage P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => primesCondition_2 K.S _ _ _ _
      (transfer K.S _ _ hy₀ (matrixIdentity_5.low 1 _ (R.depMatrix ω).1 (hN.oneLePow 60))) le_rfl fun P _ h => h.1
  have hLevelIdentity := filterPrimes_3 K.S M (K.Q * K.J) hM (by simpa [Int.cast_abs] using hMb)
  have univInvFun := hBHq K.S _ _ _ _ (hBHq K.S _ _ _ _ stepsInProof argumentInProof_3) hLevelIdentity
  have hU : ((Finset.univ : Finset (DepMatrixCarrier K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast pderivGt.card.2.1
  have hPowEqBy_17 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.relLe (show 1 ≤ 15 by norm_num)
  have hC : (finrankBound_7.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le finrankBound_7).trans hFinrankBoundBound) hPowEqBy_17
  have hValuationSubringNonneg_3 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hN.relLe (show 1 ≤ 20 by norm_num)
  have realInProof_73 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right hValuationSubringNonneg_3 hN.valuePos_3.le).trans hN.powBoundInProof_83
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.leTransOnePosLe]) hμ
  have hUnitsIdentity_2 := mul_le_mul_of_nonneg_right hU hμ
  have hClosureMembership := mul_le_mul hC hN.lamBinEntropy_2.2.1 hN.lamBinEntropy_2.1 (hN.powStrictBound_2 15).le
  have hmarkedImpl := mul_le_mul_of_nonneg_right (hN.powLeF (show 15 < 60 by norm_num)) hμ
  have mvPowerSeriesConstantCoeff_6 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.powStrictBound_2 15).le hμ
  obtain ⟨q, hq, ⟨hqS, hqCImpl⟩, hMStrictBound, -⟩ := cardTransLt K.S _ _ univInvFun (hN.xLtCard (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.S.memOfValuationLeOne := (K.S.hP q hq).2
  have hLqNonneg : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hIntermediateFieldMembership := addBound_196 hN
  have hLogEqLogNonneg_34 := hN.logDetEqMax.2.1
  have hzJ := hN.logDetEqMax.2.2.1
  have fieldRangeInProof_3 := divLeSelfValuePosLe hN
  have hpos : 0 ≤ (K.L - K.realInProof_2) / Real.log (q : ℕ) := div_nonneg (by linarith) hLqNonneg.le
  have hhi : (⌊(K.L - K.realInProof_2) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) ≤ K.L - K.realInProof_2 :=
    (le_div_iff₀ hLqNonneg).1 (Nat.floor_le hpos)
  have hlo : K.L - K.realInProof_2 < ((⌊(K.L - K.realInProof_2) / Real.log (q : ℕ)⌋₊ : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ hLqNonneg).1 (Nat.lt_floor_add_one _)
  have hmpos : 0 < ⌊(K.L - K.realInProof_2) / Real.log (q : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div hLqNonneg).2 (by linarith))
  refine ⟨q, ⌊(K.L - K.realInProof_2) / Real.log (q : ℕ)⌋₊, ⟨hq, hmpos, by linarith, hhi, fun β i hi => ?_⟩, hMStrictBound,
    fun ω hω => hqCImpl ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (pderivGt.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity β)).2.1)
  have hMatrixBound : (⌊(K.L - K.realInProof_2) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) + logHeightLeFinrank_2 K dep (zModGtSub K dep β i) + K.realInProof_2 ≤
      logHeightLeFinrank_2 K dep (zModGtSub K dep β (i + 1)) := by
    rw [pderivGt.hDepEqAdd β i hi1.le, pderivGt.hDepEqAdd β (i + 1) hi1]
    push_cast
    linarith
  exact hqS ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hMatrixBound (by linarith [hN.logDetEqMax.1])

end Arithmetic.E.RuleSystemTransfer
