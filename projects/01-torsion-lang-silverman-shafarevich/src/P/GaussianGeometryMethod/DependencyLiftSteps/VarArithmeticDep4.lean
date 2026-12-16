import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (depInProof_3)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace DepStdCondition

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem addBound_196 {K : RealDepData A n} (hK : K.LamLowDepData) : K.realInProof_2 + K.S.memOfValuationLeOne ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundInProof_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powStrictBound_2 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem mulBoundInProof_128 {K : RealDepData A n} (hK : K.LamLowDepData) : 2 * K.realInProof_2 ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundInProof_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 := hK.logDetEqMax.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powStrictBound_2 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem divLeSelfValuePosLe {K : RealDepData A n} (hK : K.LamLowDepData) : K.L ≤ K.J :=
  div_le_self hK.valuePos_3.le (hK.oneLeLam 13)

theorem lowIdentity_8 {K : RealDepData A n} (hK : K.LamLowDepData) (matrixIdentity_5 : LowMidMonoBotData K) {c : ℕ} (y : A.M.F)
    (hy : K.SubmoduleCondition_8 (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.SubmoduleCondition (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine matrixIdentity_5.low _ _ (matrixIdentity_5.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.hLe_4; omega) (by omega)

theorem logBound_235 (liouvilleInProof_17 : StdLogCondition) {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.LamLowDepData) (matrixIdentity_5 : MonoAndAllPData K.S) (pderivGt : RangeInclusionDepDepData K dep τ) (R : DepSubmoduleSubgroupEquivDepData K dep τ) (x : DepMatrixCarrier K dep) :
    K.S.EvalGtNcardCondition K.μ fun P => (x.2 : ℕ) + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + logHeightLeFinrank_2 K dep (zModGtSub K dep x.1 x.2) + K.realInProof_2 ≤
        logHeightLeFinrank_2 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      SubgroupEquivSubmoduleCondition (X := A.X P.1) R.Z ((A.natDegreeNeEval_2 P.1).isUnitIffEval ((m : ℝ≥0) • R.yp))
        (powNeZero (updateTop (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) (zModGtSub K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.erImpl 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (pderivGt.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity x.1)).2.1
    have hi0Impl : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have hNeInProof : zModGtSub K dep x.1 ((x.2 : ℕ) + 1) ≠ zModGtSub K dep x.1 x.2 := by
      intro h
      have := (pderivGt.inlInjEqEq _ _ _ _ hi1 hi0Impl h).2
      omega
    have hSubalgebraMemArithmetic : IntMetricSpaceMulActionDepClass.int (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) = IntMetricSpaceMulActionDepClass.int (zModGtSub K dep x.1 x.2) :=
      (pderivGt.kind.1 _ _).trans (pderivGt.kind.1 _ _).symm
    have hMatrixBound : logHeightLeFinrank_2 K dep (zModGtSub K dep x.1 x.2) + 2 * K.realInProof_2 ≤
        logHeightLeFinrank_2 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [pderivGt.hDepEqAdd _ _ hi0Impl, pderivGt.hDepEqAdd _ _ hi1]
      have := mulBoundInProof_128 hK
      push_cast
      linarith
    have e1 : (fun j => depInProof_5 K dep τ (zModGtSub K dep x.1 ((x.2 : ℕ) + 1), j)) =
        depInProof_3 (G.FamElimInrDepNilData.matrixDep x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => pderivGt.hDepIdentity_2 _ _ j hx
    have e0 : (fun j => depInProof_5 K dep τ (zModGtSub K dep x.1 x.2, j)) = depInProof_3 (G.FamElimInrDepNilData.matrixDep x.1) x.2 :=
      funext fun j => pderivGt.hDepIdentity_2 _ _ j (Nat.le_of_succ_le hx)
    have hint : SubMembershipCondition (fun j => depInProof_5 K dep τ (zModGtSub K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => depInProof_5 K dep τ (zModGtSub K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact pderivGt.lamBound_6 x.1 x.2
    exact matrixIdentity_5.mono (liouvilleInProof_17 K hK R.Z (logHeightLeFinrank_2 K dep) _ _ (depInProof_5 K dep τ) R.yp R.hElimGt
      (fun δ => (pderivGt.size δ).2) pderivGt.card.1 hNeInProof hSubalgebraMemArithmetic hMatrixBound R.toPDet.1 R.toPDet.2 hint) le_rfl
      fun P _ h _ => h
  · exact matrixIdentity_5.mono (matrixIdentity_5.of_forall (q := fun _ => True) fun _ _ => trivial) hK.valueNonneg_10
      fun _ _ _ h => absurd h hx

end DepStdCondition

open DepStdCondition in
theorem varArithmeticDep_2 : HeightTransferDepConditionCondition := by
  intro finishInProof transfer liouvilleInProof arithmeticCondition liouvilleInProof_17 A n ι _ _ K dep τ hN hS R finrankBound_7 M hFinrankBoundBound hM hMb
  have matrixIdentity_5 := finishInProof K.S
  have pderivGt := liouvilleInProof K dep τ hN hS
  have mk := arithmeticCondition K hN
  have hμ := hN.valueNonneg_10
  have hAlgebraMapNeZero := hN.lamBinEntropy_2.1
  have hMemFilterDistinct := hN.leMulOfOneLeLeftMulLeMulOfNonnegLe
  have stepsInProof := matrixIdentity_5.all (Finset.univ : Finset (DepMatrixCarrier K dep)) K.μ _
    fun x _ => logBound_235 liouvilleInProof_17 hN matrixIdentity_5 pderivGt R x
  have hMatrixIdentityIdentity_2 := matrixIdentity_5.all (Finset.range K.j₀) (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2)
    (fun l P => A.B.scalarColumnImage P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.scalarColumnImage P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.existsMatrixDiagonal.2.2 l (Finset.mem_range.1 hl).le).1
      have hSubmoduleIdentity_20 := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.hLe_4; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have hLowIdentity_7 := mk.low _ _ hSubmoduleIdentity_20 (Nat.pow_le_pow_right hQ (by norm_num))
      exact matrixIdentity_5.and
        (matrixIdentity_5.mono (transfer K.S _ _ (lowIdentity_8 hN mk _ hU le_rfl) hLowIdentity_7).2.2 le_rfl
          fun _ _ h => h.1)
        (matrixIdentity_5.mono (transfer K.S _ _ (lowIdentity_8 hN mk _ hSubmoduleIdentity_20 le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.SubmoduleCondition (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.existsMatrixDiagonal.2.2 0 (Nat.zero_le _)).1
    rw [R.existsMatrixDiagonal.1] at h0
    exact lowIdentity_8 hN mk _ h0 (by norm_num)
  have argumentInProof_3 := matrixIdentity_5.all finrankBound_7.toFinset K.S.lamBinEntropy_2
    (fun ω P => A.B.scalarColumnImage P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => matrixIdentity_5.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.depInProof_16 ω).1 (hN.oneLePow 200))).2.2 le_rfl fun _ _ h => h.1
  have hLevelIdentity := matrixIdentity_5.depth M (K.Q * K.J) hM hMb
  have univInvFun := matrixIdentity_5.and (matrixIdentity_5.and (matrixIdentity_5.and stepsInProof hMatrixIdentityIdentity_2) argumentInProof_3) hLevelIdentity
  have hPowEqBy_17 := hN.powStrictBound_2 15
  have hU : ((Finset.univ : Finset (DepMatrixCarrier K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast pderivGt.card.2.1
  have hQ1Impl : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.relLe (show 1 ≤ 15 by norm_num)
  have hQ2Impl : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.powStrictBound_2 2]) (hN.powLeF (show 2 < 15 by norm_num))
  have hC : (finrankBound_7.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le finrankBound_7).trans hFinrankBoundBound) hQ1Impl
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have realInProof_73 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.relLe (show 1 ≤ 20 by norm_num))
      hN.valuePos_3.le).trans hN.powBoundInProof_83
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC hMemFilterDistinct hAlgebraMapNeZero hPowEqBy_17.le
  have t3Impl : ((Finset.range K.j₀).card : ℝ) * (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.powStrictBound_2 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right hQ2Impl hμ
  have univPiFinset : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.leTransOnePosLe]) hQ1Impl) hμ
  have hmarkedImpl := mul_le_mul_of_nonneg_right (hN.powLeF (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, hSubringGtMvPolynomial⟩, hPc⟩, hNatDegreeLeN⟩ := matrixIdentity_5.cardInProof_4 univInvFun (hN.xLtCard (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.memOfValuationLeOne := (K.S.hP P hP).2
  have hLqNonneg : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have hIntermediateFieldMembership := addBound_196 hN
  have fieldRangeInProof_3 := divLeSelfValuePosLe hN
  have hzJ := hN.logDetEqMax.2.2.1
  have hzs := hN.logDetEqMax.1
  have hpos : 0 ≤ (K.L - K.realInProof_2) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) hLqNonneg.le
  have hhi : (⌊(K.L - K.realInProof_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.realInProof_2 :=
    (le_div_iff₀ hLqNonneg).1 (Nat.floor_le hpos)
  have hlo : K.L - K.realInProof_2 <
      ((⌊(K.L - K.realInProof_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ hLqNonneg).1 (Nat.lt_floor_add_one _)
  have hmpos : 0 < ⌊(K.L - K.realInProof_2) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div hLqNonneg).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.realInProof_2) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.subInProof P hP).2, hmpos, by linarith, hhi, fun β i hi => ?_,
      fun l hl => hSubringGtMvPolynomial l (Finset.mem_range.2 hl)⟩, hNatDegreeLeN,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (pderivGt.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity β)).2.1)
  have hMatrixBound : (⌊(K.L - K.realInProof_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      logHeightLeFinrank_2 K dep (zModGtSub K dep β i) + K.realInProof_2 ≤ logHeightLeFinrank_2 K dep (zModGtSub K dep β (i + 1)) := by
    rw [pderivGt.hDepEqAdd β i hi1.le, pderivGt.hDepEqAdd β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hMatrixBound (by linarith)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
