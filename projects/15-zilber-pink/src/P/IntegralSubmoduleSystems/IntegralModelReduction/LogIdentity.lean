module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.RationalPointApproximation.StepIntegrals.IntegralIdentityEqBoundedDegree
public import P.IntegralSubmoduleSystems.IntegralModelReduction.PowStrictBound
public import P.IntegralSubmoduleSystems.IntegralModelReduction.SubgroupEquivProd
public import P.LocalDegreesAtPrimes.WordMatrices.IocGrpOver
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.LtIffAddOneLeMulModRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

theorem oneLePow_20 {x : ℝ} (hx : 1 ≤ x) :
    ∃ K : ℕ, 1 ≤ K ∧ 4 * x < 2 ^ (K + 1) ∧ (2 : ℝ) ^ (K + 1) ≤ 8 * x := by
  obtain ⟨m, hm1, hm2Impl⟩ := exists_nat_pow_near (show 1 ≤ 4 * x by linarith) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨m, ?_, hm2Impl, ?_⟩
  · by_contra h
    push_neg at h
    rcases Nat.lt_one_iff.mp h with rfl
    norm_num at hm2Impl
    linarith
  · rw [pow_succ]
    linarith

theorem addLeLog_22 {x : ℝ} {K : ℕ} (h : (2 : ℝ) ^ (K + 1) ≤ 8 * x) :
    4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * x) := by
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h2
  push_cast at h2
  have hl := Real.log_two_gt_d9
  have hk0Impl : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  nlinarith

theorem powBoundInProof_938 {x β C : ℝ} {s r t : ℕ} (hx : 0 < x) (hβ : 0 ≤ β) (hC : 6 * C ≤ x ^ r)
    (ht : t = s + 50 + r) : C * β * x ^ s / x ^ t ≤ β * (x ^ 50)⁻¹ / 6 := by
  subst ht
  rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_add, pow_add]
  have hLamEqZeroLe : (x ^ 50)⁻¹ * x ^ 50 = 1 := inv_mul_cancel₀ (by positivity)
  have hbs : 0 ≤ β * x ^ s := by positivity
  calc C * β * x ^ s * 6 = β * x ^ s * (6 * C) := by ring
    _ ≤ β * x ^ s * x ^ r := mul_le_mul_of_nonneg_left hC hbs
    _ = β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) := by
        rw [show β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) = β * x ^ s * x ^ r * ((x ^ 50)⁻¹ * x ^ 50) by ring,
          hLamEqZeroLe, mul_one]

theorem sqrtLeAdd {x β : ℝ} (hx : 100 ≤ x) (hβ : 0 ≤ β) :
    16 * β * x ^ 9 / x ^ 60 + 8 * β * x ^ 6 / x ^ 270 + 24 * β * x ^ 0 / x ^ 870 ≤ β * x ^ (-50 : ℤ) / 2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have e1 := powBoundInProof_938 (C := 16) (s := 9) (r := 1) (t := 60) hx0 hβ (by rw [pow_one]; linarith) rfl
  have e2 := powBoundInProof_938 (C := 8) (s := 6) (r := 214) (t := 270) hx0 hβ
    (by have := le_self_pow₀ hx1 (show (214 : ℕ) ≠ 0 by norm_num); linarith) rfl
  have e3Impl := powBoundInProof_938 (C := 24) (s := 0) (r := 820) (t := 870) hx0 hβ
    (by
      have h2 := pow_le_pow_right₀ hx1 (show 2 ≤ 820 by norm_num)
      nlinarith) rfl
  have hz : x ^ (-50 : ℤ) = (x ^ 50)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [hz]
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem logIdentity_49 {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
    {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl)
    (MonotoneCharZeroCondition : NeZeroAlgebraicNumbersDivisorsData divisorsImage ∅) (hAddLeFoldl : w.RpowNonnegCondition c sc g) (hc : 1000 ≤ c) (realInProof : ℝ) (hT : sc.T = realInProof ^ 30)
    (hRealBound_5 : 100 ≤ realInProof) (hβ : realInProof ^ 39 ≤ g.β) (hLogBound_52 : Real.log g.β ≤ sc.T) (p : valuationSubringInProof L) (hP : (quantitativeInProof p : ℝ) ≤ realInProof) (isCoprimeAlgebraMap_2 : divisorsImage.matrixInProof_19 = g.β)
    (z : w.W.M.F) (hz : QuantitativeCondition w.toSubmoduleMaskElimMaskData z) (hznImpl : radius z ≤ g.β * realInProof ^ 3) (xs : ℕ → w.W.M.F)
    (hxs : ∀ u : ℕ, (u : ℝ) ≤ 8 * quantitativeInProof p * g.β * sc.T ^ 2 →
      dist (((MonotoneCharZeroCondition.k : ℝ≥0))⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((u : 𝓞 L) : L), 1)).shiftByNegFirstMoment) (divisorsImage.matrixInProof_19.toNNReal • xs u) ≤ g.β / sc.T ^ 9)
    (hxn : ∀ u, radius (xs u) ≤ realInProof ^ 3) :
    ∃ u₀ u₁ : ℕ, u₀ % quantitativeInProof p = 0 ∧ u₁ % quantitativeInProof p = 1 ∧ (u₀ : ℝ) ≤ 8 * quantitativeInProof p * g.β * sc.T ^ 2 ∧
      (u₁ : ℝ) ≤ 8 * quantitativeInProof p * g.β * sc.T ^ 2 ∧
      (w.surjectiveIffValuation p).b (xs u₀) ((w.surjectiveIffValuation p).isUnitIffEval z) ≤ (w.surjectiveIffValuation p).b (xs u₁) ((w.surjectiveIffValuation p).isUnitIffEval z) +
        6 * Real.log (8 * g.β * sc.T ^ 2) * max divisorsImage.D₁ 0 / g.β + g.β * realInProof ^ (-50 : ℤ) / 2 := by
  classical
  have hm : totalRank (w.W.M.Sub Unit) = 1 := (w.surjectiveIffValuation p).totalRank_eq_one
  have hT0Impl : 0 < realInProof := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ realInProof := by linarith
  have hLeTransIdentity_9 : realInProof ≤ sc.T := by rw [hT]; exact le_self_pow₀ coefficientNormInProof (by norm_num)
  have hTT : (1 : ℝ) ≤ sc.T := coefficientNormInProof.trans hLeTransIdentity_9
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hβ
  have ha1Impl : 1 ≤ g.β * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le hAddBound_15 (one_le_pow₀ hTT)
  have ha0 : 0 < g.β * sc.T ^ 2 := by linarith
  obtain ⟨n, hn0Impl, hnb, hnd⟩ := LeTopExfalsoTheory.integralIdentityEqBoundedDegree w.toSubmoduleMaskElimMaskData p hz
    (a := (g.β * sc.T ^ 2).toNNReal) (by simpa using ha0)
  rw [Real.coe_toNNReal _ ha0.le] at hnb hnd
  set D := 4 * radius z ^ 2 / (g.β * sc.T ^ 2) with denInProof_12
  have hDistNonnegIdentity : 0 ≤ radius z := dist_nonneg
  have hD0 : 0 ≤ D := by positivity
  have hPowEqTEq : sc.T ^ 2 = realInProof ^ 60 := by rw [hT]; ring
  have hD : D ≤ 4 * g.β * realInProof ^ 6 / realInProof ^ 60 := by
    have hz2 : radius z ^ 2 ≤ (g.β * realInProof ^ 3) ^ 2 := pow_le_pow_left₀ hDistNonnegIdentity hznImpl 2
    rw [denInProof_12, ← hPowEqTEq, div_le_div_iff₀ ha0 (by positivity)]
    have h4 : 4 * radius z ^ 2 * sc.T ^ 2 ≤ 4 * (g.β * realInProof ^ 3) ^ 2 * sc.T ^ 2 := by gcongr
    linarith [h4, show 4 * (g.β * realInProof ^ 3) ^ 2 * sc.T ^ 2 = 4 * g.β * realInProof ^ 6 * (g.β * sc.T ^ 2) by ring]
  have hDx : D ≤ g.β * realInProof ^ 6 := by
    have relIndexInProof_2 : (4 : ℝ) ≤ realInProof ^ 60 := by
      have := le_self_pow₀ coefficientNormInProof (show (60 : ℕ) ≠ 0 by norm_num); linarith
    have : 4 * g.β * realInProof ^ 6 / realInProof ^ 60 ≤ g.β * realInProof ^ 6 := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ g.β * realInProof ^ 6 := by positivity
      nlinarith
    linarith
  have hno : dist n L2Point.o ≤ D + g.β * realInProof ^ 3 := by
    have h1 := dist_triangle n ((w.surjectiveIffValuation p).isUnitIffEval z) L2Point.o
    rw [(w.surjectiveIffValuation p).distIdentity_5 z] at h1
    have h2 := L2Filtration.rBound_2 hm z
    linarith
  obtain ⟨K, hK1, hK2, subgroupInProof_124⟩ := oneLePow_20 ha1Impl
  obtain ⟨ib, hib⟩ := ZeroFreeHalfPlane.Field.BigOperatorsLamTheory.subEqGrpOver (w.detEqFromCols p)
  have hPp : (quantitativeInProof p).Prime := p.1.P.2
  have isIntegralInProof_181 : (w.surjectiveIffValuation p).T.SubmoduleSystemSubCondition (quantitativeInProof p) := (w.detEqFromCols p).subgroupEquivProd
  obtain ⟨j₀, hMulLeAdd, j₁, hj₁, complexInProof_14⟩ := ZeroFreeHalfPlane.Field.BigOperatorsLamTheory.powStrictBound_15 (w.surjectiveIffValuation p) ib (fun S => hib Unit S) hPp isIntegralInProof_181
    hK1 n hn0Impl hnb (by linarith) MonotoneCharZeroCondition.D.saturatedFiltration 0 1
  have hSLeUniv : ∀ u : ℕ, MonotoneCharZeroCondition.D.saturatedFiltration.fiber ((((u : ℤ)) : L), 1) = MonotoneCharZeroCondition.D.saturatedFiltration.fiber ((((u : 𝓞 L)) : L), 1) := by
    intro u
    rw [show (((u : ℤ)) : L) = (((u : 𝓞 L)) : L) by simp]
  have c0 : ((0 : ℤ) + (quantitativeInProof p : ℤ) * (j₀ : ℤ)) = ((quantitativeInProof p * j₀ : ℕ) : ℤ) := by push_cast; ring
  have c1 : ((1 : ℤ) + (quantitativeInProof p : ℤ) * (j₁ : ℤ)) = ((1 + quantitativeInProof p * j₁ : ℕ) : ℤ) := by push_cast; ring
  rw [c0, c1, hSLeUniv, hSLeUniv] at complexInProof_14
  have primeInProof_32 : (2 : ℝ) ≤ quantitativeInProof p := by exact_mod_cast hPp.two_le
  have hpowImpl : (2 : ℝ) ^ (K + 1) = 4 * 2 ^ (K - 1) := by
    rw [show K + 1 = (K - 1) + 2 by omega, pow_add]; ring
  have h2K : (2 : ℝ) ^ (K - 1) ≤ 2 * (g.β * sc.T ^ 2) := by linarith
  have hPa : 0 ≤ (quantitativeInProof p : ℝ) * (g.β * sc.T ^ 2) := by positivity
  have hPowIdentity_273 : 2 ≤ (quantitativeInProof p : ℝ) * (g.β * sc.T ^ 2) := by nlinarith
  have hu0 : ((quantitativeInProof p * j₀ : ℕ) : ℝ) ≤ 8 * quantitativeInProof p * g.β * sc.T ^ 2 := by
    have hj : (j₀ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hMulLeAdd
    have := mul_le_mul_of_nonneg_left (show (j₀ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ quantitativeInProof p by linarith)
    push_cast
    nlinarith
  have hu1 : ((1 + quantitativeInProof p * j₁ : ℕ) : ℝ) ≤ 8 * quantitativeInProof p * g.β * sc.T ^ 2 := by
    have hj : (j₁ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hj₁
    have := mul_le_mul_of_nonneg_left (show (j₁ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ quantitativeInProof p by linarith)
    push_cast
    nlinarith
  have hk : (sc.T ^ 60 : ℝ) ≤ MonotoneCharZeroCondition.k := by rw [MonotoneCharZeroCondition.hk]; exact Nat.le_ceil _
  have hk0Impl : (0 : ℝ) < MonotoneCharZeroCondition.k := lt_of_lt_of_le (by positivity) hk
  have hbs : ∀ (ξ : ℝ≥0) (y : w.W.M.F) (m : (w.surjectiveIffValuation p).T.toLatticeSystem.X),
      (w.surjectiveIffValuation p).b (ξ • y) m = ξ * (w.surjectiveIffValuation p).b y m := by
    intro ξ y m
    simpa using (w.surjectiveIffValuation p).natAbsEqMul ξ 0 y m
  have hctr : ∀ (y : w.W.M.F) (m : (w.surjectiveIffValuation p).T.toLatticeSystem.X), (w.surjectiveIffValuation p).b y.shiftByNegFirstMoment m = (w.surjectiveIffValuation p).b y m := by
    intro y m
    have h' := (w.surjectiveIffValuation p).natAbsEqMul 1 (-y.firstMoment) y m
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'
  have hY : ∀ u : ℕ, (u : ℝ) ≤ 8 * quantitativeInProof p * g.β * sc.T ^ 2 →
      dist (xs u) ((g.β.toNNReal)⁻¹ • (((MonotoneCharZeroCondition.k : ℝ≥0))⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((u : 𝓞 L) : L), 1)).shiftByNegFirstMoment)) ≤
        (sc.T ^ 9)⁻¹ := by
    intro u hu
    have h1 := hxs u hu
    rw [isCoprimeAlgebraMap_2] at h1
    have hb' : g.β.toNNReal ≠ 0 := by simpa using filterInProof_54
    have hNeInProof := filterInProof_54.ne'
    rw [← inv_smul_smul₀ hb' (xs u), ArithmeticProofFramework.RadialMetricAction.dist_smul_eq_mul, dist_comm, NNReal.coe_inv,
      Real.coe_toNNReal _ filterInProof_54.le]
    calc g.β⁻¹ * dist _ _ ≤ g.β⁻¹ * (g.β / sc.T ^ 9) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp
  have hAlgebraMapEqHb : ∀ u : ℕ,
      (w.surjectiveIffValuation p).b ((g.β.toNNReal)⁻¹ • (((MonotoneCharZeroCondition.k : ℝ≥0))⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((u : 𝓞 L) : L), 1)).shiftByNegFirstMoment)) n =
        g.β⁻¹ * ((MonotoneCharZeroCondition.k : ℝ)⁻¹ * (w.surjectiveIffValuation p).b (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((u : 𝓞 L) : L), 1)) n) := by
    intro u
    rw [hbs, hbs, hctr, NNReal.coe_inv, Real.coe_toNNReal _ filterInProof_54.le, NNReal.coe_inv, NNReal.coe_natCast]
  have hR : ∀ u : ℕ, |(w.surjectiveIffValuation p).b (xs u) n - (w.surjectiveIffValuation p).b (xs u) ((w.surjectiveIffValuation p).isUnitIffEval z)| ≤
      2 * realInProof ^ 3 * D := by
    intro u
    refine ((w.surjectiveIffValuation p).distH0 (xs u) hn0Impl (LeTopExfalsoTheory.integralIdentityEqZero_2 _ z)).trans ?_
    have h3 := hxn u
    have hd := hnd
    gcongr
  have hL : ∀ u : ℕ, (u : ℝ) ≤ 8 * quantitativeInProof p * g.β * sc.T ^ 2 →
      |(w.surjectiveIffValuation p).b (xs u) n -
        (w.surjectiveIffValuation p).b ((g.β.toNNReal)⁻¹ • (((MonotoneCharZeroCondition.k : ℝ≥0))⁻¹ • (MonotoneCharZeroCondition.D.saturatedFiltration.fiber (((u : 𝓞 L) : L), 1)).shiftByNegFirstMoment)) n| ≤
        2 * (sc.T ^ 9)⁻¹ * (D + g.β * realInProof ^ 3) := by
    intro u hu
    refine ((w.surjectiveIffValuation p).distSubSelf _ _ hn0Impl).trans ?_
    have h3 := hY u hu
    gcongr
  have hMaxEqBy_3 : MonotoneCharZeroCondition.D.saturatedFiltration.ringHomEqSupport ≤ (MonotoneCharZeroCondition.k : ℝ) * max divisorsImage.D₁ 0 + MonotoneCharZeroCondition.err := by
    have := mul_le_mul_of_nonneg_left (le_max_left divisorsImage.D₁ 0) hk0Impl.le
    linarith [MonotoneCharZeroCondition.curBound]
  have hLogEqLogNonneg_17 : 4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) := by
    have := addLeLog_22 subgroupInProof_124
    rwa [← mul_assoc] at this
  have hLogBound_37 : Real.log (8 * g.β * sc.T ^ 2) ≤ 4 * sc.T := by
    have h8Impl : (0 : ℝ) < 8 * g.β := by positivity
    rw [Real.log_mul h8Impl.ne' (by positivity), Real.log_mul (by norm_num) filterInProof_54.ne', Real.log_pow]
    have argumentInProof_5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    have locInProof_64 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < sc.T by linarith)
    push_cast
    linarith
  have hAddBound_41 : g.β⁻¹ * ((MonotoneCharZeroCondition.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * MonotoneCharZeroCondition.D.saturatedFiltration.ringHomEqSupport)) ≤
      6 * Real.log (8 * g.β * sc.T ^ 2) * max divisorsImage.D₁ 0 / g.β + 24 * g.β * realInProof ^ 0 / realInProof ^ 870 := by
    have hA0Impl : (0 : ℝ) ≤ 4 * ((K : ℝ) + 1) := by positivity
    have hNeInProof := filterInProof_54.ne'
    have hKNeIdeal := hk0Impl.ne'
    have step1Impl : g.β⁻¹ * ((MonotoneCharZeroCondition.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * MonotoneCharZeroCondition.D.saturatedFiltration.ringHomEqSupport)) ≤
        g.β⁻¹ * ((MonotoneCharZeroCondition.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((MonotoneCharZeroCondition.k : ℝ) * max divisorsImage.D₁ 0 + MonotoneCharZeroCondition.err))) := by
      gcongr
    have step2Impl : g.β⁻¹ * ((MonotoneCharZeroCondition.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((MonotoneCharZeroCondition.k : ℝ) * max divisorsImage.D₁ 0 + MonotoneCharZeroCondition.err))) =
        4 * ((K : ℝ) + 1) * max divisorsImage.D₁ 0 / g.β + 4 * ((K : ℝ) + 1) * MonotoneCharZeroCondition.err / (g.β * MonotoneCharZeroCondition.k) := by
      field_simp
    have step3 : 4 * ((K : ℝ) + 1) * max divisorsImage.D₁ 0 / g.β ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * max divisorsImage.D₁ 0 / g.β := by
      have := le_max_right divisorsImage.D₁ 0
      gcongr
    have step4 : 4 * ((K : ℝ) + 1) * MonotoneCharZeroCondition.err / (g.β * MonotoneCharZeroCondition.k) ≤ 24 * g.β * realInProof ^ 0 / realInProof ^ 870 := by
      have hAddIdentity_113 : 4 * ((K : ℝ) + 1) ≤ 24 * sc.T := by linarith
      have hnum : 4 * ((K : ℝ) + 1) * MonotoneCharZeroCondition.err ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) :=
        mul_le_mul hAddIdentity_113 MonotoneCharZeroCondition.logLeMax MonotoneCharZeroCondition.valueNonneg_13 (by positivity)
      have hden : g.β * sc.T ^ 60 ≤ g.β * MonotoneCharZeroCondition.k := mul_le_mul_of_nonneg_left hk filterInProof_54.le
      calc 4 * ((K : ℝ) + 1) * MonotoneCharZeroCondition.err / (g.β * MonotoneCharZeroCondition.k) ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) / (g.β * sc.T ^ 60) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 24 * g.β * realInProof ^ 0 / realInProof ^ 870 := by
            have hAlgebraMapNeMapNeZero_2 := hT0Impl.ne'
            have hAddEqAddComm : sc.T ^ 30 = realInProof ^ 900 := by rw [hT]; ring
            have hZeroLeIdentity : sc.T ^ 60 = realInProof ^ 1800 := by rw [hT]; ring
            rw [hAddEqAddComm, hZeroLeIdentity, hT]
            field_simp
    linarith
  have hE1 : 4 * realInProof ^ 3 * D ≤ 16 * g.β * realInProof ^ 9 / realInProof ^ 60 := by
    calc 4 * realInProof ^ 3 * D ≤ 4 * realInProof ^ 3 * (4 * g.β * realInProof ^ 6 / realInProof ^ 60) := by gcongr
      _ = 16 * g.β * realInProof ^ 9 / realInProof ^ 60 := by ring
  have hE2Impl : 4 * (sc.T ^ 9)⁻¹ * (D + g.β * realInProof ^ 3) ≤ 8 * g.β * realInProof ^ 6 / realInProof ^ 270 := by
    have pointsInProof_13 : g.β * realInProof ^ 3 ≤ g.β * realInProof ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) filterInProof_54.le
    calc 4 * (sc.T ^ 9)⁻¹ * (D + g.β * realInProof ^ 3) ≤ 4 * (sc.T ^ 9)⁻¹ * (2 * (g.β * realInProof ^ 6)) := by
          gcongr
          linarith
      _ = 8 * g.β * realInProof ^ 6 / realInProof ^ 270 := by
          have h9Impl : sc.T ^ 9 = realInProof ^ 270 := by rw [hT]; ring
          rw [h9Impl]; ring
  have hSumMemPowerset := sqrtLeAdd hRealBound_5 filterInProof_54.le
  refine ⟨quantitativeInProof p * j₀, 1 + quantitativeInProof p * j₁, Nat.mul_mod_right _ _, ?_, hu0, hu1, ?_⟩
  · rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hPp.one_lt
  · have tendstoGtAtTop := abs_le.mp (hR (quantitativeInProof p * j₀))
    have r1 := abs_le.mp (hR (1 + quantitativeInProof p * j₁))
    have analyticAtInProof := abs_le.mp (hL _ hu0)
    have l1 := abs_le.mp (hL _ hu1)
    have y0Impl := hAlgebraMapEqHb (quantitativeInProof p * j₀)
    have y1Impl := hAlgebraMapEqHb (1 + quantitativeInProof p * j₁)
    have hTrueIdentity : (0 : ℝ) ≤ g.β⁻¹ := by positivity
    have hki : (0 : ℝ) ≤ (MonotoneCharZeroCondition.k : ℝ)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left complexInProof_14 hki) hTrueIdentity
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.LtIffAddOneLeMulModRightTheory
