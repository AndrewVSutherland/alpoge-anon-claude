module

public import P.GaloisReductionEstimates.ResidueInvariance.SubmonoidEndHaveIPrime
public import P.GaloisReductionEstimates.ResidueInvariance.SubmonoidEndBound
public import P.GaloisReductionEstimates.ResidueInvariance.PolynomialIdentityLeSubmonoidEnd
public import P.GaloisReductionEstimates.ResidueInvariance.PowLeRes
public import P.GaloisReductionEstimates.ResidueInvariance.HyyHy
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.Swap
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.MvPolynomial
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.AdjoinEqPow
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.LogLePow2
public import P.GaloisReductionEstimates.ResidueInvariance.MatrixLeSubring
public import P.Framework.SubmoduleSystems.CAT0Geometry.ShiftConst

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace TsubPosOfLtZpowNonnegTheory

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p}

theorem xLeSqrt {x a : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a) (h : x ^ 2 ≤ a) : x ≤ a := by
  nlinarith

theorem nLeSubring {n x subringInProof_16 T : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (insertOnePoint : 1 ≤ subringInProof_16) (hT : 100 ≤ T) (hxZImpl : x ^ 2 ≤ subringInProof_16)
    (h : n ^ 2 ≤ x ^ 2 + (x + 1) * T ^ (-8 : ℤ)) : n ≤ 2 * subringInProof_16 := by
  have hderivPowAt : T ^ (-8 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have hPowEqZpowNonneg : 0 ≤ T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have hx' := xLeSqrt hx insertOnePoint hxZImpl
  have h2 : n ^ 2 ≤ (2 * subringInProof_16) ^ 2 := by nlinarith
  nlinarith

end TsubPosOfLtZpowNonnegTheory

open TsubPosOfLtZpowNonnegTheory in
theorem neZeroLeExp_2 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] (N : ℕ) [NeZero N]
    (AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : ExtSpecSubgroupEquivToExtData w.toExt)
    (p : valuationSubringInProof L) (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p) (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) →
    conePairing Q.submonoidEndRes_2 Q.submonoidEndHaveIPrime_2 ≤ conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.u') + K * Q.subringInProof_16 ^ K * (Q.realInProof_3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w sc g c σ₀ i1Impl i2Impl carrierInProof_13 carrierInProof_14 i3Impl i4Impl powBoundInProof_12 powDivisibility N mulLePow_6 AlgebraicNumbersImpl addBound_23 C oneBound_24 powBoundInProof_48 cp p S Q ha
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hθ₀ := Q.hRealNonneg
  have insertOnePoint := Q.hOneLeSubring
  have hClosedBallMembership : 0 ≤ Q.realInProof_3 + sc.T⁻¹ := by have := inv_nonneg.2 (show (0 : ℝ) ≤ sc.T by linarith); linarith
  suffices hmainImpl : conePairing Q.submonoidEndRes_2 Q.submonoidEndHaveIPrime_2 ≤
      conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.u') + 100 * Q.subringInProof_16 ^ 6 * (Q.realInProof_3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) by
    have h6Impl : Q.subringInProof_16 ^ 6 ≤ Q.subringInProof_16 ^ (100 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le insertOnePoint (by norm_num)
    have hXe : 0 ≤ (Q.realInProof_3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg hClosedBallMembership _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6Impl (by norm_num : (0 : ℝ) ≤ 100)) hXe
    linarith
  obtain ⟨V₀, locInl, hpr, htrImpl⟩ := Q.toExtInProof_3 Q.D.c₀
  have hlh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ZpowNonnegZpowLeOneOfNonposTheory.logLePow_24 hT (NumberField.house_nonneg _) (Q.D.normLeHeight _)
  have hnDImpl := NeZeroAlgebraicNumbersCurData.powLeRes (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh V₀ locInl hpr _ htrImpl
  have hNLtE := NeZeroAlgebraicNumbersCurData.powLeRes_2 (D := Q.E) Q.u' Q.toExtInProof_5
  have hnx := Q.filterLeB.1
  have hny := Q.filterLeB.2.2
  have hByIdentity_93 : radius Q.D.submonoidEndRes ≤ 2 * Q.subringInProof_16 := nLeSubring (valueNonneg _) (valueNonneg _) insertOnePoint hT hnx hnDImpl
  have hLe_71 : radius Q.E.submonoidEndRes ≤ 2 * Q.subringInProof_16 := nLeSubring (valueNonneg _) (valueNonneg _) insertOnePoint hT hny hNLtE
  have hCoreIdentity_3 : radius Q.submonoidEndRes_2 = radius Q.D.submonoidEndRes := (Q.matrixIdentity_260 (S.polynomialIdentity Q.u')).1
  have hRangeIdentity_18 : radius Q.submonoidEndHaveIPrime_2 = radius Q.E.submonoidEndRes := (Q.matrixIdentity_260 (S.polynomialIdentity Q.u')).2.1
  have hSqrtIdentity_3 := xLeSqrt (valueNonneg _) insertOnePoint hnx
  have hPowLePowIffLeftIdentity := xLeSqrt (valueNonneg _) insertOnePoint hny
  rcases le_or_gt 1 (Q.realInProof_3 + sc.T⁻¹) with hX1 | hX1
  ·
    have h1 := (abs_le.mp (matrixLeMul Q.submonoidEndRes_2 Q.submonoidEndHaveIPrime_2)).2
    have h2 := (abs_le.mp (matrixLeMul (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.u'))).1
    rw [hCoreIdentity_3, hRangeIdentity_18] at h1
    have hXe : 1 ≤ (Q.realInProof_3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hX1 (by norm_num)
    have hZ2 : Q.subringInProof_16 * Q.subringInProof_16 ≤ Q.subringInProof_16 ^ 6 := by
      rw [← _root_.sq]
      exact pow_le_pow_right₀ insertOnePoint (by norm_num)
    have hp1 : radius Q.D.submonoidEndRes * radius Q.E.submonoidEndRes ≤ 2 * Q.subringInProof_16 * (2 * Q.subringInProof_16) :=
      mul_le_mul hByIdentity_93 hLe_71 (valueNonneg _) (by linarith)
    have hp2 : radius (S.polynomialIdentity (Q.xs Q.D.c₀)) * radius (S.polynomialIdentity Q.u') ≤ Q.subringInProof_16 * Q.subringInProof_16 :=
      mul_le_mul hSqrtIdentity_3 hPowLePowIffLeftIdentity (valueNonneg _) (by linarith)
    have hZ0 : 0 ≤ Q.subringInProof_16 ^ 6 := by positivity
    have h3 := mul_le_mul_of_nonneg_left hXe hZ0
    nlinarith
  ·
    have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans Q.D.logBound.1.2.2.2.1
    have filterInProof_54 : 0 < g.β := g.hValuePos
    have hValueNonneg_21 := g.hValuePos_2
    have hDivisorsImageIdentity_14 : g.β ≤ Q.E.divisorsImage.matrixInProof_19 := Q.E.divisorsImage.hMatrixBound_3
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have hOneLePowIdentity_7 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
    have hPowEqOneLePow_74 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
    have hValueNonneg_122 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := by linarith
    have hValueNonneg_110 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by linarith
    have hGalEqBy : 0 < Real.exp (-g.η) := Real.exp_pos _
    have hExpEqOneLeExp : Real.exp (-g.η) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have hLoNonneg_2 : 0 ≤ Q.E.lo := by linarith [Q.E.mulBoundInProof_2]
    have hHiNonneg : 0 ≤ Q.E.hi := hLoNonneg_2.trans Q.E.lo_le
    have hScInProof : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo ≤ g.β * Q.subringInProof_16 :=
      (mul_le_mul_of_nonneg_left Q.E.lo_le hValueNonneg_110).trans Q.hPowLeSubring.2
    have hZT : Q.subringInProof_16 ≤ sc.T ^ 2 := by
      refine Q.hSubringLePow.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    obtain ⟨θ, hPolynomialEqZero_3⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, hGalEqBy.le⟩, rfl⟩
    obtain ⟨hCur_4, hCStrictBound⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, filterInProof_54.le⟩, rfl⟩
    obtain ⟨toNNRealSubmodule_2, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = Q.E.lo := ⟨⟨_, hLoNonneg_2⟩, rfl⟩
    have hOneLeExp : θ < 1 := by rw [← NNReal.coe_lt_coe, hPolynomialEqZero_3, NNReal.coe_one]; exact hExpEqOneLeExp
    have hValuePos_26 : 0 < θ := by rw [← NNReal.coe_pos, hPolynomialEqZero_3]; exact hGalEqBy
    have hFderivLeP_2 : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt hOneLeExp
    obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * toNNRealSubmodule_2) := ⟨_, rfl⟩
    have htc : (t : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) := by
      rw [htd, NNReal.coe_mul, NNReal.coe_mul, hPolynomialEqZero_3, hloc]
      norm_cast
    obtain ⟨ε, hDerivativeIdentity_5⟩ : ∃ e : ℝ≥0, e = (1 - θ) * hCur_4 := ⟨_, rfl⟩
    have hInfinitePlace : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
      rw [hDerivativeIdentity_5, NNReal.coe_mul, NNReal.coe_sub hOneLeExp.le, NNReal.coe_one, hPolynomialEqZero_3, hCStrictBound]
    have hε0 : 0 < ε := by
      rw [hDerivativeIdentity_5]; exact mul_pos hFderivLeP_2 (by rw [← NNReal.coe_pos, hCStrictBound]; exact filterInProof_54)
    have hLe_100 : ε / (1 - θ) = hCur_4 := by rw [hDerivativeIdentity_5, mul_div_cancel_left₀ _ hFderivLeP_2.ne']
    have hSubEqBy : (t : ℝ) ≤ g.β * Q.subringInProof_16 := by
      rw [htc]
      exact (mul_le_of_le_one_left (mul_nonneg hValueNonneg_110 hLoNonneg_2) hExpEqOneLeExp.le).trans hScInProof
    obtain ⟨V₁, hV₁, hElimBound, hDen_3⟩ := Q.toExtInProof_6 Q.v₁
    rw [← Q.hEqInProof_2] at hElimBound
    have hOr : ∀ q, 2 * matrixInProof_92 sc g ≤ q → S.res.ValuationLamCondition Q.E.cur.D.saturatedFiltration OnePoint.infty q ≤ Q.E.hyyHy Q.realInProof_3 :=
      fun q hq => NeZeroAlgebraicNumbersCurData.resLeHyyHy (D := Q.E) Q.v₁ V₁ hV₁ hElimBound (Q.us Q.v₁) hDen_3 Q.realInProof_3 hθ₀ Q.hMatrixLeAdd q hq
    have hk0Impl : (0 : ℝ) ≤ Q.E.cur.k := Nat.cast_nonneg _
    have hMatrixNonneg_3 : 0 < Q.E.divisorsImage.matrixInProof_19 := by linarith
    have hCur : 0 ≤ Q.E.hyyHy Q.realInProof_3 := by
      unfold NeZeroAlgebraicNumbersCurData.hyyHy
      have : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
      positivity
    have hderivPowAt : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
    have hPowEqLeTrans_4 : 0 ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
    obtain ⟨rationalPointAlgebraicNumbersMem, subringIdentity_58⟩ : ∃ o : ℝ, o = ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.realInProof_3 + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.hyyHy Q.realInProof_3 / (Q.E.cur.k * Q.E.divisorsImage.matrixInProof_19)) + g.β * (radius (S.polynomialIdentity Q.u') + 1) * sc.T ^ (-8 : ℤ) +
        g.β * Q.E.hyyHy Q.realInProof_3 / (Q.E.cur.k * Q.E.divisorsImage.matrixInProof_19 ^ 2) := ⟨_, rfl⟩
    have hHyyHyIdentity_2 : 0 ≤ Q.E.hyyHy Q.realInProof_3 / (Q.E.cur.k * Q.E.divisorsImage.matrixInProof_19) := by positivity
    have hHyyHyIdentity : 0 ≤ g.β * Q.E.hyyHy Q.realInProof_3 / (Q.E.cur.k * Q.E.divisorsImage.matrixInProof_19 ^ 2) := by positivity
    have hPolynomialIdentityEqBy_6 : 0 ≤ g.β * (radius (S.polynomialIdentity Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      have := valueNonneg (S.polynomialIdentity Q.u'); positivity
    have hRealNonneg_2 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.realInProof_3 + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.hyyHy Q.realInProof_3 / (Q.E.cur.k * Q.E.divisorsImage.matrixInProof_19)) := by positivity
    have hY : Q.E.repEqZero Q.E.Y = Q.D.repEqZero Q.D.Y := by simp only [NeZeroAlgebraicNumbersCurData.repEqZero, Q.prodSingleGt]
    have hPowIdentity_19 : Q.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have hIsOpenEqIsOpenBall : Q.D.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have hCurEqPow_2 : Q.E.curInProof = 4 * sc.T ^ (-9 : ℤ) := rfl
    have hCurEqPow : Q.D.curInProof = 4 * sc.T ^ (-9 : ℤ) := rfl
    have hSqrtEqMulLeMulOfNonnegLeft : Q.submonoidEndHaveIPrime_2 = (submonoidEnd.valuationBound_3 (Λ := haveIPrime_2 p.1.P) (M := S.R))^[Q.b'] Q.E.submonoidEndRes := rfl
    have homogeneousInProof_2 : Q.submonoidEndRes_2 = (submonoidEnd.valuationBound_3 (Λ := haveIPrime_2 p.1.P) (M := S.R))^[Q.b] Q.D.submonoidEndRes := rfl
    have hg1 : (t : ℝ) * (Q.E.rangeIoiDivisorsImage + Q.realInProof_3) / θ - rationalPointAlgebraicNumbersMem ≤
        submonoidEnd.isIntegralToSubring OnePoint.infty (θ⁻¹ • (t • Q.D.repEqZero Q.D.Y)) Q.submonoidEndHaveIPrime_2 := by
      have hs : θ⁻¹ • (t • Q.D.repEqZero Q.D.Y) = ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * toNNRealSubmodule_2) • Q.D.repEqZero Q.D.Y := by
        rw [smul_smul, htd, inv_mul_cancel_left₀ hValuePos_26.ne']
      have hNeInProof : ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) ≠ 0 := by
        have := p.1.P.2.pos
        positivity
      rw [hs, hSqrtEqMulLeMulOfNonnegLeft, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.subIdentity_13, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.onePointIdentity_15,
        mul_div_cancel_left₀ _ hNeInProof]
      have hlowImpl := NeZeroAlgebraicNumbersCurData.hyyHyLeSubmonoidEnd (D := Q.E) hOr toNNRealSubmodule_2 hloc.le
      rw [hY, hloc, hPowIdentity_19] at hlowImpl
      have e1 : (t : ℝ) * (Q.E.rangeIoiDivisorsImage + Q.realInProof_3) / θ =
          ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo * (Q.E.rangeIoiDivisorsImage + Q.realInProof_3) := by
        rw [div_eq_iff (by rw [hPolynomialEqZero_3]; exact hGalEqBy.ne'), htc, hPolynomialEqZero_3]
        ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left hlowImpl hValueNonneg_110
      linarith [subringIdentity_58, hHyyHyIdentity, hPolynomialIdentityEqBy_6]
    have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * radius (S.polynomialIdentity Q.u') ^ 2 - rationalPointAlgebraicNumbersMem ≤
        submonoidEnd.isIntegralToSubring OnePoint.infty ((ε / (1 - θ)) • S.polynomialIdentity Q.u') Q.submonoidEndHaveIPrime_2 := by
      rw [hLe_100, hCStrictBound, hSqrtEqMulLeMulOfNonnegLeft, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.subIdentity_13, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.onePointIdentity_15]
      have hCardLeG : ((hCur_4 / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' := by
        rw [NNReal.coe_div, hCStrictBound]
        norm_cast
      have hMulEqMapMul : ((hCur_4 / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.divisorsImage.matrixInProof_19 := by
        rw [hCardLeG]
        exact (div_le_self filterInProof_54.le hPowEqOneLePow_74).trans hDivisorsImageIdentity_14
      have valuationAlgebraMap_5 := NeZeroAlgebraicNumbersCurData.resLeSubmonoidEnd (D := Q.E) hOr Q.u' Q.toExtInProof_5 _ hMulEqMapMul
      rw [hCardLeG] at valuationAlgebraMap_5
      have hinv : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹ = 1 :=
        mul_inv_cancel₀ (by linarith)
      have e2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * radius (S.polynomialIdentity Q.u') ^ 2 -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * (radius (S.polynomialIdentity Q.u') + 1) * sc.T ^ (-8 : ℤ) -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hyyHy Q.realInProof_3 / (Q.E.cur.k * Q.E.divisorsImage.matrixInProof_19 ^ 2)) =
          g.β * radius (S.polynomialIdentity Q.u') ^ 2 - g.β * (radius (S.polynomialIdentity Q.u') + 1) * sc.T ^ (-8 : ℤ) -
            g.β * Q.E.hyyHy Q.realInProof_3 / (Q.E.cur.k * Q.E.divisorsImage.matrixInProof_19 ^ 2) := by
        calc _ = (((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹) * (g.β * radius (S.polynomialIdentity Q.u') ^ 2 -
              g.β * (radius (S.polynomialIdentity Q.u') + 1) * sc.T ^ (-8 : ℤ) -
              g.β * Q.E.hyyHy Q.realInProof_3 / (Q.E.cur.k * Q.E.divisorsImage.matrixInProof_19 ^ 2)) := by ring
          _ = _ := by rw [hinv, one_mul]
      have := mul_le_mul_of_nonneg_left valuationAlgebraMap_5 hValueNonneg_110
      rw [e2] at this
      linarith
    have hg3 : conePairing (t • Q.D.repEqZero Q.D.Y) (S.polynomialIdentity Q.u') ≤ (t : ℝ) * (Q.E.rangeIoiDivisorsImage + Q.realInProof_3) := by
      have hMvPolynomialEqZero_3 : conePairing (Q.D.repEqZero Q.D.Y) (S.polynomialIdentity Q.u') ≤ Q.E.rangeIoiDivisorsImage + Q.realInProof_3 := by
        rw [matrixIdentity]
        exact ((S.resEqMatrix Q.quantitativeInProof_21 Q.quantitativeInProof_16 Q.toExtInProof_13 Q.toExtInProof_11).2.1).trans_le Q.hMatrixLeAdd_3
      rw [matrixIdentity_4]
      exact mul_le_mul_of_nonneg_left hMvPolynomialEqZero_3 (NNReal.coe_nonneg t)
    have hPowBound_78 : dist (Q.submonoidEndHaveIPrime_2.ringHomBound OnePoint.infty) (S.polynomialIdentity Q.u') ≤
        Q.E.curInProof + √(2 * Q.E.hyyHy Q.realInProof_3 / Q.E.cur.k) / Q.E.divisorsImage.matrixInProof_19 := by
      rw [hSqrtEqMulLeMulOfNonnegLeft, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.ringHomBound, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.onePointIdentity_15]
      exact NeZeroAlgebraicNumbersCurData.distLeHyyHy (D := Q.E) hOr Q.u' Q.toExtInProof_5
    have hSphereMembership := ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.mvPolynomialInProof_4 _ OnePoint.infty θ ε hValuePos_26 hOneLeExp hε0 hg1 hg2 hg3 hPowBound_78
    have hResEqBy := S.polynomialIdentity_12 Q.quantitativeInProof_21 Q.quantitativeInProof_16 Q.toExtInProof_13
    have ihInProof_2 : L2Filtration.IsOpposite (t • Q.D.repEqZero Q.D.Y) (t • S.polynomialIdentity Q.oneLeMulOfOneLeOfOneLe) := hResEqBy.smul t
    have hk : L2Filtration.PairingsCancelOnSteps (t • Q.D.repEqZero Q.D.Y) (t • S.polynomialIdentity Q.oneLeMulOfOneLeOfOneLe) (S.polynomialIdentity Q.u') :=
      L2Filtration.IsOpposite.smulStepCondition hResEqBy (S.resEqMatrix Q.quantitativeInProof_21 Q.quantitativeInProof_16 Q.toExtInProof_13 Q.toExtInProof_11).1 t
    have hζ : radius Q.submonoidEndHaveIPrime_2 ^ 2 ≤ radius (S.polynomialIdentity Q.u') ^ 2 + (radius (S.polynomialIdentity Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      rw [hRangeIdentity_18]; exact hNLtE
    obtain ⟨t₂, ht₂⟩ : ∃ x : ℝ≥0, x = t / (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
    have hPowIdentity_296 : (t₂ : ℝ) = t / ((p.1.P : ℕ) : ℝ) ^ Q.b := by
      rw [ht₂, NNReal.coe_div]
      norm_cast
    have hByIdentity_99 : Q.D.hi ≤ t₂ := by
      rw [hPowIdentity_296, le_div_iff₀ (by linarith), mul_comm, htc]
      exact ha
    have hLoLeIdentity : (1 : ℝ) ≤ t₂ := hAddBound_15.trans (Q.D.mulBoundInProof_2.trans (Q.D.lo_le.trans hByIdentity_99))
    have hT₂ : (t₂ : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [hPowIdentity_296]
      exact (div_le_self (NNReal.coe_nonneg t) hOneLePowIdentity_7).trans
        (hSubEqBy.trans (mul_le_mul_of_nonneg_left hZT filterInProof_54.le))
    have hSStrictBound : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.divisorsImageInr - Q.D.o) ≤
        submonoidEnd.isIntegralToSubring OnePoint.infty (t • Q.D.repEqZero Q.D.Y) Q.submonoidEndRes_2 - Q.submonoidEndRes_2.ringHomEqSupport := by
      rw [Q.pullIdentity_6.1, homogeneousInProof_2, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.subIdentity_13, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.onePointIdentity_15, ← ht₂]
      have hinf := NeZeroAlgebraicNumbersCurData.mulLeSubmonoidEnd (D := Q.D) t₂ (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact hLoLeIdentity)
        hByIdentity_99 hT₂
      have := mul_le_mul_of_nonneg_left hinf hValueNonneg_122
      linarith
    obtain ⟨s₀, hs₀, -⟩ := Q.haveIPrimeIdentity Q.D.c₀
    have hSLeUniv : dist (Q.submonoidEndRes_2.ringHomBound (s₀ : OnePoint (AlgebraicClosureZMod p.1.P))) (S.polynomialIdentity (Q.xs Q.D.c₀)) ≤ Q.D.curInProof := by
      rw [homogeneousInProof_2, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.ringHomBound, hs₀]
      exact NeZeroAlgebraicNumbersCurData.distBound_32 (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh Q.D.c₀ rfl V₀ locInl hpr _ htrImpl
    have hβ' : -((t : ℝ) * (Q.D.divisorsImageInr + Q.realInProof_3)) ≤ conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (t • S.polynomialIdentity Q.oneLeMulOfOneLeOfOneLe) := by
      have hkx := S.resEqMatrix Q.quantitativeInProof_21 Q.quantitativeInProof_16 Q.toExtInProof_13 Q.toExtInProof_9
      have hsum := (L2Filtration.InfEqLeftStepTheory.sEqStep hResEqBy (S.polynomialIdentity (Q.xs Q.D.c₀))).mp hkx.1
      have h2 : -(Q.D.divisorsImageInr + Q.realInProof_3) ≤ conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.oneLeMulOfOneLeOfOneLe) := by
        have := hkx.2.1
        have := Q.hMatrixLeAdd_4
        linarith
      rw [matrixIdentity_2]
      have h3 := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg t)
      linarith [show (t : ℝ) * -(Q.D.divisorsImageInr + Q.realInProof_3) = -((t : ℝ) * (Q.D.divisorsImageInr + Q.realInProof_3)) by ring]
    rw [sub_sub] at hSphereMembership
    have hMulMemAdjoin : (ε : ℝ) * conePairing Q.submonoidEndHaveIPrime_2 Q.submonoidEndRes_2 ≤ ε * conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.u') +
        (t : ℝ) * (Q.D.divisorsImageInr + Q.realInProof_3) - ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.divisorsImageInr - Q.D.o) +
        4 * sc.T ^ (-9 : ℤ) * (radius (t • Q.D.repEqZero Q.D.Y) + ε * radius (S.polynomialIdentity Q.u')) +
        radius Q.submonoidEndRes_2 * √((ε : ℝ) ^ 2 * ((radius (S.polynomialIdentity Q.u') + 1) * sc.T ^ (-8 : ℤ)) +
          2 * ε * (rationalPointAlgebraicNumbersMem + radius (t • Q.D.repEqZero Q.D.Y) *
            (4 * sc.T ^ (-9 : ℤ) + √(2 * Q.E.hyyHy Q.realInProof_3 / Q.E.cur.k) / Q.E.divisorsImage.matrixInProof_19))) :=
      ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.swap _ OnePoint.infty (s₀ : OnePoint (AlgebraicClosureZMod p.1.P)) ε ihInProof_2 hk hSphereMembership hζ
        Q.quantitativeInProof_13.1 hSStrictBound hSLeUniv hβ'
    rw [valuationIdentity_3] at hMulMemAdjoin
    have hCur_3 : radius Q.submonoidEndRes_2 = radius Q.D.submonoidEndRes := hCoreIdentity_3
    have hSubringIdentity_9 : radius Q.submonoidEndRes_2 ≤ 2 * Q.subringInProof_16 := by rw [hCur_3]; exact hByIdentity_93
    have hAddBound_16 : radius (Q.D.repEqZero Q.D.Y) ^ 2 ≤ Q.subringInProof_16 := Q.powIdentity_12.2
    have hnum := PowLeOfLeOneInvPosTheory.matrixLeSubring (Or := Q.E.hyyHy Q.realInProof_3) (k := (Q.E.cur.k : ℝ)) (t := (t : ℝ))
      filterInProof_54 hDivisorsImageIdentity_14 insertOnePoint hT hθ₀ hX1 hValueNonneg_21 g.hLe_3 Q.hSubringBound (NNReal.coe_nonneg t) hSubEqBy hValueNonneg_122 Q.pow_le.1 hValueNonneg_110
      Q.pow_le.2 hLoNonneg_2 (by linarith [hScInProof]) hHiNonneg Q.lamBound_5.2 hk0Impl rfl (valueNonneg _) hny (valueNonneg _) hAddBound_16
      (valueNonneg _) hSubringIdentity_9 hInfinitePlace subringIdentity_58
    have hEvalGtElim : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.divisorsImageInr - Q.D.o) =
        (t : ℝ) * Q.D.divisorsImageInr - ((p.1.P : ℕ) : ℝ) ^ Q.b * (20 * g.β * sc.T ^ (-20 : ℤ)) := by
      rw [hPowIdentity_296, hIsOpenEqIsOpenBall, mul_sub, ← mul_assoc, mul_div_cancel₀ _ (by linarith)]
    have hfin : (ε : ℝ) * conePairing Q.submonoidEndHaveIPrime_2 Q.submonoidEndRes_2 ≤
        ε * (conePairing (S.polynomialIdentity (Q.xs Q.D.c₀)) (S.polynomialIdentity Q.u') + 100 * Q.subringInProof_16 ^ 6 * (Q.realInProof_3 + sc.T⁻¹) ^ ((1 : ℝ) / 8)) := by
      rw [hEvalGtElim] at hMulMemAdjoin
      linarith
    have h2 := le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)
    rw [matrixIdentity]
    exact h2

end ArtinLSeries.ResidueInvariance
