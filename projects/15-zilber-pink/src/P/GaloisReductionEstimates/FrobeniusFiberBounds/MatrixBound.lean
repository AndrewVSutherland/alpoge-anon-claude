module
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ResXEq
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.PowBound
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.MvPolynomial
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.Swap
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.LogLePow2
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.BindLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace XEqTsubPosOfLtTheory_2

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}
  (S : NeZeroAlgebraicNumbersResData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p)

theorem logLePow_64 (v : C) :
    Real.log (1 + NumberField.house ((S.D.ul v : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
  ZpowNonnegZpowLeOneOfNonposTheory.logLePow_24 (by rw [S.T_eq]; exact ZpowNonnegZpowLeOneOfNonposTheory.tEqLeSelfPowLe S.hRealBound) (NumberField.house_nonneg _)
    (S.D.normLeHeight v)

theorem powBoundInProof_728 : radius S.D.submonoidEndRes ^ 2 ≤ S.resInProof_6 + S.realInProof ^ (-200 : ℤ) := by
  obtain ⟨V₀, locInl, hpr, htrImpl⟩ := S.toExtInProof_3 S.D.c₀
  have h1 := S.D.powLeRes (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (logLePow_64 S S.D.c₀) V₀ locInl hpr _ htrImpl
  have h2 := ZpowNonnegZpowLeOneOfNonposTheory.powBoundInProof_508 S.hRealBound (valueNonneg _) S.resLePow
  rw [S.T_eq] at h1
  simp only [NeZeroAlgebraicNumbersResData.resInProof_6, NeZeroAlgebraicNumbersResData.Φ]
  linarith

end XEqTsubPosOfLtTheory_2

namespace NeZeroAlgebraicNumbersResData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}
  (S : NeZeroAlgebraicNumbersResData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p)

theorem submoduleZModXEq (hτ : S.E.divisorsImage.τ = S.D.divisorsImage.τ) (IntermediateFieldFiniteDimensional_2 HI : ℝ≥0) (coeEvalRingHom : (IntermediateFieldFiniteDimensional_2 : ℝ) ≤ S.D.lo)
    (realInProof_109 : (IntermediateFieldFiniteDimensional_2 : ℝ) ≤ g.β * S.realInProof ^ 2) (hOneLeHI : 1 ≤ HI) (hHIBound_2 : S.D.hi ≤ HI)
    (realInProof_129 : (HI : ℝ) ≤ g.β * sc.T ^ 2) :
    S.SubmonoidEndOnePointCondition_2 S.D.submonoidEndRes IntermediateFieldFiniteDimensional_2 HI S.D.gMemIdeal S.D.divisorsImageInr := by
  have hβ := g.hValuePos
  have hT := S.hRealBound
  have hT0Impl : 0 < S.realInProof := by linarith
  have hptImpl : ∀ v, S.E.mvPolynomialEqAeval v = S.D.mvPolynomialEqAeval v := by
    intro v; simp only [NeZeroAlgebraicNumbersCurData.mvPolynomialEqAeval, hτ, S.hEqInProof_2]
  have hXv : ∀ v, S.E.submoduleZMod_4 v = S.D.submoduleZMod_4 v := by
    intro v; simp only [NeZeroAlgebraicNumbersCurData.submoduleZMod_4, S.X_eq, S.hEqInProof_2, S.prodSingleGt]
  have ho : S.D.o ≤ S.resInProof_5 := by
    simp only [NeZeroAlgebraicNumbersCurData.o, NeZeroAlgebraicNumbersResData.resInProof_5]; rw [S.T_eq]; exact ZpowNonnegZpowLeOneOfNonposTheory.powBoundInProof_47 hT hβ.le
  have hONonneg_2 : 0 ≤ S.D.o := by simp only [NeZeroAlgebraicNumbersCurData.o]; have := sc.T; positivity
  unfold NeZeroAlgebraicNumbersResData.SubmonoidEndOnePointCondition_2
  refine ⟨S.D.transNeENNReal, XEqTsubPosOfLtTheory_2.powBoundInProof_728 S, ?_, ?_, ?_, ?_⟩
  · have h1 := S.D.mulLeSubmonoidEnd HI hOneLeHI hHIBound_2 realInProof_129
    rw [S.prodSingleGt]
    refine le_trans ?_ h1
    linarith
  · intro v
    have h1 := S.D.mulLeSubmonoidEnd_2 v IntermediateFieldFiniteDimensional_2 coeEvalRingHom
    rw [hptImpl v, hXv v, S.hDivisorsImageIdentity]
    refine le_trans ?_ h1
    linarith
  · intro v
    obtain ⟨V₀, locInl, hpr, htrImpl⟩ := S.toExtInProof_3 v
    have traceInProof_6 : ((S.δ * IntermediateFieldFiniteDimensional_2 : ℝ≥0) : ℝ) = S.realInProof ^ (-40 : ℤ) * IntermediateFieldFiniteDimensional_2 := by
      simp only [NeZeroAlgebraicNumbersResData.δ, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg hT0Impl.le _)]
    have hMulEqBy_45 : ((S.δ * IntermediateFieldFiniteDimensional_2 : ℝ≥0) : ℝ) ≤ g.β := by
      rw [traceInProof_6]; exact ZpowNonnegZpowLeOneOfNonposTheory.powBoundInProof_465 hT hβ.le IntermediateFieldFiniteDimensional_2.2 realInProof_109
    have hDivisorsImageIdentity_13 : ((S.δ * IntermediateFieldFiniteDimensional_2 : ℝ≥0) : ℝ) ≤ S.D.divisorsImage.matrixInProof_19 := by rw [S.hDivisorsImageIdentity_2]; exact hMulEqBy_45
    have h1 := S.D.polynomialIdentityLeSubmonoidEnd (S.D.ul v) (S.D.off v) (XEqTsubPosOfLtTheory_2.logLePow_64 S v) v rfl V₀ locInl hpr _ htrImpl (S.δ * IntermediateFieldFiniteDimensional_2) hDivisorsImageIdentity_13
    rw [hptImpl v]
    refine le_trans ?_ h1
    rw [S.resIdentity_12 v, S.T_eq]
    have h2 := ZpowNonnegZpowLeOneOfNonposTheory.sqrtBound_13 hT (NNReal.coe_nonneg _) hMulEqBy_45 (valueNonneg _) S.resLePow
    simp only [NeZeroAlgebraicNumbersResData.resInProof_6, NeZeroAlgebraicNumbersResData.Φ, NeZeroAlgebraicNumbersResData.resInProof_5]
    linarith
  · have h1 := S.D.powLeMatrix_4 S.B S.hB
    have hLtOfLtOfLeIdentity_10 : (0 : ℝ) ≤ HI := HI.2
    have hpos : 0 < g.β * sc.T ^ 2 := by
      have : 0 < sc.T := by rw [S.T_eq]; positivity
      positivity
    have h2 : (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ S.D.o := by
      calc (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ (g.β * sc.T ^ 2) * (S.D.o / (g.β * sc.T ^ 2)) :=
            mul_le_mul_of_nonneg_right realInProof_129 (div_nonneg hONonneg_2 hpos.le)
        _ = S.D.o := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hpos.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 hLtOfLtOfLeIdentity_10
    linarith

set_option maxHeartbeats 800000 in
theorem matrixBound_102 (hτ : S.E.divisorsImage.τ = S.D.divisorsImage.τ) (hη : S.realInProof⁻¹ ≤ g.η) (hOneBound_22 : g.η ≤ 1)
    (hθ : S.D.hi ≤ Real.exp (-g.η) * S.E.lo) (hOneLeExp : 1 ≤ Real.exp (-g.η) * S.E.lo)
    (hRealBound_6 : S.E.lo ≤ g.β * S.realInProof ^ 3) :
    conePairing S.E.submonoidEndRes S.D.submonoidEndRes ≤ conePairing (S.Φ S.D.c₀) (w.resInProof p S.u') + S.realInProof ^ (-31 : ℤ) := by
  have hβ := g.hValuePos
  have hT := S.hRealBound
  have hT0Impl : 0 < S.realInProof := by linarith
  have hValueNonneg_21 : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr hT0Impl) hη
  have hLoNonneg_2 : 0 ≤ S.E.lo := le_trans hβ.le S.E.mulBoundInProof_2
  have hGalEqBy : 0 < Real.exp (-g.η) := Real.exp_pos _
  have hExpEqOneLeExp : Real.exp (-g.η) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero] at h
  obtain ⟨θ, hPolynomialEqZero_3⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, hGalEqBy.le⟩, rfl⟩
  obtain ⟨toNNRealSubmodule_2, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = S.E.lo := ⟨⟨_, hLoNonneg_2⟩, rfl⟩
  obtain ⟨hCur_4, hCStrictBound⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, hβ.le⟩, rfl⟩
  have hValuePos_26 : 0 < θ := by rw [← NNReal.coe_pos, hPolynomialEqZero_3]; exact hGalEqBy
  have hNNRealIdentity_6 : θ < 1 := by rw [← NNReal.coe_lt_coe, hPolynomialEqZero_3, NNReal.coe_one]; exact hExpEqOneLeExp
  have hFderivLeP_2 : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt hNNRealIdentity_6
  have hNNRealIdentity_13 : 0 < hCur_4 := by rw [← NNReal.coe_pos, hCStrictBound]; exact hβ
  obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * toNNRealSubmodule_2 := ⟨_, rfl⟩
  obtain ⟨ε, hDerivativeIdentity_5⟩ : ∃ ε : ℝ≥0, ε = (1 - θ) * hCur_4 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hDerivativeIdentity_5]; exact mul_pos hFderivLeP_2 hNNRealIdentity_13
  have hc : ε / (1 - θ) = hCur_4 := by rw [hDerivativeIdentity_5, mul_div_cancel_left₀ _ hFderivLeP_2.ne']
  have hInfinitePlace : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
    rw [hDerivativeIdentity_5, NNReal.coe_mul, NNReal.coe_sub hNNRealIdentity_6.le, NNReal.coe_one, hPolynomialEqZero_3, hCStrictBound]
  have htc : (t : ℝ) = Real.exp (-g.η) * S.E.lo := by rw [htd, NNReal.coe_mul, hPolynomialEqZero_3, hloc]
  have ht0Impl : (0 : ℝ) ≤ t := t.2
  have hTLeLo : (t : ℝ) ≤ S.E.lo := by rw [htc]; nlinarith
  have htT : (t : ℝ) ≤ g.β * S.realInProof ^ 3 := hTLeLo.trans hRealBound_6
  have coefficientNormMvPolynomial : g.β * S.realInProof ^ 3 ≤ g.β * sc.T ^ 2 := by
    rw [S.T_eq, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hβ.le
  obtain ⟨F, finiteDimensionalInProof_43⟩ : ∃ F, F = S.D.repEqZero S.D.Y := ⟨_, rfl⟩
  obtain ⟨y, distInProof_13⟩ : ∃ y, y = w.resInProof p S.u' := ⟨_, rfl⟩
  have hEF : S.E.repEqZero S.E.Y = F := by rw [finiteDimensionalInProof_43, S.prodSingleGt]
  have hOr := S.existsValuationSubringAlgebraic
  obtain ⟨Or, hOrdNonneg⟩ : ∃ Or, Or = S.E.hyyHy (6 * S.E.curInProof * √sc.T) := ⟨_, rfl⟩
  rw [← hOrdNonneg] at hOr
  have hk0Impl : (0 : ℝ) ≤ S.E.cur.k := Nat.cast_nonneg _
  have isCoprimeAlgebraMap_2 := S.E.divisorsImage.hMatrixBound_3
  have hMatrixNonneg_3 : 0 < S.E.divisorsImage.matrixInProof_19 := lt_of_lt_of_le hβ isCoprimeAlgebraMap_2
  have hPowEqRpowNonneg_8 : 0 < sc.T := by rw [S.T_eq]; positivity
  have hCur : 0 ≤ Or := by
    rw [hOrdNonneg]; simp only [NeZeroAlgebraicNumbersCurData.hyyHy, NeZeroAlgebraicNumbersCurData.curInProof]; positivity
  have hBindLeSubmoduleZMod := S.hBindNonneg
  have hny := valueNonneg y
  have hPowIdentity_19 : S.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
  have hCurEqPow_2 : S.E.curInProof = 4 * sc.T ^ (-9 : ℤ) := rfl
  have hCurEqPow : S.D.curInProof = 4 * sc.T ^ (-9 : ℤ) := rfl
  obtain ⟨hSubGt_2, hOBound_3⟩ : ∃ hSubGt_2 : ℝ, hSubGt_2 = 20 * g.β * sc.T ^ (-20 : ℤ) + Or / (S.E.cur.k * S.E.divisorsImage.matrixInProof_19) +
      S.E.lo * S.bindInProof + g.β * (radius y + 1) * sc.T ^ (-8 : ℤ) + g.β * Or / (S.E.cur.k * S.E.divisorsImage.matrixInProof_19 ^ 2) := ⟨_, rfl⟩
  have hlowImpl := S.E.hyyHyLeSubmonoidEnd hOr toNNRealSubmodule_2 hloc.le
  rw [hEF] at hlowImpl
  have hsmulImpl : θ⁻¹ • (t • F) = toNNRealSubmodule_2 • F := by rw [smul_smul, htd, inv_mul_cancel_left₀ hValuePos_26.ne']
  have hg1 : (t : ℝ) * (S.E.rangeIoiDivisorsImage + S.bindInProof) / θ - hSubGt_2 ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (θ⁻¹ • (t • F)) S.E.submonoidEndRes := by
    rw [hsmulImpl]
    refine le_trans ?_ hlowImpl
    have hNNRealDistinct : (θ : ℝ) ≠ 0 := by rw [hPolynomialEqZero_3]; exact hGalEqBy.ne'
    have e1 : (t : ℝ) * (S.E.rangeIoiDivisorsImage + S.bindInProof) / θ = toNNRealSubmodule_2 * (S.E.rangeIoiDivisorsImage + S.bindInProof) := by
      rw [htd, NNReal.coe_mul]; field_simp
    rw [e1, hloc]
    have : 0 ≤ g.β * (radius y + 1) * sc.T ^ (-8 : ℤ) := by positivity
    have : 0 ≤ g.β * Or / (S.E.cur.k * S.E.divisorsImage.matrixInProof_19 ^ 2) := by positivity
    rw [hOBound_3, ← hPowIdentity_19]
    nlinarith
  have valuationAlgebraMap_5 := S.E.resLeSubmonoidEnd hOr S.u' S.toExtInProof_5 (ε / (1 - θ)) (by rw [hc, hCStrictBound]; exact isCoprimeAlgebraMap_2)
  rw [← distInProof_13] at valuationAlgebraMap_5
  have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * radius y ^ 2 - hSubGt_2 ≤
      submonoidEnd.isIntegralToSubring OnePoint.infty ((ε / (1 - θ)) • y) S.E.submonoidEndRes := by
    refine le_trans ?_ valuationAlgebraMap_5
    have hcc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = g.β := by rw [hc, hCStrictBound]
    rw [hcc]
    have : 0 ≤ 20 * g.β * sc.T ^ (-20 : ℤ) := by positivity
    have : 0 ≤ Or / (S.E.cur.k * S.E.divisorsImage.matrixInProof_19) := by positivity
    have : 0 ≤ S.E.lo * S.bindInProof := mul_nonneg hLoNonneg_2 hBindLeSubmoduleZMod
    rw [hOBound_3]
    linarith
  have hg3 : conePairing (t • F) y ≤ (t : ℝ) * (S.E.rangeIoiDivisorsImage + S.bindInProof) := by
    rw [matrixIdentity_4, matrixIdentity, distInProof_13, finiteDimensionalInProof_43]
    exact mul_le_mul_of_nonneg_left S.matrixLePow_2 ht0Impl
  have hToExtIdentity_2 := S.E.distLeHyyHy hOr S.u' S.toExtInProof_5
  rw [← distInProof_13] at hToExtIdentity_2
  have hSphereMembership := ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.mvPolynomialInProof_4 _ OnePoint.infty θ ε hValuePos_26 hNNRealIdentity_6 hε0 hg1 hg2 hg3 hToExtIdentity_2
  have hFEqRes : F = w.resInProof p (S.matrixInProof_129.top w.W) := by
    rw [resEqTop, finiteDimensionalInProof_43]; exact S.matrixInProof_88.top.symm
  have hResEqBy : L2Filtration.IsOpposite (w.resInProof p (S.matrixInProof_129.top w.W)) (w.resInProof p (S.matrixInProof_129.existsCharZeroIsAlgClosed w.W)) := by
    have h := resTop w.toSubmoduleMaskElimMaskData p S.matrixInProof_129 1
    rwa [one_smul, one_smul] at h
  have ihInProof_2 : L2Filtration.IsOpposite (t • F) (t • w.resInProof p (S.matrixInProof_129.existsCharZeroIsAlgClosed w.W)) := by
    rw [hFEqRes]; exact hResEqBy.smul t
  have hk : L2Filtration.PairingsCancelOnSteps (t • F) (t • w.resInProof p (S.matrixInProof_129.existsCharZeroIsAlgClosed w.W)) y := by
    rw [hFEqRes, distInProof_13]; exact L2Filtration.IsOpposite.smulStepCondition hResEqBy S.topInProof_13 t
  have hζ := S.E.powLeRes_2 S.u' S.toExtInProof_5
  rw [← distInProof_13] at hζ
  have hSStrictBound := S.D.mulLeSubmonoidEnd t (by rw [← NNReal.coe_le_coe, NNReal.coe_one, htc]; exact hOneLeExp)
    (by rw [htc]; exact hθ) (htT.trans coefficientNormMvPolynomial)
  rw [← finiteDimensionalInProof_43] at hSStrictBound
  obtain ⟨V₀, locInl, hpr, htrImpl⟩ := S.toExtInProof_3 S.D.c₀
  have hSLeUniv := S.D.distBound_32 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (XEqTsubPosOfLtTheory_2.logLePow_64 S S.D.c₀) S.D.c₀ rfl V₀ locInl hpr _ htrImpl
  have hβ' : -((t : ℝ) * (S.D.divisorsImageInr + S.bindInProof)) ≤ conePairing (S.Φ S.D.c₀) (t • w.resInProof p (S.matrixInProof_129.existsCharZeroIsAlgClosed w.W)) := by
    rw [matrixIdentity_2]
    have h := mul_le_mul_of_nonneg_left S.negY ht0Impl
    unfold NeZeroAlgebraicNumbersResData.Φ
    linarith
  rw [sub_sub] at hSphereMembership
  have hMulMemAdjoin := ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.swap _ OnePoint.infty (S.D.mvPolynomialEqAeval S.D.c₀) ε ihInProof_2 hk hSphereMembership hζ S.D.transNeENNReal hSStrictBound hSLeUniv hβ'
  have hω : radius S.D.submonoidEndRes ^ 2 ≤ S.realInProof ^ 6 + 1 := by
    have h1 := XEqTsubPosOfLtTheory_2.powBoundInProof_728 S
    have h2 : S.realInProof ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h3 : S.resInProof_6 ≤ S.realInProof ^ 6 := S.resLePow
    linarith
  have hSubringEqMulLeMulOfNonnegRight : g.β / (2 * S.realInProof) ≤ ε := by rw [hInfinitePlace]; exact mulLeExp_2 hT0Impl hη hOneBound_22 hβ.le
  have hLe_100 : (ε : ℝ) ≤ g.β := by rw [hInfinitePlace]; nlinarith
  have hnum := SqrtZeroInvLeCommTheory.bindLePow (T := sc.T) (matrixInProof_19 := S.E.divisorsImage.matrixInProof_19) (k := S.E.cur.k) (lo := S.E.lo) (bindInProof := S.bindInProof)
    (ny := radius y) (hLamEqLamSubmodule := radius F) (hNormIdentity_5 := radius S.D.submonoidEndRes) (Or := Or) hT S.T_eq hβ isCoprimeAlgebraMap_2 hk0Impl
    (by rw [hOrdNonneg]; rfl) hSubringEqMulLeMulOfNonnegRight hLe_100 ht0Impl htT hLoNonneg_2 hRealBound_6 hBindLeSubmoduleZMod S.hBindLePow hny (by rw [distInProof_13]; exact S.resLePow_2)
    (valueNonneg _) (by rw [finiteDimensionalInProof_43]; exact S.powBoundInProof_118) (valueNonneg _) hω
  rw [valuationIdentity_3] at hMulMemAdjoin
  rw [← hOBound_3] at hnum
  rw [hCurEqPow, hCurEqPow_2] at hMulMemAdjoin
  have hSubfieldIdentityIdentity : (ε : ℝ) * conePairing S.E.submonoidEndRes S.D.submonoidEndRes ≤ ε * conePairing (w.resInProof p (S.xs S.D.c₀)) y + t * (S.D.divisorsImageInr + S.bindInProof) -
      (t * S.D.divisorsImageInr - 20 * g.β * sc.T ^ (-20 : ℤ)) + 4 * sc.T ^ (-9 : ℤ) * (t * radius F + ε * radius y) +
      radius S.D.submonoidEndRes * √((ε : ℝ) ^ 2 * ((radius y + 1) * sc.T ^ (-8 : ℤ)) +
        2 * ε * (hSubGt_2 + t * radius F * (4 * sc.T ^ (-9 : ℤ) + √(2 * Or / S.E.cur.k) / S.E.divisorsImage.matrixInProof_19))) := hMulMemAdjoin
  have hfin : (ε : ℝ) * conePairing S.E.submonoidEndRes S.D.submonoidEndRes ≤ ε * (conePairing (S.Φ S.D.c₀) y + S.realInProof ^ (-31 : ℤ)) := by
    clear * - hSubfieldIdentityIdentity hnum
    unfold NeZeroAlgebraicNumbersResData.Φ
    linarith
  rw [← distInProof_13]
  exact le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)

end NeZeroAlgebraicNumbersResData

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
