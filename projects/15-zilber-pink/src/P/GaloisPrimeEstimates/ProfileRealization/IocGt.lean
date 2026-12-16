module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.TentProfiles.MaxMin
import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
import P.GaloisPrimeEstimates.ProfileRealization.Restrict
import P.GaloisPrimeEstimates.TowerConstants.ConeLeRange
import P.GaloisPrimeEstimates.ProfileRealization.FinitePlaceLeInfinitePlace
import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
import P.GaloisPrimeEstimates.ProfileRealization.LamMatrix
import P.GaloisPrimeEstimates.TentProfiles.MaxMinEqMax
import P.ResidueBoxProfiles.ShiftedFamilyCores.MeasurableConditionIoc

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.FrameRangeBoundCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace HbEqIooSubsetIocSelfTheory

theorem qGt (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : w.MatrixPosCardBitsData ω S n (fun _ : Unit => q₀))
    (h₁ : w.MatrixPosCardBitsData ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    w.MatrixPosCardBitsData ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁))
    (by positivity)) (h₁ α).1, fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem leTransOneLtGt (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n)
    (hq : w.MatrixPosCardBitsData ω S n (fun _ : Unit => q)) : w.MatrixPosCardBitsData ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨differentiableOnEqExp, hlowImpl⟩ := hq α
  refine ⟨differentiableOnEqExp, fun P hP => le_trans ?_ (hlowImpl P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

end HbEqIooSubsetIocSelfTheory

set_option maxHeartbeats 800000 in
theorem PairMemDomUpperData.iocGt (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n n' j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (hJBound_2 : j ≤ n') {lo hi de e : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de)
    (hDeBound : de ≤ 1 / 10) (hbEq : 20 / de * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) / 4 ≤ S) (he : 0 ≤ e)
    (heImpl : e ≤ de / (50 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ))) {logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL : ℝ}
    (hH : 0 < logInProof_18 ∧ logInProof_18 ≤ lo ∧ 8 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) * hi ≤ logInProof_23) (hU : 0 < nInProof_4 ∧ nInProof_4 ≤ lo ∧ hUBound = 2 * hi)
    (hL : 0 < hEvalEqBy ∧ hEvalEqBy < lL ∧ 2 * lo * (1 / hEvalEqBy - 1 / lL) = 1 ∧ 8 * hi ≤ lL)
    (hz : ∀ i, n' ≤ i → ∀ μ, pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ = 0 ∧ pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ = 0 ∧
      pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ = 0)
    {β : L ≃ₐ[ℚ] L} {q₁ q₀ q : ℕ} [NeZero q₁] [NeZero q₀] [NeZero q] (hq₁ : w.MatrixPosCardBitsData ω S n' (fun _ : Unit => q₁))
    (hq₀ : w.MatrixPosCardBitsData ω S n' (fun _ : Unit => q₀)) (hq : w.MatrixPosCardBitsData ω S n (fun _ : Unit => q)) (realInProof_120 : (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 ≤ q₁)
    (realInProof_95 : (q : ℝ) * S ^ 20 ≤ q₀) (realInProof_66 : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 20 ≤ q₀)
    {B e₀ : ℝ} (hB : 0 ≤ B) (hbasisApply : (4 + 40 / de) * B + 40 * S ^ 30 ≤ G) (he₀ : 0 ≤ e₀)
    (hbEq_2 : (4 + 40 / de) * e₀ + 40 / S ≤ 1)
    (coeffCondition_100 : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) => pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (unitInProof_4 : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) => pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (hLr : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) => pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀) :
    w.SrcCompatAevalIffTgtData ω S n (fun _ (_ : Unit) => elimEqMatrix j (Set.Ioc lo hi)) β (fun _ : Unit => q)
      ((4 + 40 / de) * B + 40 * S ^ 30) ((4 + 40 / de) * e₀ + 40 / S + Real.sqrt (3 * j * de)) := by
  have hSBound_3 : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hNpos : (0 : ℝ) < (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlH : logInProof_18 ≤ logInProof_23 := by nlinarith [hH.2.1, hH.2.2, hN1]
  have hLLeU : nInProof_4 ≤ hUBound := by linarith [hU.2.1, hU.2.2]
  have toFunInvFun_3 := fun μ => FilterPrimesPrimesCondition.mvPolynomialLeOne_4 hH.1 hlH μ
  have hMemOfMemNhdsWithinIdentity := fun μ => FilterPrimesPrimesCondition.mvPolynomialLeOne_4 hU.1 hLLeU μ
  have continuousLinearMapProj_3 := fun μ => FilterPrimesPrimesCondition.mvPolynomialLeOne_4 hL.1 hL.2.1.le μ
  have hHbEq := logLeS hS1 (PairMemDomUpperData.MatrixPosCardBitsData.derivationInProof w hq₁)
  have hPowEqBy_105 : (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 ≤ S := by
    have : (1 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    nlinarith
  have onePointValuationBound := measurableConditionPairIdentity_2 (FilterPrimesPrimesCondition.measurableMvPolynomial logInProof_18 logInProof_23) toFunInvFun_3 he (fun i hi μ => (hz i hi μ).1)
  have sU := measurableConditionPairIdentity_2 (FilterPrimesPrimesCondition.measurableMvPolynomial nInProof_4 hUBound) hMemOfMemNhdsWithinIdentity he (fun i hi μ => (hz i hi μ).2.1)
  have linearMapFstAdd := measurableConditionPairIdentity_2 (FilterPrimesPrimesCondition.measurableMvPolynomial hEvalEqBy lL) continuousLinearMapProj_3 he (fun i hi μ => (hz i hi μ).2.2)
  have hPairIdentityIdentity_3 : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) => pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3)) :=
    iocGt_2 onePointValuationBound (fun i μ => (pairIdentityBound toFunInvFun_3 he _ i μ).trans hPowEqBy_105) hS1 hHbEq
  have hceil : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
  have hPowEqOneLePow_20 : (1 : ℝ) ≤ (⌈S⌉₊ : ℝ) := hS1.trans hceil
  have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have hPosOfNeZeroIdentity_3 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have hcSImpl : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 20 := pow_le_pow_left₀ hS0.le hceil 20
  have hPowEqBy_117 : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 ≤ q₁ := by
    push_cast
    calc (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * S ^ 20 ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * (⌈S⌉₊ : ℝ) ^ 20 := by gcongr
      _ = (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 := by ring
      _ ≤ q₁ := realInProof_120
  have hPowEqGcongr_2 : (q₀ : ℝ) * S ^ 20 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by push_cast; gcongr
  have hCastPosIdentity_7 : 0 < q₀ * ⌈S⌉₊ ^ 20 := by
    have : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr hS0
    exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q₀)) (pow_pos this 20)
  haveI : NeZero (q₀ * ⌈S⌉₊ ^ 20) := ⟨hCastPosIdentity_7.ne'⟩
  have hPowEqBy_116 : w.MatrixPosCardBitsData ω S n' (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) := by
    refine HbEqIooSubsetIocSelfTheory.qGt w hq₀ hq₁ ?_ ?_ hCastPosIdentity_7
    · exact_mod_cast (le_mul_of_one_le_right hPosOfNeZeroIdentity_3.le hValueNonneg_28).trans hPowEqGcongr_2
    · have := (le_mul_of_one_le_right (by positivity) hValueNonneg_28).trans hPowEqBy_117
      exact_mod_cast this
  have hB1 : B ≤ G := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [pow_pos hS0 30]
  have he1 : e₀ ≤ 1 := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [div_pos (by norm_num : (0:ℝ) < 40) hS0]
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have hwjImpl : ((MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ) ≤ S := by
    rw [Real.coe_toNNReal _ (MaxLeMaxAntitoneTheory.pairIdentityNonneg _ _ _ _)]
    exact (MaxLeMaxAntitoneTheory.pairIdentityBound le_rfl le_rfl _ _).trans hPowEqBy_105
  have h1 := PairMemDomUpperData.SrcCompatAevalIffTgtData.aevalEqRange hreg hPairIdentityIdentity_3 hσ hq₁ hPowEqBy_116 (fun _ => hPowEqBy_117) hwjImpl hB1 he1 coeffCondition_100
  have hLeDivIffIdentity_3 : (400 : ℝ) ≤ 40 / de := by rw [le_div_iff₀ hde]; linarith
  have hNS : (((4 * j + 2) ^ 3 : ℕ) : ℝ) ≤ S := by
    have memComplSingletonIff : (4 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    have h := mul_le_mul_of_nonneg_right memComplSingletonIff (by positivity : (0 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have hHrank : (0 : ℝ) < 1 / S := by positivity
  have hPowLeA : (0 : ℝ) < S ^ 30 := by positivity
  have hMatrixIdentity_36 : MeasurableCondition n' (fun i μ => pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    measurableConditionGt_5 (a := pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3)) (F := fun x => x - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal) onePointValuationBound
      (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have kappa6Impl : ∀ i μ, ((pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) ≤
      pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ := fun i μ => by exact_mod_cast tsub_le_self
  have hPairIdentityGt_2 : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) i μ => pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    iocGt_2 hMatrixIdentity_36 (fun i μ => (kappa6Impl i μ).trans ((pairIdentityBound toFunInvFun_3 he _ i μ).trans hPowEqBy_105)) hS1 hHbEq
  have h1Impl : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) i μ => pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)
      β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) (B + 2 * S ^ 30) (e₀ + 2 / S) := h1
  have realInProof_112 : 4 * B + 40 / de * B + 40 * S ^ 30 ≤ G := by
    have e1 : (4 + 40 / de) * B = 4 * B + 40 / de * B := by ring
    linarith
  have hAddEqBy_33 : 4 * e₀ + 40 / de * e₀ + 40 / S ≤ 1 := by
    have e1 : (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ := by ring
    linarith
  have hMulIdentity_90 : 0 ≤ 40 / de * B := by positivity
  have hMulIdentity_77 : 0 ≤ 40 / de * e₀ := by positivity
  have hMulIdentity_122 : 40 / S = 40 * (1 / S) := by ring
  have hPowEqLeRfl : 2 / S = 2 * (1 / S) := by ring
  have hPowEqBy_135 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by
    intro _ P hP
    push_cast
    have h := realInProof_66 P hP
    calc 8 * (P : ℝ) ^ n' * S ^ 40 = 8 * (P : ℝ) ^ n' * S ^ 20 * S ^ 20 := by ring
      _ ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 := mul_le_mul h hcSImpl (by positivity) hPosOfNeZeroIdentity_3.le
  have hMeasurableConditionGtPairIdentity : MeasurableCondition n' (fun i μ => 4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    measurableConditionGt_5 (a := fun i μ => pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal) (F := fun x => 4 * x) hMatrixIdentity_36
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero 4) (measurable_id.const_mul 4)
  have hPairIdentityGt : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) i μ => 4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    iocGt_2 hMeasurableConditionGtPairIdentity (fun i μ => by
      have := (kappa6Impl i μ).trans (pairIdentityBound toFunInvFun_3 he _ i μ)
      push_cast
      linarith) hS1 hHbEq
  have h2 : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) i μ => 4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30)) (4 * (e₀ + 2 / S) + 1 / S) :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.smul hreg hPairIdentityGt_2 (c := 4) (by norm_num; linarith) hPairIdentityGt hPowEqBy_116 (by linarith) (by linarith)
      (by push_cast; linarith) h1Impl
  have hMeasurableConditionGtMin_2 : MeasurableCondition n' (fun i μ => min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    measurableConditionGt_5 (a := fun i μ => 4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) (F := fun x => min x 1) hMeasurableConditionGtPairIdentity
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have hMinGt_7 : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) i μ => min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    iocGt_2 hMeasurableConditionGtMin_2 (fun i μ => by
      have h : ((min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 hHbEq
  have h3 : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) i μ => min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30) + 2 * S ^ 30) (4 * (e₀ + 2 / S) + 1 / S + 2 / S) :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.cellLeExp hreg hPairIdentityGt hσ hPowEqBy_116 hPowEqBy_135 (θ := 1) (by norm_num; linarith) (by linarith) (by linarith) h2
  have hρ : ((((20 / de).toNNReal : ℝ≥0)) : ℝ) = 20 / de := Real.coe_toNNReal _ (by positivity)
  have realInProof_79 : 20 / de ≤ S := by
    have hLogEqBy_13 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by
      have : (4 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by
        have : 4 ≤ (4 * j + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ 4 * j + 2) 3)
        exact_mod_cast this
      linarith
    have h := mul_le_mul_of_nonneg_left hLogEqBy_13 (by positivity : (0 : ℝ) ≤ 20 / de)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have hMulIdentity_59 : 20 / de * e₀ = 40 / de * e₀ / 2 := by ring
  have hMulIdentity_111 : 20 / de * B = 40 / de * B / 2 := by ring
  have hPowEqBy_112 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ (q₁ : ℝ) := by
    intro u P hP
    have h := hPowEqBy_135 u P hP
    have h' : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 :=
      le_mul_of_one_le_right (by positivity) hValueNonneg_28
    linarith
  have hPairIdentityIdentity_5 : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) => pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3)) :=
    iocGt_2 sU (fun i μ => (pairIdentityBound hMemOfMemNhdsWithinIdentity he _ i μ).trans hPowEqBy_105) hS1 hHbEq
  have hMeasurableConditionIdentity_5 : MeasurableCondition n' (fun i μ => (20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) :=
    measurableConditionGt_5 (a := pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) sU
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have hToNNRealIdentity_4 : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) :=
    iocGt_2 hMeasurableConditionIdentity_5 (fun i μ => by
      push_cast
      rw [hρ]
      have h := pairIdentityBound hMemOfMemNhdsWithinIdentity he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := hbEq) hS1 hHbEq
  have naturalInProof_47 : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.smul hreg hPairIdentityIdentity_5 (c := (20 / de).toNNReal) (by rw [hρ]; exact realInProof_79) hToNNRealIdentity_4 hq₁ hB1 he1 (by rw [hρ]; linarith) unitInProof_4
  have hMeasurableConditionIdentity_8 : MeasurableCondition n' (fun i μ => min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1) :=
    measurableConditionGt_5 (a := fun i μ => (20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) hMeasurableConditionIdentity_5
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have hMinIdentity_4 : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1) :=
    iocGt_2 hMeasurableConditionIdentity_8 (fun i μ => by
      have h : ((min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 hHbEq
  have hMinGt_2 : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.cellLeExp hreg hToNNRealIdentity_4 hσ hq₁ hPowEqBy_112 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) naturalInProof_47
  have hMinGt_5 : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.restrictImpl_2 hreg hMinIdentity_4 hσ hq₁ hPowEqBy_116 (fun _ => hPowEqBy_117) (by rw [hρ]; linarith) (by rw [hρ]; linarith) hMinGt_2
  have hPairIdentityIdentity_4 : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) => pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3)) :=
    iocGt_2 linearMapFstAdd (fun i μ => (pairIdentityBound continuousLinearMapProj_3 he _ i μ).trans hPowEqBy_105) hS1 hHbEq
  have hMeasurableConditionIdentity_7 : MeasurableCondition n' (fun i μ => (20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) :=
    measurableConditionGt_5 (a := pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) linearMapFstAdd
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have hToNNRealIdentity_5 : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) :=
    iocGt_2 hMeasurableConditionIdentity_7 (fun i μ => by
      push_cast
      rw [hρ]
      have h := pairIdentityBound continuousLinearMapProj_3 he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := hbEq) hS1 hHbEq
  have frameInProof_5 : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.smul hreg hPairIdentityIdentity_4 (c := (20 / de).toNNReal) (by rw [hρ]; exact realInProof_79) hToNNRealIdentity_5 hq₁ hB1 he1 (by rw [hρ]; linarith) hLr
  have hMeasurableConditionIdentity_10 : MeasurableCondition n' (fun i μ => min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    measurableConditionGt_5 (a := fun i μ => (20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) hMeasurableConditionIdentity_7
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have hMinIdentity_5 : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    iocGt_2 hMeasurableConditionIdentity_10 (fun i μ => by
      have h : ((min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 hHbEq
  have frameInProof_10 : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.cellLeExp hreg hToNNRealIdentity_5 hσ hq₁ hPowEqBy_112 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) frameInProof_5
  have frameInProof_14 : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.restrictImpl_2 hreg hMinIdentity_5 hσ hq₁ hPowEqBy_116 (fun _ => hPowEqBy_117) (by rw [hρ]; linarith) (by rw [hρ]; linarith) frameInProof_10
  have hMinGe : ∀ i μ, ((min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have hMinEqExactModCas : ∀ i μ, ((min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have hMinIdentity_6 : ∀ i μ, ((min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have hMeasurableConditionGtMin : MeasurableCondition n' (fun i μ => min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1) := measurableConditionGtAdd hMeasurableConditionGtMin_2 hMeasurableConditionIdentity_8
  have hMinGt_10 : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) i μ => min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1) :=
    iocGt_2 hMeasurableConditionGtMin (fun i μ => by rw [NNReal.coe_add]; linarith [hMinGe i μ, hMinEqExactModCas i μ]) hS1 hHbEq
  have hHUImpl : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) i μ => min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.add hreg hMinGt_7 hMinIdentity_4 hMinGt_10 hPowEqBy_116 (by linarith) (by rw [hρ]; linarith) (by linarith)
      (by rw [hρ]; linarith) h3 hMinGt_5
  have hMeasurableConditionGtMin_4 : MeasurableCondition n' (fun i μ => min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1) := measurableConditionGtAdd hMeasurableConditionGtMin hMeasurableConditionIdentity_10
  have hMinGt_8 : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) i μ => min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    iocGt_2 hMeasurableConditionGtMin_4 (fun i μ => by rw [NNReal.coe_add, NNReal.coe_add]; linarith [hMinGe i μ, hMinEqExactModCas i μ, hMinIdentity_6 i μ])
      hS1 hHbEq
  have hMinGt_6 : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) i μ => min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.add hreg hMinGt_10 hMinIdentity_5 hMinGt_8 hPowEqBy_116 (by rw [hρ]; linarith) (by rw [hρ]; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) hHUImpl frameInProof_14
  have hCutEqMin : w.SrcCompatAevalIffTgtData ω S n' (fun _ (_ : Unit) i μ => min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) β (fun _ : Unit => q₀) _ _ :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.aevalEqRange hreg hMinGt_8 hσ hPowEqBy_116 hq₀ (fun _ => hPowEqGcongr_2) (θ := 2) (by norm_num; linarith)
      (by rw [hρ]; linarith) (by rw [hρ]; linarith) hMinGt_6
  have hr : ∀ (γ : ℝ → ℝ) (i : ℕ) (μ : ℝ), ((pairIdentity_3 γ e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) = MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e ((4 * j + 2) ^ 3) i :=
    fun γ i μ => Real.coe_toNNReal _ (MaxLeMaxAntitoneTheory.pairIdentityNonneg _ _ _ _)
  have hw : (((MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) = MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j := Real.coe_toNNReal _ (MaxLeMaxAntitoneTheory.pairIdentityNonneg _ _ _ _)
  have hb_eq : ∀ i μ, (((min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) = FilterPrimesPrimesCondition.maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ := by
    intro i μ
    rw [FilterPrimesPrimesCondition.maxMinEqMax j hde he]
    simp only [NNReal.coe_sub_def, NNReal.coe_add, NNReal.coe_min, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat,
      hρ, hr, hw]
  obtain ⟨hp1, -, -, hRadicalEqBy⟩ := FilterPrimesPrimesCondition.maxMinBound_2 j hlo hlh hde hDeBound he heImpl hH hU hL
  have hbz : ∀ i μ, ¬ (i < j ∧ μ ∈ Set.Ioo lo hi) → (min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) = 0 := by
    intro i μ h
    have h1 := (hp1 i μ).2
    rw [← hb_eq] at h1
    simp only [FilterPrimesPrimesCondition.detEqFromCols, if_neg h] at h1
    exact NNReal.coe_eq_zero.mp (le_antisymm h1 (NNReal.coe_nonneg _))
  have bbImpl : ∀ i μ, (((min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by
    rw [hb_eq]
    have h := (hp1 i μ).2
    simp only [FilterPrimesPrimesCondition.detEqFromCols] at h
    split_ifs at h <;> linarith
  have constantCoeffEqAdd := measurableConditionGt_5 (a := fun i μ => min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1) (F := fun x => x - 2) hMeasurableConditionGtMin_4
    (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have hMeasurableConditionGtMin_3 : MeasurableCondition j (fun i μ => (min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) := by
    obtain ⟨hm, hbdImpl, hd, -⟩ := constantCoeffEqAdd
    exact ⟨hm, hbdImpl, hd, fun i hi => funext fun μ => hbz i μ (fun h => absurd h.1 (by omega))⟩
  have hValuationEqBy_3 : ∀ P ∈ ω.S, (j : ℝ) * Real.log P ≤ S := fun P hP =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hJBound_2) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
      (hHbEq P hP)
  have subgroupInProof_5 : MeasurableConditionCardCondition ω S n' (fun _ (_ : Unit) i μ => (min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    iocGt_2 constantCoeffEqAdd (fun i μ => (bbImpl i μ).trans hS1) hS1 hHbEq
  have hMinGt_9 : MeasurableConditionCardCondition ω S j (fun _ (_ : Unit) i μ => (min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    iocGt_2 hMeasurableConditionGtMin_3 (fun i μ => (bbImpl i μ).trans hS1) hS1 hValuationEqBy_3
  have hlowImpl : w.SrcCompatAevalIffTgtData ω S j (fun _ (_ : Unit) i μ => (min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q₀) _ _ := fun X hX =>
    PairMemDomUpperData.FamilyCondition.finitePlaceLeInfinitePlace hreg hJBound_2 (lamMatrix w (β := β) hS1 hreg.2.1 subgroupInProof_5 hq₀ hX) hMinGt_9 (hCutEqMin X hX)
  have hsh : w.SrcCompatAevalIffTgtData ω S j (fun _ (_ : Unit) i μ => (min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q) _ _ :=
    PairMemDomUpperData.SrcCompatAevalIffTgtData.restrictImpl_2 hreg hMinGt_9 hσ (HbEqIooSubsetIocSelfTheory.leTransOneLtGt w hJBound_2 hq₀) (HbEqIooSubsetIocSelfTheory.leTransOneLtGt w hjn hq) (fun _ => realInProof_95) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) hlowImpl
  have hMeasurableConditionIdentity_9 : MeasurableCondition j (elimEqMatrix j (Set.Ioc lo hi)) := measurableConditionIoc j lo hi
  have hIocEqBy_2 : ∀ i μ, ((elimEqMatrix j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro i μ
    unfold elimEqMatrix
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  have hIocIdentity_2 : MeasurableConditionCardCondition ω S j (fun _ (_ : Unit) => elimEqMatrix j (Set.Ioc lo hi)) :=
    iocGt_2 hMeasurableConditionIdentity_9 (fun i μ => (hIocEqBy_2 i μ).trans hS1) hS1 hValuationEqBy_3
  have hDistLeLam : ∀ P ∈ ω.S, ∑ _α : Unit, Cone.finrankZMod (P : ℕ) j (fun i μ => (min (4 * (pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i μ - (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) (elimEqMatrix j (Set.Ioc lo hi)) ≤
      Real.sqrt (3 * j * de) ^ 2 := by
    intro P _
    rw [Real.sq_sqrt (by positivity), Fintype.sum_unique]
    refine (coneLeRange (P : ℕ) j hlo (hi := hi) (C := 1) (fun i => hMeasurableConditionGtMin_3.1 i) (fun i => hMeasurableConditionIdentity_9.1 i)
      (fun i μ => ⟨bbImpl i μ, hIocEqBy_2 i μ⟩) (fun i μ h => ?_)).trans (le_trans (le_of_eq ?_) hRadicalEqBy)
    · rcases h with h | h
      · by_contra hμ
        exact h (hbz i μ (fun h' => hμ (Set.Ioo_subset_Icc_self h'.2)))
      · by_contra hμ
        apply h
        unfold elimEqMatrix
        split_ifs
        · have : μ ∉ Set.Ioc lo hi := fun h' => hμ (Set.Ioc_subset_Icc_self h')
          simp [Set.indicator_apply, this]
        · rfl
    · refine Finset.sum_congr rfl fun i hi' => ?_
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(Set.countable_singleton hi).ae_notMem volume] with μ hμ _
      have hμ' : μ ≠ hi := hμ
      have hij : i < j := Finset.mem_range.mp hi'
      have hAddBound_18 : ((elimEqMatrix j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) = FilterPrimesPrimesCondition.detEqFromCols j lo hi i μ := by
        unfold elimEqMatrix FilterPrimesPrimesCondition.detEqFromCols
        rw [if_pos hij]
        by_cases h : μ ∈ Set.Ioo lo hi
        · simp [Set.indicator_apply, Set.Ioo_subset_Ioc_self h, hij, h]
        · have : μ ∉ Set.Ioc lo hi := fun h2 => h ⟨h2.1, lt_of_le_of_ne h2.2 hμ'⟩
          simp [Set.indicator_apply, this, h]
      simp only [hb_eq, hAddBound_18]
  intro X hX
  have h9Impl := PairMemDomUpperData.FamilyCondition.unfoldAddNonneg hMinGt_9 hIocIdentity_2 (Real.sqrt_nonneg _) hDistLeLam (hsh X hX)
  have h10Impl := PairMemDomUpperData.FamilyCondition.totalDegreeInProof hjn hIocIdentity_2 h9Impl
  refine PairMemDomUpperData.FamilyCondition.mono h10Impl ?_ ?_
  · rw [hρ]
    linarith [show (4 + 40 / de) * B = 4 * B + 40 / de * B by ring]
  · rw [hρ]
    linarith [show (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ by ring]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
