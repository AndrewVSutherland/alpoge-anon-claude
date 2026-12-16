module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound9
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SpanLeCard

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.SubalgebraGamPrimitiveElementData

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
  (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)

theorem scBound_2 : (1 : ℝ) ≤ R.sc'.T := by
  rw [R.hScEqGam]
  exact one_le_pow₀ (le_trans (by norm_num) R.hZBound)

theorem powLeCard_16 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (ha : lamInProof subalgebraInProof.w R.sc' R.matrixInProof_11 R.B' m a)
    (hq : IntegralIdentityLogCondition subalgebraInProof.w R.sc' m q) {X : MixedSampleSpace → expIdentity subalgebraInProof.w.D q} (hX : IsUniformLocal X) :
    radius (R.ℛ.fractionRingAlgebraMap a q X) ^ 2 ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T + 1 := by
  have hc := R.hMatrixBound_6
  have h1 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow R.ℛ (by omega) (by omega) ha ha hq hX
  rw [matrixEqPow] at h1
  have h1Impl := (abs_le.mp h1).2
  obtain ⟨_, _, g, hAddLeFoldl, _, hon⟩ := ha
  have coefficientNormInProof := R.scBound_2
  have hPowEqPolynomial : (0 : ℝ) < R.sc'.T := by linarith
  have expInProof_150 : (g.K : ℝ) * g.η ≤ Real.log R.sc'.T :=
    (Real.le_log_iff_exp_le hPowEqPolynomial).2 hAddLeFoldl.1.2.2.1
  have transvectionInProof_6 : rangeIoi_5 m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T := by
    unfold rangeIoi_5
    calc ∑ τ, rangeIoi m (a τ) (a τ) ≤ ∑ sumLeSum : L ≃ₐ[ℚ] L, (m : ℝ) * Real.log R.sc'.T := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine le_trans (rangeIoiLeMul_2 (hon τ).2.1 (hon τ).2.2 (hon τ).1.1) ?_
          exact mul_le_mul_of_nonneg_left expInProof_150 (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hErrBound : R.sc'.e * R.sc'.T ^ 2 ≤ 1 := by
    rw [R.e'_eq]
    have hcoordEach_2 : R.sc'.T ^ 2 ≤ R.sc'.T ^ R.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof (by omega)
    have isPreconnectedInProof_12 : (0 : ℝ) < R.sc'.T ^ R.matrixInProof_11 := by positivity
    rw [inv_mul_le_iff₀ isPreconnectedInProof_12, mul_one]
    exact hcoordEach_2
  linarith

theorem submoduleZModLeCard {X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q} {Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'}
    (h : R.HaveISubalgebraCondition X Xb) (hT : ∀ k, lamInProof subalgebraInProof.w R.sc' R.matrixInProof_11 R.B' subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k)))
    (hA : IntegralIdentityLogCondition subalgebraInProof.w R.sc' subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q) :
    radius (R.submoduleZMod_17 X) ^ 2 ≤
      Fintype.card R.cardCharZero * (Fintype.card (L ≃ₐ[ℚ] L) * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.sc'.T + 1) := by
  have := subalgebraInProof.neZeroInProof
  have h1 : IsUniformLocal (pairVariables (fun o k => X k o) (fun o b => Xb b o)) := h
  have hEvalAddMonoidHomIdentity : IsUniformLocal (fun o k => X k o) := ExportDependsOnTheory.submoduleSubmoduleHA h1
  have hs := ArtinLSeries.SumMapLeLogIffExpLeTheory.spanEqSum_2 subalgebraInProof.w hEvalAddMonoidHomIdentity (fun k => R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S k)) subalgebraInProof.q (X k))
    (fun k => R.ℛ.topInProof_2 (X k) (hT k) hA (R.artinLSeries_28 h k)) (fun k => R.ℛ.fix (X k) (hT k) hA (R.artinLSeries_28 h k))
  rw [show R.submoduleZMod_17 X = boxSum Finset.univ (fun k => R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S k)) subalgebraInProof.q (X k)) from rfl, hs]
  calc ∑ k, radius (R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S k)) subalgebraInProof.q (X k)) ^ 2
      ≤ ∑ _k : R.cardCharZero, ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.sc'.T + 1) :=
        Finset.sum_le_sum fun k _ => R.powLeCard_16 (hT k) hA (R.artinLSeries_28 h k)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem subalgebraLeCard_2 {X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q} {Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'}
    (h : R.HaveISubalgebraCondition X Xb) :
    radius (R.subalgebraInProof_13 X Xb) ^ 2 ≤ Fintype.card R.cardCharZero * Fintype.card subalgebraInProof.w.D * Real.log subalgebraInProof.q := by
  have := subalgebraInProof.neZeroInProof
  have hL := R.locGt_12 h
  rw [show R.subalgebraInProof_13 X Xb = entropyFiltration subalgebraInProof.w.W _ from rfl, radius_sq_entropyFiltration_eq_entropy hL]
  refine le_trans (ZeroFreeHalfPlane.logBound_3 hL) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

end ArtinLSeries.SubalgebraGamPrimitiveElementData
