module
public import P.GaloisReductionEstimates.ResidueInvariance.CurToExt
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.MatrixBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NeZeroAlgebraicNumbersCurData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p} (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S)

private theorem rangeIoiEqDivisorsImage_2 : rangeIoi_3 sc.n D.divisorsImage.b = D.divisorsImage.matrixInProof_19 * (D.gMemIdeal + D.divisorsImageInr) := by
  have hA0Impl : 0 ≤ D.divisorsImage.matrixInProof_19 := le_trans g.hValuePos.le D.divisorsImage.hMatrixBound_3
  have hs : ∀ i, rangeIoi_2 sc.n (D.divisorsImage.b i) = D.divisorsImage.matrixInProof_19 * rangeIoi_2 sc.n (D.divisorsImage.a i) := by
    intro i
    simp only [rangeIoi_2, NeZeroAlgebraicNumbersNoneData.b, NNReal.coe_mul, Real.coe_toNNReal _ hA0Impl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext μ
    ring
  simp only [rangeIoi_3, hs, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [gMemIdeal, rangeIoiDivisorsImage, divisorsImageInr, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  ring

private theorem topLeMul_3 (B : FamElimInrDepNilData) (hB : B.Is fun o => (D.divisorsImage.X o, D.divisorsImage.T₀ o, D.Y o)) :
    radius (B.top w.W) ^ 2 ≤ 3 * sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hTop : B.top w.W = entropyFiltration w.W (fun o => (D.divisorsImage.X o, D.divisorsImage.T₀ o, D.Y o)) := by
    rw [entropyFiltration, hB]
    rfl
  rw [hTop, radius_sq_entropyFiltration_eq_entropy hB.detLog]
  refine (ZeroFreeHalfPlane.logBound_3 hB.detLog).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, w.cardIdentity_3, w.cardIdentity_3]
  rcases Nat.eq_zero_or_pos (Fintype.card carrierInProof_13) with h0 | h0
  · rw [h0]
    simp only [zero_mul, mul_zero, Nat.cast_zero, Real.log_zero]
    linarith
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hQ : (0 : ℝ) < AlgebraicNumbersImpl (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hΘ : (0 : ℝ) < Fintype.card carrierInProof_13 := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hN _).ne' (mul_pos hΘ (pow_pos hQ _)).ne',
      Real.log_mul hΘ.ne' (pow_pos hQ _).ne', Real.log_pow, Real.log_pow]
    have h1 := D.divisorsImage.hAlgebraicNumbersLeCard.2
    have h2 := (D.divisorsImage.hPowLeAlgebraicNumbers (.inr ())).2
    have h3 : Real.log (Fintype.card carrierInProof_13) ≤ sc.T := by
      rw [Real.log_le_iff_le_exp hΘ]
      exact D.divisorsImage.hCardLeExp
    linarith

variable {D}

theorem powLeMatrix_4 (B : FamElimInrDepNilData) (hB : B.Is fun o => (D.divisorsImage.X o, D.divisorsImage.T₀ o, D.Y o)) :
    -(D.gMemIdeal + D.divisorsImageInr) - D.o / (g.β * sc.T ^ 2) ≤
      conePairing D.submonoidEndRes (submonoidEnd.coeffEqSupport (haveIPrime_2 p.1.P) (S.polynomialIdentity (B.existsCharZeroIsAlgClosed w.W))) := by
  have hβ := g.hValuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hA : g.β ≤ D.divisorsImage.matrixInProof_19 := D.divisorsImage.hMatrixBound_3
  have hA0Impl : 0 < D.divisorsImage.matrixInProof_19 := lt_of_lt_of_le hβ hA
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
    rw [D.cur.hk]
    exact Nat.le_ceil _
  have hPowEqTEq : 0 < sc.T ^ 60 := by positivity
  have hk0Impl : 0 < (D.cur.k : ℝ) := lt_of_lt_of_le hPowEqTEq hk
  have hneg := D.cur.neg B (topLeMul_3 D B hB)
  have hip := S.res.matrixBound_95 D.cur.D D.cur.k D.divisorsImage.matrixInProof_19.toNNReal (B.existsCharZeroIsAlgClosed w.W)
  rw [Real.coe_toNNReal _ hA0Impl.le] at hip
  refine le_trans ?_ hip
  rw [le_div_iff₀ (mul_pos hk0Impl hA0Impl)]
  refine le_trans ?_ hneg
  rw [rangeIoiEqDivisorsImage_2 D]
  have hErrBound : D.cur.err ≤ D.o * (D.cur.k * D.divisorsImage.matrixInProof_19) := by
    have e1 : D.o = 20 * g.β / sc.T ^ 20 := by
      simp only [o, zpow_neg, zpow_ofNat]
      ring
    rw [e1]
    have e2 : 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) = 20 * g.β ^ 2 * sc.T ^ 40 := by
      field_simp
    have hPowBound_74 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hb2 : 0 < g.β ^ 2 := by positivity
    calc D.cur.err ≤ g.β ^ 2 * sc.T ^ 30 := D.cur.logLeMax
      _ ≤ 20 * g.β ^ 2 * sc.T ^ 40 := by
        have h5 := mul_le_mul_of_nonneg_left hPowBound_74 hb2.le
        have h6Impl : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
        linarith
      _ = 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) := e2.symm
      _ ≤ 20 * g.β / sc.T ^ 20 * (D.cur.k * D.divisorsImage.matrixInProof_19) := by gcongr
  have logInProof_149 : 0 < g.β * sc.T ^ 2 := by positivity
  have h4 : D.cur.err / (g.β * sc.T ^ 2) ≤ D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.divisorsImage.matrixInProof_19) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hErrBound logInProof_149.le
  have e3Impl : (-(D.gMemIdeal + D.divisorsImageInr) - D.o / (g.β * sc.T ^ 2)) * (D.cur.k * D.divisorsImage.matrixInProof_19) =
      -(D.cur.k * (D.divisorsImage.matrixInProof_19 * (D.gMemIdeal + D.divisorsImageInr))) - D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.divisorsImage.matrixInProof_19) := by
    ring
  rw [e3Impl]
  linarith

end NeZeroAlgebraicNumbersCurData

end ArtinLSeries.ResidueInvariance
