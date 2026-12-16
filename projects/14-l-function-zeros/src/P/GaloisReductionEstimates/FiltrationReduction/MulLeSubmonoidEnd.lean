module
public import P.GaloisReductionEstimates.ResidueInvariance.CurToExt
public import P.GaloisReductionEstimates.FiltrationReduction.MonotoneGt
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.MatrixBound
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.ResidueInvariance.LoCurTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p} (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S)

theorem logLePow_21 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ coefficientNormInProof
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hT0Impl
  push_cast at h3
  nlinarith

theorem mulLeSubmonoidEnd_3 (x : OnePoint (AlgebraicClosureZMod p.1.P)) (g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg₀ : g₀.det = 1)
    (hgx : g₀.map p.1.ι = toZeroMatrix x) {Γ : Type} (Z : MixedSampleSpace → Γ) (hZImpl : Loc Z) (m : ℝ) (y : w.W.M.F)
    (hy : IsIntegerStepWithin y (matrixInProof_92 sc g)) (hdy : dist y (D.lo.toNNReal • entropyFiltration w.W Z) ≤ 3)
    (hSphereMembership : D.cur.k * (D.lo * D.divisorsImage.matrixInProof_19 * m) - 2 * D.cur.err ≤
      D.cur.D.saturatedFiltration.matrixLimUnder (toF g₀) y (matrixInProof_92 sc g))
    (hOr : S.res.ValuationLamCondition D.cur.D.saturatedFiltration x (2 * matrixInProof_92 sc g) ≤ g.β ^ 2 * sc.T ^ 40)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * m - D.o ≤ submonoidEnd.isIntegralToSubring x (t • D.repEqZero Z) D.submonoidEndRes := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.hPowLeC
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hAddBound_15 : 1 ≤ g.β := by
    obtain ⟨-, -, hPowBound_72, -⟩ := D.logBound.1.2
    exact le_trans (one_le_pow₀ (by linarith)) hPowBound_72
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have isCoprimeAlgebraMap_2 : g.β ≤ D.divisorsImage.matrixInProof_19 := D.divisorsImage.hMatrixBound_3
  have hMatrixNonneg_3 : 0 < D.divisorsImage.matrixInProof_19 := by linarith
  have hOneLeLo : 1 ≤ D.lo := hAddBound_15.trans D.mulBoundInProof_2
  have hLoNonneg_2 : 0 < D.lo := by linarith
  have hw : dist (D.lo.toNNReal • D.repEqZero Z) (S.res.resInProof y) ≤ 3 := by
    have hF : D.repEqZero Z = S.res.resInProof (entropyFiltration w.W Z) := rfl
    rw [hF, ← DepSubalgebraEndDegreeDepData.resIdentity]
    exact (S.res.distBound_9 _ _).trans (by rw [dist_comm]; exact hdy)
  have elimNode := DepSubalgebraEndDegreeDepData.toFLeSubmonoidEnd_2 (Z := S.res) D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal hg₀ hgx hy hw
    (le_refl (2 * matrixInProof_92 sc g)) hOr
  have hAddBound_20 : 6 * radius (S.res.submonoidEndHaveIPrime D.cur.D.saturatedFiltration) ≤ 2 * D.cur.err := by
    rw [S.res.submonoidEndOnePointEq D.cur.D.saturatedFiltration (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.cardBound_7]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) hMatrixNonneg_3
  have hErrBound : 4 * D.cur.err + g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) := by
    have hOrderBound : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have filterInProof_54 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← hOrderBound]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) := by gcongr
        _ = D.o * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) := by
            rw [show D.o = 20 * g.β * (sc.T ^ 20)⁻¹ by simp [NeZeroAlgebraicNumbersCurData.o, zpow_neg]]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have h3 := D.cur.logLeMax
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have h6Impl : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith
  have hMatrixLePow_2 : ((D.divisorsImage.matrixInProof_19.toNNReal : ℝ≥0) : ℝ) = D.divisorsImage.matrixInProof_19 := Real.coe_toNNReal _ hMatrixNonneg_3.le
  have hScIdentity_5 : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ hLoNonneg_2.le
  have hmainImpl : D.lo * m - D.o ≤ submonoidEnd.isIntegralToSubring x (D.lo.toNNReal • D.repEqZero Z) D.submonoidEndRes := by
    refine le_trans ?_ elimNode
    rw [hMatrixLePow_2, le_div_iff₀ hK, sub_mul]
    have e : D.lo * m * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) = D.cur.k * (D.lo * D.divisorsImage.matrixInProof_19 * m) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with loToNNReal
  have hLoEqNNReal : 0 < lo' := by rw [← NNReal.coe_pos, hScIdentity_5]; exact hLoNonneg_2
  set s : ℝ≥0 := t / lo' with hsdef
  have hs1 : s ≤ 1 := by
    rw [hsdef, div_le_one hLoEqNNReal, ← NNReal.coe_le_coe, hScIdentity_5]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ hLoEqNNReal.ne'
  have hcc := BinaryForms.submonoidEnd.leOfTendstoOfTendstoConstMul D.submonoidEndRes x 0 (lo' • D.repEqZero Z) (s : ℝ) ⟨s.2, by exact_mod_cast hs1⟩
  rw [RadialMetricAction.ZeroSmulMetricSpaceTheory.zeroSmulOneSmulEq _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [BinaryForms.submonoidEnd.valueEqZero_29] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← hScIdentity_5, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o := by simp only [NeZeroAlgebraicNumbersCurData.o]; have := g.hValuePos; positivity
  have hm := mul_le_mul_of_nonneg_left hmainImpl hs0
  have e2 : (s : ℝ) * (D.lo * m - D.o) = t * m - s * D.o := by rw [← hsr]; ring
  rw [e2] at hm
  have e3Impl : s * D.o ≤ D.o := mul_le_of_le_one_left hE hs1'
  have e4 : (1 - (s : ℝ)) * 0 + s * submonoidEnd.isIntegralToSubring x (lo' • D.repEqZero Z) D.submonoidEndRes = s * submonoidEnd.isIntegralToSubring x (lo' • D.repEqZero Z) D.submonoidEndRes := by ring
  rw [e4] at hcc
  linarith

end ArtinLSeries.ResidueInvariance.LoCurTheory
