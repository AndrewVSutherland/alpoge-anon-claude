module
public import P.GaloisReductionEstimates.FiltrationReduction.CurRes
public import P.GaloisReductionEstimates.FiltrationReduction.DivisorsImageIdentity2
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisReductionEstimates.FiltrationReduction.MonotoneGt
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.MatrixBound
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.LoLeZpowOfNatTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C]
  {p : valuationSubringInProof L} (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p)

theorem curLeSubmonoidEnd {Or : ℝ}
    (hOr : ∀ q, 2 * matrixInProof_92 sc g ≤ q → (w.res p).ValuationLamCondition D.cur.D.saturatedFiltration OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.rangeIoiDivisorsImage - D.o - Or / (D.cur.k * D.divisorsImage.matrixInProof_19) ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (t • D.repEqZero D.Y) D.submonoidEndRes := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans D.logBound.1.2.2.2.1
  have isCoprimeAlgebraMap_2 : g.β ≤ D.divisorsImage.matrixInProof_19 := D.divisorsImage.hMatrixBound_3
  have hMatrixNonneg_3 : 0 < D.divisorsImage.matrixInProof_19 := by linarith
  have hOneLeLo : 1 ≤ D.lo := hAddBound_15.trans D.mulBoundInProof_2
  have hLoNonneg_2 : 0 < D.lo := by linarith
  have hLogEqBy_2 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.lamBound_5
  have hCur : 0 ≤ Or :=
    ((w.res p).valueNonneg_38 D.cur.D.saturatedFiltration OnePoint.infty (2 * matrixInProof_92 sc g)).trans (hOr _ le_rfl)
  have hcard : (Fintype.card (expIdentity w.D (AlgebraicNumbersImpl (.inr ()))) : ℝ) ≤ Real.exp (2 * sc.T) := by
    have hQ : (0 : ℝ) < AlgebraicNumbersImpl (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hs := (D.divisorsImage.hPowLeAlgebraicNumbers (.inr ())).2
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, ← Real.exp_log hQ, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hpr : eventProbability (fun o => (fun x => lieLeNorm (w.linearIndependentMemSubmodule 1) x) (D.Y o) ≠ D.divisorsImage.V (some (.inr D.divisorsImage.j)) o) ≤
      (sc.T ^ 901)⁻¹ := by
    rw [ExportDependsOnTheory.valueEqZero_26 (fun o h => h rfl)]
    positivity
  obtain ⟨y, hy, hdy, hSphereMembership⟩ := D.cur.hTLePow D.lo hOneLeLo hLogEqBy_2 (expIdentity w.D (AlgebraicNumbersImpl (.inr ()))) hcard D.Y
    (D.divisorsImage.noneInProof _) (fun x => lieLeNorm (w.linearIndependentMemSubmodule 1) x) hpr ∅ (by simp) (by simp)
  rw [HfMeasHuIntTheory.divisorsImageIdentity D D.lo hLoNonneg_2.le le_rfl] at hSphereMembership
  let g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]
  have hg₀ : g₀.det = 1 := by simp [g₀, Matrix.det_fin_two_of]
  have hgx : g₀.map p.1.ι = toZeroMatrix (OnePoint.infty : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, toZeroMatrix]
  have constantHImpl : toF (𝔽 := L) g₀ = toZeroMatrix (OnePoint.infty : OnePoint L) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, toZeroMatrix]
  have hw : dist (D.lo.toNNReal • D.repEqZero D.Y) ((w.res p).resInProof y) ≤ 3 := by
    have hF : D.repEqZero D.Y = (w.res p).resInProof (entropyFiltration w.W D.Y) :=
      (resIdentity_4 w.toSubmoduleMaskElimMaskData p (D.divisorsImage.noneInProof (.inr ())).1).symm
    rw [hF, ← DepSubalgebraEndDegreeDepData.resIdentity]
    exact ((w.res p).distBound_9 _ _).trans (by rw [dist_comm]; exact hdy)
  have elimNode := DepSubalgebraEndDegreeDepData.toFLeSubmonoidEnd_2 (Z := w.res p) D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal hg₀ hgx hy hw
    (le_refl (2 * matrixInProof_92 sc g)) (hOr _ le_rfl)
  rw [constantHImpl] at elimNode
  have hAddBound_20 : 6 * radius ((w.res p).submonoidEndHaveIPrime D.cur.D.saturatedFiltration) ≤ 2 * D.cur.err := by
    rw [(w.res p).submonoidEndOnePointEq D.cur.D.saturatedFiltration (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.cardBound_7]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) hMatrixNonneg_3
  have hErrBound : 4 * D.cur.err ≤ D.o * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) := by
    have hOrderBound : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have filterInProof_54 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← hOrderBound]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) := by
            have hT0Impl : 0 < sc.T := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul hk isCoprimeAlgebraMap_2 filterInProof_54 (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (by norm_num) filterInProof_54) (by positivity))
        _ = D.o * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) := by
            rw [NeZeroAlgebraicNumbersCurData.o, zpow_neg, zpow_ofNat]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have h3 := D.cur.logLeMax
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have h6Impl : 0 ≤ g.β ^ 2 * sc.T ^ 40 := mul_nonneg h4 (by positivity)
    linarith
  have hScIdentity_5 : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ hLoNonneg_2.le
  have hMatrixLePow_2 : ((D.divisorsImage.matrixInProof_19.toNNReal : ℝ≥0) : ℝ) = D.divisorsImage.matrixInProof_19 := Real.coe_toNNReal _ hMatrixNonneg_3.le
  have hmainImpl : D.lo * D.rangeIoiDivisorsImage - D.o - Or / (D.cur.k * D.divisorsImage.matrixInProof_19) ≤
      submonoidEnd.isIntegralToSubring OnePoint.infty (D.lo.toNNReal • D.repEqZero D.Y) D.submonoidEndRes := by
    refine le_trans ?_ elimNode
    rw [hMatrixLePow_2, le_div_iff₀ hK, sub_mul, sub_mul, div_mul_cancel₀ _ hK.ne']
    have e : D.lo * D.rangeIoiDivisorsImage * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) = D.cur.k * (D.lo * D.divisorsImage.matrixInProof_19 * D.rangeIoiDivisorsImage) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with loToNNReal
  have hLoEqNNReal : 0 < lo' := by rw [← NNReal.coe_pos, hScIdentity_5]; exact hLoNonneg_2
  set s : ℝ≥0 := t / lo' with hsdef
  have hs1 : s ≤ 1 := by
    rw [hsdef, div_le_one hLoEqNNReal, ← NNReal.coe_le_coe, hScIdentity_5]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ hLoEqNNReal.ne'
  have hcc := BinaryForms.submonoidEnd.leOfTendstoOfTendstoConstMul D.submonoidEndRes OnePoint.infty 0 (lo' • D.repEqZero D.Y) (s : ℝ)
    ⟨s.2, by exact_mod_cast hs1⟩
  rw [RadialMetricAction.ZeroSmulMetricSpaceTheory.zeroSmulOneSmulEq _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [BinaryForms.submonoidEnd.valueEqZero_29] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← hScIdentity_5, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o + Or / (D.cur.k * D.divisorsImage.matrixInProof_19) := by
    have : 0 ≤ D.o := by
      simp only [NeZeroAlgebraicNumbersCurData.o]; have := g.hValuePos; positivity
    have : 0 ≤ Or / (D.cur.k * D.divisorsImage.matrixInProof_19) := div_nonneg hCur hK.le
    linarith
  have hm := mul_le_mul_of_nonneg_left hmainImpl hs0
  have e2 : (s : ℝ) * (D.lo * D.rangeIoiDivisorsImage - D.o - Or / (D.cur.k * D.divisorsImage.matrixInProof_19)) =
      t * D.rangeIoiDivisorsImage - s * (D.o + Or / (D.cur.k * D.divisorsImage.matrixInProof_19)) := by rw [← hsr]; ring
  rw [e2] at hm
  have e3Impl : s * (D.o + Or / (D.cur.k * D.divisorsImage.matrixInProof_19)) ≤ D.o + Or / (D.cur.k * D.divisorsImage.matrixInProof_19) :=
    mul_le_of_le_one_left hE hs1'
  have e4 : (1 - (s : ℝ)) * 0 + s * submonoidEnd.isIntegralToSubring OnePoint.infty (lo' • D.repEqZero D.Y) D.submonoidEndRes =
      s * submonoidEnd.isIntegralToSubring OnePoint.infty (lo' • D.repEqZero D.Y) D.submonoidEndRes := by ring
  rw [e4] at hcc
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.LoLeZpowOfNatTheory
