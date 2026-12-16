module
public import P.GaloisReductionEstimates.ResidueInvariance.CurToExt
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.DistLeToF
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.ResidueGeometry.UnipotentAveraging.DistBound

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.ResidueInvariance.SqrtDivDecEqTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p} (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S)

theorem supportMonomialEq_4 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (h : SaturatedFiltration M) (q : K × K) {a : K} (ha : a ≠ 0) :
    h.fiber (a • q) = h.fiber q := by
  apply L2Filtration.ext
  funext b
  simp only [BinaryForms.SaturatedFiltration.fiber, IsL2Filtration.stepEqApp]
  exact BinaryForms.SaturatedFamily.matrixMatrixIdentityEq _ q ha

theorem powIdentity_199 (a k n Or X : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) :
    (a⁻¹ * (k⁻¹ * n)) ^ 2 + (n / (k * a)) ^ 2 - 2 * ((n ^ 2 / k - Or - 0 * X) / (k * a ^ 2)) =
      (2 * Or / k) / a ^ 2 := by
  field_simp
  ring

theorem distLeCur {Or : ℝ}
    (hOr : ∀ q, 2 * matrixInProof_92 sc g ≤ q → S.res.ValuationLamCondition D.cur.D.saturatedFiltration OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc (D.divisorsImage.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.divisorsImage.τ) (some (.inr ()), D.divisorsImage.τ))
      D.divisorsImage.V x) :
    dist (D.submonoidEndRes.ringHomBound OnePoint.infty) (S.polynomialIdentity x) ≤ D.curInProof + √(2 * Or / D.cur.k) / D.divisorsImage.matrixInProof_19 := by
  set Z := S.res with hZImpl
  set h := D.cur.D.saturatedFiltration with hh
  set k := D.cur.k with hLogHeight_12
  set a : ℝ≥0 := D.divisorsImage.matrixInProof_19.toNNReal with hAEqAdd_2
  have hβ := g.hValuePos
  have isCoprimeAlgebraMap_2 : g.β ≤ D.divisorsImage.matrixInProof_19 := D.divisorsImage.hMatrixBound_3
  have hMatrixNonneg_3 : 0 < D.divisorsImage.matrixInProof_19 := lt_of_lt_of_le hβ isCoprimeAlgebraMap_2
  have haR : (a : ℝ) = D.divisorsImage.matrixInProof_19 := Real.coe_toNNReal _ hMatrixNonneg_3.le
  have ha : 0 < a := by rw [← NNReal.coe_pos, haR]; exact hMatrixNonneg_3
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hk2Impl : 2 ≤ k := by
    have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
      calc (2 : ℝ) ≤ 100 := by norm_num
        _ ≤ sc.T := hT
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (2 : ℝ) ≤ (⌈sc.T ^ 60⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
    rw [hLogHeight_12, D.cur.hk]
    exact_mod_cast h2
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set intermediateFieldInProof_7 : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with hGLeM
  have hgdet : intermediateFieldInProof_7.det = 1 := by simp [hGLeM, Matrix.det_fin_two]
  have hgx : intermediateFieldInProof_7.map p.1.ι = toZeroMatrix (OnePoint.infty : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hGLeM, toZeroMatrix]
  have hzeroImpl : onePointMatrix (toF intermediateFieldInProof_7 : Matrix (Fin 2) (Fin 2) L) = (-1 : L) • ((1, 0) : L × L) := by
    simp [hGLeM, onePointMatrix, toF]
  have hoff : D.cur.D.subalgebraMvPolynomial (onePointMatrix (toF intermediateFieldInProof_7 : Matrix (Fin 2) (Fin 2) L)) := by
    rw [hzeroImpl]
    refine ⟨by simp, fun v => ?_⟩
    simp [BinaryForms.Data.natDegreeNeEval, D.cur.hg v, matrixInProof_31, toF]
  have hSLeUniv : h.fiber (onePointMatrix (toF intermediateFieldInProof_7 : Matrix (Fin 2) (Fin 2) L)) = h.fiber (1, 0) := by
    rw [hzeroImpl]; exact supportMonomialEq_4 h _ (by norm_num)
  have hR : ∀ v, D.cur.D.R v ≤ D.divisorsImage.R₀ := fun v => (D.cur.hR v).le
  have hOnePointIdentity_4 : Z.ValuationLamCondition h OnePoint.infty (max (2 * (D.divisorsImage.R₀ + 3)) (2 * matrixInProof_92 sc g)) ≤ Or :=
    hOr _ (le_max_right _ _)
  set u : w.W.M.F := (k : ℝ≥0)⁻¹ • h.fiber (1, 0) with hu
  set Φ := a⁻¹ • Z.resInProof u with hΦ
  have hResIdentity_8 : a • Φ = Z.resInProof u := by rw [hΦ, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have he : dist (Z.resInProof ((k : ℝ≥0)⁻¹ • h.fiber (onePointMatrix (toF intermediateFieldInProof_7 : Matrix (Fin 2) (Fin 2) L)))) (a • Φ) ≤ 0 := by
    rw [hSLeUniv, hResIdentity_8, dist_self]
  have key := DepSubalgebraEndDegreeDepData.distLeToF Z D.cur.D hk2Impl hR ha hgdet hgx hoff (le_max_left _ _) hOnePointIdentity_4 he
  rw [hSLeUniv] at key
  have hMulIdentity_40 : radius Φ = (a : ℝ)⁻¹ * ((k : ℝ)⁻¹ * radius (h.fiber (1, 0))) := by
    rw [hΦ, RadialMetricAction.valuationIdentity_3, (DepSubalgebraEndDegreeDepData.resIdentity_2 Z u).2, hu, RadialMetricAction.valuationIdentity_3]
    simp only [NNReal.coe_inv, NNReal.coe_natCast]
  have hLtOfLtOfLeIdentity_8 : radius (Z.zModGtSub h k a) = radius (h.fiber (1, 0)) / ((k : ℝ) * a) := by
    rw [DepSubalgebraEndDegreeDepData.mulIdentity_134, DepSubalgebraEndDegreeDepData.submonoidEndOnePointEq Z h (p := ((1, 0) : L × L)) (by simp)]
  rw [hMulIdentity_40, hLtOfLtOfLeIdentity_8] at key
  have keyImpl : dist ((Z.zModGtSub h k a).ringHomBound OnePoint.infty) Φ ^ 2 ≤ (2 * Or / k) / (a : ℝ) ^ 2 := by
    exact key.trans (le_of_eq (powIdentity_199 (a : ℝ) (k : ℝ) (radius (h.fiber (1, 0))) Or (radius (Z.submonoidEndHaveIPrime h))
      (NNReal.coe_pos.2 ha).ne' hkInProof.ne'))
  have hd1Impl : dist ((Z.zModGtSub h k a).ringHomBound OnePoint.infty) Φ ≤ √(2 * Or / k) / a := by
    have hs : √((2 * Or / k) / (a : ℝ) ^ 2) = √(2 * Or / k) / a := by
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg a)]
    rw [← hs, ← abs_of_nonneg (dist_nonneg (x := (Z.zModGtSub h k a).ringHomBound OnePoint.infty) (y := Φ))]
    exact Real.abs_le_sqrt keyImpl
  have hfi : dist ((k : ℝ≥0)⁻¹ • (h.fiber (1, 0)).shiftByNegFirstMoment) (a • x) ≤ g.β / sc.T ^ 9 := D.cur.errInProof x hx
  have spanUniv_33 : |(h.fiber (1, 0)).firstMoment| ≤ k * g.β / sc.T ^ 100 := D.cur.mean (1, 0) (by simp)
  have hctr : dist u ((k : ℝ≥0)⁻¹ • (h.fiber (1, 0)).shiftByNegFirstMoment) = (k : ℝ)⁻¹ * |(h.fiber (1, 0)).firstMoment| := by
    rw [hu, RadialMetricAction.distIdentity, dist_comm, MatrixTranslateIsSymmPhaseCases.distIdentity_7]
    simp
  have hT0Impl : 0 < sc.T := by linarith
  have hPowLeT_3 : 0 < sc.T ^ 9 := pow_pos hT0Impl 9
  have hTBound_2 : sc.T ^ 9 ≤ sc.T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have tendstoAtTop_26 : dist u (a • x) ≤ 2 * g.β / sc.T ^ 9 := by
    have h1 := dist_triangle u ((k : ℝ≥0)⁻¹ • (h.fiber (1, 0)).shiftByNegFirstMoment) (a • x)
    have h2 : (k : ℝ)⁻¹ * |(h.fiber (1, 0)).firstMoment| ≤ g.β / sc.T ^ 9 := by
      calc (k : ℝ)⁻¹ * |(h.fiber (1, 0)).firstMoment| ≤ (k : ℝ)⁻¹ * (k * g.β / sc.T ^ 100) :=
            mul_le_mul_of_nonneg_left spanUniv_33 (inv_nonneg.2 hkInProof.le)
        _ = g.β / sc.T ^ 100 := by field_simp
        _ ≤ g.β / sc.T ^ 9 := div_le_div_of_nonneg_left hβ.le hPowLeT_3 hTBound_2
    rw [hctr] at h1
    have : 2 * g.β / sc.T ^ 9 = g.β / sc.T ^ 9 + g.β / sc.T ^ 9 := by ring
    linarith
  have hd2Impl : dist Φ (Z.resInProof x) ≤ D.curInProof := by
    have h1 : (a : ℝ) * dist Φ (Z.resInProof x) ≤ 2 * g.β / sc.T ^ 9 := by
      rw [← RadialMetricAction.distIdentity, hResIdentity_8, ← DepSubalgebraEndDegreeDepData.resIdentity]
      exact (DepSubalgebraEndDegreeDepData.distBound_9 Z _ _).trans tendstoAtTop_26
    have h2 : (a : ℝ) * dist Φ (Z.resInProof x) ≤ (a : ℝ) * (2 / sc.T ^ 9) := by
      refine h1.trans ?_
      rw [mul_div_assoc', mul_comm (a : ℝ) 2]
      exact div_le_div_of_nonneg_right (by rw [haR]; linarith) hPowLeT_3.le
    have h3 := le_of_mul_le_mul_left h2 (NNReal.coe_pos.2 ha)
    refine h3.trans (le_of_eq_of_le rfl ?_)
    unfold NeZeroAlgebraicNumbersCurData.curInProof
    have hz : sc.T ^ (-9 : ℤ) = (sc.T ^ 9)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz]
    have : 0 < (sc.T ^ 9)⁻¹ := inv_pos.2 hPowLeT_3
    rw [div_eq_mul_inv]
    linarith
  have hξ : D.submonoidEndRes = Z.zModGtSub h k a := rfl
  have hred : S.polynomialIdentity x = Z.resInProof x := rfl
  rw [hξ, hred, ← haR]
  calc dist ((Z.zModGtSub h k a).ringHomBound OnePoint.infty) (Z.resInProof x)
      ≤ dist ((Z.zModGtSub h k a).ringHomBound OnePoint.infty) Φ + dist Φ (Z.resInProof x) := dist_triangle _ _ _
    _ ≤ √(2 * Or / k) / a + D.curInProof := add_le_add hd1Impl hd2Impl
    _ = D.curInProof + √(2 * Or / k) / a := add_comm _ _

end ArtinLSeries.ResidueInvariance.SqrtDivDecEqTheory
