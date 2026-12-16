module
public import P.GaloisReductionEstimates.ResidueInvariance.CurToExt
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.DistLeToF
public import P.GaloisReductionEstimates.FiltrationReduction.SubmonoidEndHaveIPrime
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.RationalPointApproximation.BoxShearEstimates.PowBound
public import P.ResidueGeometry.UnipotentAveraging.DistBound

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.ResidueInvariance.AbsDistSubLeDecEqTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.ResidueInvariance

theorem powBoundInProof_393 {t a X N e ε k Or s : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hk : 0 < k) (hX : 0 ≤ X)
    (hN : 0 ≤ N) (hNoetherian : |N / k - a * X| ≤ ε) (he : e ≤ ε) (h1 : 3 * ε ≤ a * s) (h2 : 2 * ε ^ 2 ≤ a ^ 2 * s) :
    t * X ^ 2 - t * (X + 1) * s - t * Or / (k * a ^ 2) ≤ t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) := by
  set F := N / k with hF
  have hF0 : 0 ≤ F := div_nonneg hN hk.le
  obtain ⟨hl, hu⟩ := abs_le.mp hNoetherian
  have hAStrictBound_2 : 0 ≤ a * X := mul_nonneg ha.le hX
  have hsq : (a * X) ^ 2 - 3 * ε * (a * X) - 2 * ε ^ 2 ≤ F ^ 2 - ε * F := by
    nlinarith [mul_nonneg hAStrictBound_2 (by linarith : 0 ≤ F - a * X + ε), sq_nonneg (F - a * X - ε / 2), sq_nonneg ε]
  have heF : F ^ 2 - ε * F ≤ F ^ 2 - e * F := by nlinarith [mul_nonneg hF0 (sub_nonneg.mpr he)]
  have h3 : 3 * ε * (a * X) ≤ a * s * (a * X) := mul_le_mul_of_nonneg_right h1 hAStrictBound_2
  have hmainImpl : a ^ 2 * (X ^ 2 - (X + 1) * s) ≤ F ^ 2 - e * F := by nlinarith
  have heq : t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) = t * (F ^ 2 - e * F) / a ^ 2 - t * Or / (k * a ^ 2) := by
    rw [hF]; field_simp; ring
  have hleft : t * X ^ 2 - t * (X + 1) * s = t * (a ^ 2 * (X ^ 2 - (X + 1) * s)) / a ^ 2 := by
    field_simp
  rw [heq, hleft]
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmainImpl ht) (sq_nonneg a)
  linarith

theorem powBoundInProof_495 {β a T : ℝ} (hβ : 0 < β) (hABound_5 : β ≤ a) (hT : 100 ≤ T) :
    3 * (β / T ^ 9 + β / T ^ 100) ≤ a * T ^ (-8 : ℤ) ∧ 2 * (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ a ^ 2 * T ^ (-8 : ℤ) := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have ha : 0 < a := lt_of_lt_of_le hβ hABound_5
  rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  set u := (T ^ 8)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have h9Impl : β / T ^ 9 = β * u / T := by rw [hu]; field_simp
  have hLeIffValLeVal : β / T ^ 9 ≤ a * u / 100 := by
    rw [h9Impl, div_le_div_iff₀ hT0Impl (by norm_num)]
    have : β * 100 ≤ a * T := mul_le_mul hABound_5 hT (by norm_num) ha.le
    nlinarith
  have hmarkedImpl : β / T ^ 100 ≤ β / T ^ 9 :=
    div_le_div_of_nonneg_left hβ.le (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have hε0 : 0 ≤ β / T ^ 9 + β / T ^ 100 := by positivity
  have hε : β / T ^ 9 + β / T ^ 100 ≤ a * u / 50 := by linarith
  have hau : 0 ≤ a * u := by positivity
  refine ⟨by linarith, ?_⟩
  have hsq : (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ (a * u / 50) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have hIdealGtElim : u ^ 2 ≤ u := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hIdealGtElim (sq_nonneg a)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p} (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S)

theorem polynomialIdentityLeSubmonoidEnd_2 {Or : ℝ}
    (hOr : ∀ q, 2 * matrixInProof_92 sc g ≤ q → S.res.ValuationLamCondition D.cur.D.saturatedFiltration OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc (D.divisorsImage.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.divisorsImage.τ) (some (.inr ()), D.divisorsImage.τ))
      D.divisorsImage.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.divisorsImage.matrixInProof_19) :
    t * radius (S.polynomialIdentity x) ^ 2 - t * (radius (S.polynomialIdentity x) + 1) * sc.T ^ (-8 : ℤ) - t * Or / (D.cur.k * D.divisorsImage.matrixInProof_19 ^ 2) ≤
      submonoidEnd.isIntegralToSubring OnePoint.infty (t • S.polynomialIdentity x) D.submonoidEndRes := by
  have hβ : 0 < g.β := g.hValuePos
  have isCoprimeAlgebraMap_2 : 0 < D.divisorsImage.matrixInProof_19 := lt_of_lt_of_le hβ D.divisorsImage.hMatrixBound_3
  have ha₀ : ((D.divisorsImage.matrixInProof_19.toNNReal : ℝ≥0) : ℝ) = D.divisorsImage.matrixInProof_19 := Real.coe_toNNReal _ isCoprimeAlgebraMap_2.le
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hk1Impl : (1 : ℝ) < sc.T ^ 60 := one_lt_pow₀ (by linarith) (by norm_num)
  have hk : 2 ≤ D.cur.k := by
    rw [D.cur.hk]; exact Nat.lt_ceil.mpr (by exact_mod_cast hk1Impl)
  have hValueEqZero_15 : (0 : ℝ) < D.cur.k := by exact_mod_cast (by omega : 0 < D.cur.k)
  set idealIdentity : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with hgm
  have hdetImpl : idealIdentity.det = 1 := by simp [hgm, Matrix.det_fin_two]
  have hgx : idealIdentity.map p.1.ι = toZeroMatrix (OnePoint.infty : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hgm, toZeroMatrix]
  have hz : onePointMatrix (toF idealIdentity : Matrix (Fin 2) (Fin 2) L) = (-1, 0) := by
    simp [hgm, onePointMatrix, toF]
  have hoff : D.cur.D.subalgebraMvPolynomial (onePointMatrix (toF idealIdentity : Matrix (Fin 2) (Fin 2) L)) := by
    rw [hz]
    refine ⟨by simp, fun v => ?_⟩
    simp [BinaryForms.Data.natDegreeNeEval, D.cur.hg v, toF, matrixInProof_31]
  have hR : ∀ v, D.cur.D.R v ≤ D.divisorsImage.R₀ := fun v => (D.cur.hR v).le
  have hq1Impl : 2 * (D.divisorsImage.R₀ + 3) ≤ max (2 * (D.divisorsImage.R₀ + 3)) (2 * matrixInProof_92 sc g) := le_max_left _ _
  have hq2Impl : 2 * matrixInProof_92 sc g ≤ max (2 * (D.divisorsImage.R₀ + 3)) (2 * matrixInProof_92 sc g) := le_max_right _ _
  have htle : t ≤ D.divisorsImage.matrixInProof_19.toNNReal := by rw [← NNReal.coe_le_coe, ha₀]; exact ht
  have key := S.res.toFLeSubmonoidEnd (Φ := S.polynomialIdentity x) D.cur.D hk hR D.divisorsImage.matrixInProof_19.toNNReal hdetImpl hgx hoff hq1Impl
    (hOr _ hq2Impl) le_rfl htle
  have hf : D.cur.D.saturatedFiltration.fiber (onePointMatrix (toF idealIdentity : Matrix (Fin 2) (Fin 2) L)) = D.cur.D.saturatedFiltration.fiber (1, 0) := by
    rw [hz, show ((-1 : L), (0 : L)) = (-1 : L) • ((1 : L), (0 : L)) by simp,
      ZeroFreeHalfPlane.supportMonomialEq D.cur.D _ (by norm_num)]
  have hNeInProof : ((1 : L), (0 : L)) ≠ 0 := by simp
  have submoduleZMod_124 : radius (S.res.submonoidEndHaveIPrime D.cur.D.saturatedFiltration) = radius (D.cur.D.saturatedFiltration.fiber (1, 0)) := S.res.submonoidEndOnePointEq _ hNeInProof
  rw [hf, submoduleZMod_124, ha₀] at key
  have hinf := D.cur.errInProof x hx
  have spanUniv_33 := D.cur.mean (1, 0) hNeInProof
  have hCurIdentity : (((D.cur.k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (D.cur.k : ℝ)⁻¹ := by simp
  have hd1Impl : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.saturatedFiltration.fiber (1, 0)) ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.saturatedFiltration.fiber (1, 0)).shiftByNegFirstMoment) ≤
      g.β / sc.T ^ 100 := by
    rw [RadialMetricAction.distIdentity, hCurIdentity, dist_comm, ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases.distIdentity_7, inv_mul_le_iff₀ hValueEqZero_15]
    calc _ ≤ D.cur.k * g.β / sc.T ^ 100 := spanUniv_33
      _ = _ := by ring
  have hd : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.saturatedFiltration.fiber (1, 0)) (D.divisorsImage.matrixInProof_19.toNNReal • x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have := dist_triangle ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.saturatedFiltration.fiber (1, 0))
      ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.saturatedFiltration.fiber (1, 0)).shiftByNegFirstMoment) (D.divisorsImage.matrixInProof_19.toNNReal • x)
    linarith
  have he1 : dist (S.res.resInProof ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.saturatedFiltration.fiber (1, 0))) (D.divisorsImage.matrixInProof_19.toNNReal • S.polynomialIdentity x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have hs : D.divisorsImage.matrixInProof_19.toNNReal • S.polynomialIdentity x = S.res.resInProof (D.divisorsImage.matrixInProof_19.toNNReal • x) :=
      (S.res.resIdentity _ _).symm
    rw [hs]
    exact (S.res.distBound_9 _ _).trans hd
  have hx0 : radius x = radius (S.polynomialIdentity x) := (S.res.resIdentity_2 x).2.symm
  have hNoetherian : |radius (D.cur.D.saturatedFiltration.fiber (1, 0)) / D.cur.k - D.divisorsImage.matrixInProof_19 * radius (S.polynomialIdentity x)| ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have h0 := abs_dist_sub_le ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.saturatedFiltration.fiber (1, 0)) (D.divisorsImage.matrixInProof_19.toNNReal • x) 0
    have e1 : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.saturatedFiltration.fiber (1, 0)) 0 = radius (D.cur.D.saturatedFiltration.fiber (1, 0)) / D.cur.k := by
      change radius ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.saturatedFiltration.fiber (1, 0)) = _
      rw [RadialMetricAction.valuationIdentity_3, hCurIdentity]; ring
    have e2 : dist (D.divisorsImage.matrixInProof_19.toNNReal • x) 0 = D.divisorsImage.matrixInProof_19 * radius (S.polynomialIdentity x) := by
      change radius (D.divisorsImage.matrixInProof_19.toNNReal • x) = _
      rw [RadialMetricAction.valuationIdentity_3, ha₀, hx0]
    rw [e1, e2] at h0
    exact h0.trans hd
  obtain ⟨h1, h2⟩ := powBoundInProof_495 hβ D.divisorsImage.hMatrixBound_3 hT
  refine le_trans ?_ key
  exact powBoundInProof_393 t.2 isCoprimeAlgebraMap_2 hValueEqZero_15 (valueNonneg _) (valueNonneg _) hNoetherian he1 h1 h2

end ArtinLSeries.ResidueInvariance.AbsDistSubLeDecEqTheory
