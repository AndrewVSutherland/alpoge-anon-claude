module
public import P.GaloisReductionEstimates.ResidueInvariance.CurToExt
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.DistLeToF
public import P.RationalPointApproximation.TruncationBounds.DistLeMul
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.ResidueGeometry.UnipotentAveraging.DistBound

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.ResidueInvariance

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powBoundInProof_1683 {a s ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hs : a - ε ≤ s) :
    a ^ 2 - 3 * ε * a - ε ^ 2 / 4 ≤ s ^ 2 - ε * s := by
  by_cases h : a ≤ 3 * ε
  · nlinarith [sq_nonneg (s - ε / 2)]
  · push_neg at h
    have h1 : 0 ≤ s - ε / 2 - (a - 3 * ε / 2) := by linarith
    have h2 : 0 ≤ s - ε / 2 + (a - 3 * ε / 2) := by linarith
    nlinarith [mul_nonneg h1 h2]


theorem powIdentity_1212 (T : ℝ) (n : ℕ) : T ^ (-(n : ℤ)) = T⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem powBoundInProof_1239 {t a F K A e O T β : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hT : 100 ≤ T) (hβ : 0 < β)
    (hA : β ≤ A) (hK : T ^ 60 ≤ K) (he : e = β / T ^ 9 + β / T ^ 100) (hO : O = β ^ 2 * T ^ 40)
    (hFa : A * a - e ≤ F / K) :
    t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) ≤ t * (F ^ 2 / K - O - e * F) / (K * A ^ 2) := by
  have hLtOfLtOfLeIdentity : 0 < T := by linarith
  have hToRealEqENNReal : 0 < A := hβ.trans_le hA
  have hCoefficientNormEqMulPos : 0 < K := (pow_pos hLtOfLtOfLeIdentity 60).trans_le hK
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 hLtOfLtOfLeIdentity
  have hy1 : y ≤ 1 / 100 := by rw [hy, one_div]; exact inv_anti₀ (by norm_num) hT
  have hpowImpl : ∀ n : ℕ, T ^ n = (y ^ n)⁻¹ := fun n => by rw [hy, inv_pow, inv_inv]
  set s := F / (K * A) with hs_defImpl
  set ε := e / A with hPowIdentity_24
  have hε0 : 0 ≤ ε := by rw [hPowIdentity_24, he]; positivity
  have hs : a - ε ≤ s := by
    have : (A * a - e) / A ≤ F / K / A := div_le_div_of_nonneg_right hFa hToRealEqENNReal.le
    rw [sub_div, mul_div_cancel_left₀ _ hToRealEqENNReal.ne', div_div] at this
    exact this
  have hexpImpl : (F ^ 2 / K - O - e * F) / (K * A ^ 2) = s ^ 2 - ε * s - O / (K * A ^ 2) := by
    rw [hs_defImpl, hPowIdentity_24]; field_simp; ring
  have hq := powBoundInProof_1683 ha hε0 hs
  have hMem_21 : β / A ≤ 1 := (div_le_one hToRealEqENNReal).2 hA
  have hε : ε ≤ 2 * y ^ 9 := by
    have hmarkedImpl : y ^ 100 ≤ y ^ 9 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
    have : ε = β / A * (y ^ 9 + y ^ 100) := by
      rw [hPowIdentity_24, he, hpowImpl 9, hpowImpl 100]; field_simp
    rw [this]
    calc β / A * (y ^ 9 + y ^ 100) ≤ 1 * (y ^ 9 + y ^ 9) := by gcongr
      _ = 2 * y ^ 9 := by ring
  have hO' : O / (K * A ^ 2) ≤ y ^ 20 := by
    rw [hO, div_le_iff₀ (by positivity)]
    have h1 : β ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hβ.le hA 2
    have h3 : T ^ 40 = y ^ 20 * T ^ 60 := by
      rw [hy]; field_simp
    calc β ^ 2 * T ^ 40 = y ^ 20 * (β ^ 2 * T ^ 60) := by rw [h3]; ring
      _ ≤ y ^ 20 * (A ^ 2 * K) := by gcongr
      _ = y ^ 20 * (K * A ^ 2) := by ring
  have hfin : 3 * ε * a + ε ^ 2 / 4 + O / (K * A ^ 2) ≤ (a + 1) * T ^ (-8 : ℤ) := by
    have h8Impl : T ^ (-8 : ℤ) = y ^ 8 := by rw [hy]; exact_mod_cast powIdentity_1212 T 8
    rw [h8Impl]
    have hAlgebraMapEqMapPow : 0 < y ^ 8 := pow_pos hy0 8
    have e1 : 3 * ε * a ≤ 6 * y ^ 9 * a := mul_le_mul_of_nonneg_right (by linarith) ha
    have e2 : 6 * y ^ 9 ≤ y ^ 8 := by
      calc 6 * y ^ 9 = y ^ 8 * (6 * y) := by ring
        _ ≤ y ^ 8 * 1 := mul_le_mul_of_nonneg_left (by linarith) hAlgebraMapEqMapPow.le
        _ = y ^ 8 := mul_one _
    have e3Impl : ε ^ 2 / 4 ≤ y ^ 18 := by
      have : ε ^ 2 ≤ (2 * y ^ 9) ^ 2 := pow_le_pow_left₀ hε0 hε 2
      have h4 : (2 * y ^ 9) ^ 2 = 4 * y ^ 18 := by ring
      linarith
    have e4 : y ^ 18 ≤ y ^ 8 / 2 := by
      have : y ^ 18 = y ^ 8 * y ^ 10 := by ring
      have h10Impl : y ^ 10 ≤ 1 / 2 := by
        calc y ^ 10 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left h10Impl hAlgebraMapEqMapPow.le
      linarith
    have e5 : y ^ 20 ≤ y ^ 8 / 2 := by
      have : y ^ 20 = y ^ 8 * y ^ 12 := by ring
      have h12 : y ^ 12 ≤ 1 / 2 := by
        calc y ^ 12 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left h12 hAlgebraMapEqMapPow.le
      linarith
    have e6 : 6 * y ^ 9 * a ≤ y ^ 8 * a := mul_le_mul_of_nonneg_right e2 ha
    linarith
  rw [mul_div_assoc, hexpImpl]
  have : a ^ 2 - (a + 1) * T ^ (-8 : ℤ) ≤ s ^ 2 - ε * s - O / (K * A ^ 2) := by linarith
  calc t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) = t * (a ^ 2 - (a + 1) * T ^ (-8 : ℤ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this ht

namespace NeZeroAlgebraicNumbersCurData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p} (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S)

theorem powLeCur_4 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem curBound_3 : 2 ≤ D.cur.k := by
  have hT := sc.tEqLeSelfPowLe
  have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
    calc (2 : ℝ) ≤ 100 := by norm_num
      _ ≤ sc.T := hT
      _ = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
  exact_mod_cast h1.trans D.powLeCur_4

theorem matrixIdentity_1264 (u : 𝓞 L) (v : C) (huv : p.1.ι (D.divisorsImage.τ • u) = p.1.ι (D.divisorsImage.τ • D.ul v)) :
    (matrixInProof_31 (D.divisorsImage.τ • u)).map p.1.ι = toZeroMatrix (D.mvPolynomialEqAeval v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_31, toZeroMatrix, NeZeroAlgebraicNumbersCurData.mvPolynomialEqAeval, huv]

theorem toFInProof_11 (u : 𝓞 L) :
    onePointMatrix (toF (𝔽 := L) (matrixInProof_31 (D.divisorsImage.τ • u))) = ((((D.divisorsImage.τ • u : 𝓞 L)) : L), 1) := by
  simp [onePointMatrix, toF, matrixInProof_31]

theorem curToF_2 (u : 𝓞 L) (hu : ∀ v', D.divisorsImage.τ • u ≠ (D.cur.cN v' : 𝓞 L)) :
    D.cur.D.subalgebraMvPolynomial (onePointMatrix (toF (𝔽 := L) (matrixInProof_31 (D.divisorsImage.τ • u)))) := by
  rw [D.toFInProof_11 u]
  refine ⟨by simp, fun v' => ?_⟩
  simp only [BinaryForms.Data.natDegreeNeEval, D.cur.hg v', toF, matrixInProof_31]
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, map_one, map_neg, mul_one, one_mul]
  intro h
  apply hu v'
  apply NumberField.RingOfIntegers.ext
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h)


theorem distGeCur_2 (u : 𝓞 L) (hu : ∀ v', D.divisorsImage.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : MixedSampleSpace → 𝓞 L) (locInl : Loc V₀)
    (hpr : eventProbability (fun o => V₀ o ≠ D.divisorsImage.V none o + u * D.divisorsImage.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc D.divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (D.divisorsImage.U γ)) x) :
    dist (S.res.resInProof (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.saturatedFiltration.fiber (onePointMatrix (toF (𝔽 := L) (matrixInProof_31 (D.divisorsImage.τ • u))))))
      (D.divisorsImage.matrixInProof_19.toNNReal • S.polynomialIdentity x) ≤ g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
  rw [D.toFInProof_11 u]
  have hSLeUniv := D.cur.hLogLePow_3 u hu hh V₀ locInl hpr x hx
  have spanUniv_33 := D.cur.mean ((((D.divisorsImage.τ • u : 𝓞 L)) : L), 1) (by simp)
  have hkInProof : (0 : ℝ) < D.cur.k := by have := D.curBound_3; positivity
  have hred : D.divisorsImage.matrixInProof_19.toNNReal • S.polynomialIdentity x = S.res.resInProof (D.divisorsImage.matrixInProof_19.toNNReal • x) :=
    (S.res.resIdentity _ _).symm
  rw [hred]
  refine (S.res.distBound_9 _ _).trans ?_
  set f := D.cur.D.saturatedFiltration.fiber ((((D.divisorsImage.τ • u : 𝓞 L)) : L), 1)
  have hc : dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.shiftByNegFirstMoment) ≤ g.β / sc.T ^ 100 := by
    rw [RadialMetricAction.distIdentity, dist_comm, MatrixTranslateIsSymmPhaseCases.distIdentity_7, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ hkInProof]
    rw [mul_div_assoc] at spanUniv_33
    exact spanUniv_33
  calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.shiftByNegFirstMoment) +
        dist (((D.cur.k : ℝ≥0))⁻¹ • f.shiftByNegFirstMoment) (D.divisorsImage.matrixInProof_19.toNNReal • x) := dist_triangle _ _ _
    _ ≤ g.β / sc.T ^ 100 + g.β / sc.T ^ 9 := add_le_add hc hSLeUniv
    _ = _ := add_comm _ _

theorem dLePow_6 (v : C) {d : ℝ} (hd : 0 ≤ d)
    (h : d ^ 2 ≤ 2 * S.res.ValuationLamCondition D.cur.D.saturatedFiltration (D.mvPolynomialEqAeval v) (2 * (D.divisorsImage.R₀ + 3)) / D.cur.k) : d ≤ g.β / sc.T ^ 9 := by
  have hT := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hkInProof : (0 : ℝ) < D.cur.k := by have := D.curBound_3; positivity
  have hOr := D.ord v (2 * (D.divisorsImage.R₀ + 3))
  have hβ := g.hValuePos
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  refine h.trans ?_
  rw [div_pow, div_le_div_iff₀ hkInProof (by positivity)]
  have hk := D.powLeCur_4
  have hPowEqPowLePowRight_12 : 2 * sc.T ^ 58 ≤ sc.T ^ 60 := by
    have : sc.T ^ 60 = sc.T ^ 58 * sc.T ^ 2 := by ring
    rw [this]
    have : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    nlinarith [pow_pos hLtOfLtOfLeIdentity 58]
  have hO : S.res.ValuationLamCondition D.cur.D.saturatedFiltration (D.mvPolynomialEqAeval v) (2 * (D.divisorsImage.R₀ + 3)) ≤ g.β ^ 2 * sc.T ^ 40 := hOr
  calc 2 * S.res.ValuationLamCondition D.cur.D.saturatedFiltration (D.mvPolynomialEqAeval v) (2 * (D.divisorsImage.R₀ + 3)) * (sc.T ^ 9) ^ 2
      ≤ 2 * (g.β ^ 2 * sc.T ^ 40) * (sc.T ^ 9) ^ 2 := by gcongr
    _ = g.β ^ 2 * (2 * sc.T ^ 58) := by ring
    _ ≤ g.β ^ 2 * sc.T ^ 60 := by gcongr
    _ ≤ g.β ^ 2 * D.cur.k := by gcongr

variable {D}

theorem distBound_32 (u : 𝓞 L) (hu : ∀ v', D.divisorsImage.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.divisorsImage.τ • u) = p.1.ι (D.divisorsImage.τ • D.ul v)) (V₀ : MixedSampleSpace → 𝓞 L) (locInl : Loc V₀)
    (hpr : eventProbability (fun o => V₀ o ≠ D.divisorsImage.V none o + u * D.divisorsImage.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc D.divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (D.divisorsImage.U γ)) x) :
    dist (D.submonoidEndRes.ringHomBound (D.mvPolynomialEqAeval v)) (S.polynomialIdentity x) ≤ D.curInProof := by
  have hT := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hβ := g.hValuePos
  have isCoprimeAlgebraMap_2 : 0 < D.divisorsImage.matrixInProof_19 := hβ.trans_le D.divisorsImage.hMatrixBound_3
  have hg : (matrixInProof_31 (D.divisorsImage.τ • u)).det = 1 := by simp [matrixInProof_31, Matrix.det_fin_two]
  have hsq := S.res.distLeMul_25 D.cur.D D.curBound_3 (fun v' => (D.cur.hR v').le) hg
    (D.matrixIdentity_1264 u v huv) (D.curToF_2 u hu) (le_refl (2 * (D.divisorsImage.R₀ + 3)))
  have hd1Impl := D.dLePow_6 v dist_nonneg hsq
  have hd2Impl := D.distGeCur_2 u hu hh V₀ locInl hpr x hx
  have hptImpl : BinaryForms.homogeneousCoords (D.mvPolynomialEqAeval v) = onePointMatrix (toZeroMatrix (D.mvPolynomialEqAeval v)) := by simp [NeZeroAlgebraicNumbersCurData.mvPolynomialEqAeval, BinaryForms.homogeneousCoords, onePointMatrix, toZeroMatrix]
  set A₀ : ℝ≥0 := D.divisorsImage.matrixInProof_19.toNNReal
  have hA₀ : (A₀ : ℝ) = D.divisorsImage.matrixInProof_19 := Real.coe_toNNReal _ isCoprimeAlgebraMap_2.le
  have hCur_2 : A₀ ≠ 0 := by
    intro h; have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h; simp only [hA₀, NNReal.coe_zero] at this; linarith
  set subalgebraEnd_3 := S.res.resInProof_2 D.cur.D.saturatedFiltration (onePointMatrix (toZeroMatrix (D.mvPolynomialEqAeval v)))
  set Af := S.res.resInProof (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.saturatedFiltration.fiber (onePointMatrix (toF (𝔽 := L) (matrixInProof_31 (D.divisorsImage.τ • u)))))
  have e1 : D.submonoidEndRes.ringHomBound (D.mvPolynomialEqAeval v) = A₀⁻¹ • (((D.cur.k : ℝ≥0))⁻¹ • subalgebraEnd_3) := by
    rw [NeZeroAlgebraicNumbersCurData.submonoidEndRes, DepSubalgebraEndDegreeDepData.resIdentity_19, hptImpl, smul_smul, mul_inv, mul_comm]
  have e2 : S.polynomialIdentity x = A₀⁻¹ • (A₀ • S.polynomialIdentity x) := by
    rw [smul_smul, inv_mul_cancel₀ hCur_2, one_smul]
  rw [e1, e2, RadialMetricAction.distIdentity, NNReal.coe_inv, hA₀]
  have htriImpl : dist (((D.cur.k : ℝ≥0))⁻¹ • subalgebraEnd_3) (A₀ • S.polynomialIdentity x) ≤
      g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) := by
    calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • subalgebraEnd_3) Af + dist Af (A₀ • S.polynomialIdentity x) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_comm] at hd1Impl; linarith
  have hMem_21 : g.β / D.divisorsImage.matrixInProof_19 ≤ 1 := (div_le_one isCoprimeAlgebraMap_2).2 D.divisorsImage.hMatrixBound_3
  have hmarkedImpl : 1 / sc.T ^ 100 ≤ 1 / sc.T ^ 9 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h9Impl : (0 : ℝ) ≤ 1 / sc.T ^ 9 := by positivity
  calc D.divisorsImage.matrixInProof_19⁻¹ * dist (((D.cur.k : ℝ≥0))⁻¹ • subalgebraEnd_3) (A₀ • S.polynomialIdentity x)
      ≤ D.divisorsImage.matrixInProof_19⁻¹ * (g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100)) :=
        mul_le_mul_of_nonneg_left htriImpl (inv_nonneg.2 isCoprimeAlgebraMap_2.le)
    _ = g.β / D.divisorsImage.matrixInProof_19 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 100) := by field_simp; ring
    _ ≤ 1 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 9) := by gcongr
    _ ≤ D.curInProof := by
      rw [NeZeroAlgebraicNumbersCurData.curInProof, show (-9 : ℤ) = -((9 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
      linarith

theorem polynomialIdentityLeSubmonoidEnd (u : 𝓞 L) (hu : ∀ v', D.divisorsImage.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.divisorsImage.τ • u) = p.1.ι (D.divisorsImage.τ • D.ul v)) (V₀ : MixedSampleSpace → 𝓞 L) (locInl : Loc V₀)
    (hpr : eventProbability (fun o => V₀ o ≠ D.divisorsImage.V none o + u * D.divisorsImage.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc D.divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (D.divisorsImage.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.divisorsImage.matrixInProof_19) :
    t * radius (S.polynomialIdentity x) ^ 2 - t * (radius (S.polynomialIdentity x) + 1) * sc.T ^ (-8 : ℤ) ≤ submonoidEnd.isIntegralToSubring (D.mvPolynomialEqAeval v) (t • S.polynomialIdentity x) D.submonoidEndRes := by
  have hT := sc.tEqLeSelfPowLe
  have hβ := g.hValuePos
  have isCoprimeAlgebraMap_2 : 0 < D.divisorsImage.matrixInProof_19 := hβ.trans_le D.divisorsImage.hMatrixBound_3
  have hg : (matrixInProof_31 (D.divisorsImage.τ • u)).det = 1 := by simp [matrixInProof_31, Matrix.det_fin_two]
  have hA₀ : ((D.divisorsImage.matrixInProof_19.toNNReal : ℝ≥0) : ℝ) = D.divisorsImage.matrixInProof_19 := Real.coe_toNNReal _ isCoprimeAlgebraMap_2.le
  have ht' : t ≤ D.divisorsImage.matrixInProof_19.toNNReal := by
    rw [← NNReal.coe_le_coe, hA₀]; exact ht
  have hkInProof : (0 : ℝ) < D.cur.k := by have := D.curBound_3; positivity
  have he := D.distGeCur_2 u hu hh V₀ locInl hpr x hx
  have hcon := S.res.toFLeSubmonoidEnd D.cur.D D.curBound_3 (fun v' => (D.cur.hR v').le) D.divisorsImage.matrixInProof_19.toNNReal hg
    (D.matrixIdentity_1264 u v huv) (D.curToF_2 u hu) (le_refl (2 * (D.divisorsImage.R₀ + 3)))
    (D.ord v (2 * (D.divisorsImage.R₀ + 3))) he ht'
  refine le_trans ?_ hcon
  set f := D.cur.D.saturatedFiltration.fiber (onePointMatrix (toF (𝔽 := L) (matrixInProof_31 (D.divisorsImage.τ • u))))
  have rEqZero : onePointMatrix (toF (𝔽 := L) (matrixInProof_31 (D.divisorsImage.τ • u))) ≠ 0 := by
    rw [D.toFInProof_11 u]; simp
  have submoduleZMod_124 : radius (S.res.submonoidEndHaveIPrime D.cur.D.saturatedFiltration) = radius f := S.res.submonoidEndOnePointEq D.cur.D.saturatedFiltration rEqZero
  rw [submoduleZMod_124, hA₀]
  have hFa : D.divisorsImage.matrixInProof_19 * radius (S.polynomialIdentity x) - (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) ≤ radius f / D.cur.k := by
    have h1 := MatrixTranslateIsSymmPhaseCases.distBound_15 (D.divisorsImage.matrixInProof_19.toNNReal • S.polynomialIdentity x)
      (S.res.resInProof (((D.cur.k : ℝ≥0))⁻¹ • f))
    rw [RadialMetricAction.valuationIdentity_3, hA₀, (S.res.resIdentity_2 (((D.cur.k : ℝ≥0))⁻¹ • f)).2, RadialMetricAction.valuationIdentity_3, NNReal.coe_inv, NNReal.coe_natCast,
      dist_comm] at h1
    have h2 : (D.cur.k : ℝ)⁻¹ * radius f = radius f / D.cur.k := by rw [inv_mul_eq_div]
    linarith
  exact powBoundInProof_1239 t.2 (RadialMetricAction.valueNonneg _) hT hβ D.divisorsImage.hMatrixBound_3 D.powLeCur_4 rfl rfl hFa

end NeZeroAlgebraicNumbersCurData

end ArtinLSeries.ResidueInvariance
