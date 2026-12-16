module
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeErr
public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound9
public import P.BoxTileEstimates.ShearedBoxEstimates.ResIdentity
public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound10
public import P.BoxTileEstimates.ShearedBoxEstimates.PowLeLog
public import P.RationalPointApproximation.FamilyOperations.DistBound
public import P.BoxTileEstimates.ShearedBoxEstimates.RangeIoiEq
public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsLocSubmodule
public import P.BoxTileEstimates.ShearedBoxEstimates.LogLeCard
public import P.BoxTileEstimates.ShearedBoxEstimates.Std
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepConst

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

set_option maxHeartbeats 800000 in
theorem cardIffValuationIdentity (hS : NeZeroMeasurableConditionCondition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : MixedSampleSpace → Box N), IsUniformLocal Z →
    ∀ D : BinaryForms.Data w.A.M k, (∀ u, D.g u = zMod_9 (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, ValuationLamCondition ℓ D.saturatedFiltration v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨mvPolynomialBound, hC⟩ := boxGt_2 hS 1
  obtain ⟨countablePolynomial, hP⟩ := logBound_215 hS 1
  obtain ⟨spanBoundSubmodule, hI⟩ := logBound_197 hS 1
  obtain ⟨cF, hF⟩ := logBound_206 hS
  refine ⟨mvPolynomialBound + countablePolynomial + spanBoundSubmodule + cF + (cF + 2) + 300 * (100 * (countablePolynomial + spanBoundSubmodule + 1)) + 10, fun c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ _ e st
    m l L q₀ N Q _ _ H hsetImpl lo hi hsupp hHiLeMul hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hm hQ logInProof_151 hH logInProof_149 J k ν hν hk3 hkT realInProof_57 hWeierstrassP σ' hσ1 realInProof_65 hsuppInProof
    hΛ Z hZImpl D hCastSuccIdentity hRMembership hDz ℓ q => ?_⟩
  classical
  obtain ⟨hTBound_2, hBaseIdentity_4, hY0Impl, hTBound_3, hn, hMulEqBy_23⟩ := CardPiLeLogIffExpLeTheory.lamBound_14 (by omega) hR hσ1 logInProof_149 logInProof_151 hΛ
  have hPowEqHc_3 : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ hBaseIdentity_4 hc') hG
  have hHcIdentity : ∀ c' : ℕ, c' ≤ c → PrimePrimeLogPosTilesData c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    CardPiLeLogIffExpLeTheory.coefficientNormLeTrans_2 hc' hTBound_2 hBaseIdentity_4 hY0Impl hsetImpl
  have isLtInProof_6 : ∀ c' : ℕ, c' ≤ c → ParWidthFactorialBoundTestData c' sc g := fun c' hc' => ParWidthFactorialBoundTestData.mono hc' hR
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBound_2
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) hk3)
  have hPowEqBy_276 : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hEquivMapDomain (by norm_num)
  have hLoNonneg_2 : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans hEquivMapDomain realInProof_65)
  have hHiNonneg : 0 ≤ hi := le_trans hLoNonneg_2.le hlh
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have expInProof_149 : (1 : ℝ) ≤ H := hsetImpl.oneBound_4
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((100 * (countablePolynomial + spanBoundSubmodule + 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, Φ = Θ ^ (cF + 2) := ⟨_, rfl⟩
  have hPowEqPowLePowRight_129 : Θ ^ 2 ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hAlgebraMapIdentity_53 : Θ ^ cF ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hValueNonneg_112 : (0 : ℝ) ≤ Θ ^ cF := pow_nonneg hFrameIdentity_4 _
  have hKP : 16 * (countablePolynomial : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg spanBoundSubmodule : (0 : ℝ) ≤ spanBoundSubmodule)]
  have hKI : 16 * (spanBoundSubmodule : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg countablePolynomial : (0 : ℝ) ≤ countablePolynomial)]
  have hCastNonnegIdentity_43 : (100 : ℝ) ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg countablePolynomial : (0 : ℝ) ≤ countablePolynomial),
    (Nat.cast_nonneg spanBoundSubmodule : (0 : ℝ) ≤ spanBoundSubmodule)]
  have hstdImpl : A2NegLeTheory.Std k σ' lo hi (Fintype.card σ) Θ sc.T (√(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) Φ K :=
    ⟨hk1Impl, hEquivMapDomain, hPowEqBy_276, hM1, hTBound_3, hTBound_2, hPowEqPowLePowRight_129, hLoNonneg_2, hlh, hsuppInProof, Real.sqrt_nonneg _, hCastNonnegIdentity_43⟩
  obtain ⟨err, errGam⟩ : ∃ err : ℝ, err = K * Φ * Fintype.card σ *
      A2NegLeTheory.colIdentity k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := ⟨_, rfl⟩
  have hColIdentityNonneg := A2NegLeTheory.colIdentityNonneg hstdImpl
  have hUnfoldIdentity_2 : 0 ≤ err := by
    rw [errGam]; exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hColIdentityNonneg
  obtain ⟨hS0, hSn⟩ := cardNonneg_5 sc.n st hLoNonneg_2 hsupp hHiLeMul hsetImpl.le_one
  have hTautoIdentity_2 : rangeIoi_4 sc.n st ≤ Fintype.card σ * Θ :=
    le_trans hSn (mul_le_mul_of_nonneg_left hn (by linarith))
  have hCardEqBy_164 : -(Fintype.card σ * Θ * hi) ≤ rangeIoi_10 e sc.n st := by
    have h1 := cardBound_115 e sc.n st hLoNonneg_2 hHiNonneg hsupp hsetImpl.le_one
    have h2 : (Fintype.card σ : ℝ) * sc.n * hi ≤ Fintype.card σ * Θ * hi :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by linarith)) hHiNonneg
    linarith
  obtain ⟨hErr_10, hSubNePolynomial, hLogBound_61⟩ := rangeIoiEqAdd e sc.n st
  have he₀ : (0 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := by positivity
  have hPowEqLeAddOfNonnegRight_2 : (2 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := le_add_of_nonneg_right (by positivity)
  have hErr_3 : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ^ 2 ≤ rangeIoi_4 sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC mvPolynomialBound le_rfl w sc g (isLtInProof_6 mvPolynomialBound (by omega)) (hPowEqHc_3 mvPolynomialBound (by omega)) e st m l L q₀ N Q H
      (hHcIdentity mvPolynomialBound (by omega)) J u hu).2.1 Z hZImpl
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  obtain ⟨B₀, hB₀⟩ := existsLocSubmodule hZImpl
  have htop : B₀.top w.A.toGaussianGeometry = entropyFiltration w.A.toGaussianGeometry Z := hB₀.top
  have idealAbsNorm_17 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have h1 := hsetImpl.hLe_4 α
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
    have inlInr : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    exact Real.log_le_log inlInr (le_trans (le_mul_of_one_le_right inlInr.le h2) h1)
  have hlc : Real.log (Fintype.card (BoxShearEstimates.Box N)) ≤ Fintype.card σ * Θ :=
    CardPiLeLogIffExpLeTheory.logLeCard_2 N fun α => (idealAbsNorm_17 α).trans (hQ α)
  have hLogEqBy_218 : Real.log (Fintype.card (BoxShearEstimates.Box N)) ≤ sc.T ^ 2 := by
    have h1 := CardPiLeLogIffExpLeTheory.logLeCard_2 (Θ := sc.T / 100) N fun α => (idealAbsNorm_17 α).trans (hsetImpl.hLogBound_3 α)
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T :=
      le_trans hsetImpl.card_le (by
        calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
          _ = sc.T := Real.rpow_one _)
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ sc.T / 100)
    linarith [sq_nonneg sc.T]
  have hTopEqBy_9 : radius (B₀.top w.A.toGaussianGeometry) ^ 2 ≤ Real.log (Fintype.card (BoxShearEstimates.Box N)) := by
    have h := powLeLog_24 w B₀ Z hB₀ hZImpl id
    rw [htop]; exact h
  have hCardEqBy_156 : radius (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ^ 2 ≤ Fintype.card σ * Θ := by
    rw [topIdentity_32]; exact hTopEqBy_9.trans hlc
  have hSubmoduleZModIdentity_28 : radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)) ^ 2 ≤ Fintype.card σ * Θ :=
    (powLeLog_24 w B₀ Z hB₀ hZImpl (fun b x => b (elimInr_18 e x))).trans hlc
  have hSubmoduleZModIdentity_26 : ∀ v : ℤ, radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z)) ^ 2 ≤ Fintype.card σ * Θ := fun v =>
    (powLeLog_24 w B₀ Z hB₀ hZImpl (fun b π => e.mvPolynomialDvdAeval v b (e.up π))).trans hlc
  obtain ⟨R₁, hR₁⟩ := distBound_102 w (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z))
  obtain ⟨R₂, hR₂⟩ := distBound_102 w (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e ((0 : ℕ) : ℤ) Z))
  obtain ⟨R₃, hMonoIdentity_6⟩ := distBound_102 w (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e ((1 : ℕ) : ℤ) Z))
  obtain ⟨R, hSubmoduleConditionEqMaxSubmodule⟩ : ∃ R : ℕ, R = R₁ + R₂ + R₃ := ⟨_, rfl⟩
  have distInProof_13 : dist (BinaryForms.roundedTruncation R (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)))
      (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)) ≤ 2 := by
    rw [dist_comm]; exact hR₁ R (by omega)
  have hxd : ∀ v : Fin 2, dist (BinaryForms.roundedTruncation R (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e ((v : ℕ) : ℤ) Z)) ≤ 2 := by
    intro v
    rw [dist_comm]
    fin_cases v
    · exact hR₂ R (by omega)
    · exact hMonoIdentity_6 R (by omega)
  have hOnePointDistinct : (BinaryForms.toZeroMatrix (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [BinaryForms.toZeroMatrix, Matrix.det_fin_two]
  have hSupportMonomialDistinct : ∀ u, D.g u 0 0 * BinaryForms.toZeroMatrix (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g u 0 1 * BinaryForms.toZeroMatrix (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro u; rw [hCastSuccIdentity u]; simp [BinaryForms.toZeroMatrix, zMod_9]
  obtain ⟨supportMonomialData_12, hgi, hzi, hCastSuccIdentity_2, lastInProof_9, lastInProof_7, lastInProof_8⟩ := castSuccEqLast D (BinaryForms.toZeroMatrix OnePoint.infty) hOnePointDistinct hSupportMonomialDistinct
    (BinaryForms.roundedTruncation R (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z))) R (BinaryForms.rangeStepIdentity R _)
  have fIdentity : ∀ v : Fin 2, ∃ D' : BinaryForms.Data w.A.M (k + 1), (∀ u : Fin k, D'.g u.castSucc = D.g u) ∧
      (∀ u : Fin k, D'.z u.castSucc = D.z u) ∧ (∀ u : Fin k, D'.R u.castSucc = D.R u) ∧
      D'.g (Fin.last k) = zMod_9 ((v : ℕ) : ℤ) ∧
      D'.z (Fin.last k) = BinaryForms.roundedTruncation R (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e ((v : ℕ) : ℤ) Z)) ∧
      D'.R (Fin.last k) = R := by
    intro v
    refine castSuccEqLast D (zMod_9 ((v : ℕ) : ℤ)) (by simp [zMod_9, Matrix.det_fin_two]) ?_ _ R (BinaryForms.rangeStepIdentity R _)
    intro u
    rw [hCastSuccIdentity u]
    have h0 := (hWeierstrassP u).1
    have h1 := (hWeierstrassP u).2
    fin_cases v <;> simp [zMod_9] <;> first | exact_mod_cast h0 | exact_mod_cast h1 |
      (intro h; exact h0 (by exact_mod_cast h.symm)) | (intro h; exact h1 (by exact_mod_cast h.symm))
  choose Dv hgvImpl hzvImpl hValueEqZero_16 hgl hzlImpl lastInProof_6 using fIdentity
  have hPowBound_94 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have hz : ∀ u, (k : ℝ) ^ 2 * radius (D.z u) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * rangeIoi_4 sc.n st) + err := by
    intro u
    have hcnImpl := hErr_3 (ν u) (realInProof_57 u)
    have hnz : radius (D.z u) ≤ (σ' : ℝ) * radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) +
        (2 + (σ' : ℝ) / sc.T ^ 2) := by
      have h1 := CardPiLeLogIffExpLeTheory.distBound_74 w (D.z u) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z)
      rw [valuationIdentity_3] at h1
      linarith [hDz u]
    rw [errGam]
    exact A2NegLeTheory.powLeColIdentity_2 hstdImpl hS0 hTautoIdentity_2 (valueNonneg _) hcnImpl (valueNonneg _) hnz
  have hupImpl := hF cF le_rfl w sc g (isLtInProof_6 cF (by omega)) (hPowEqHc_3 cF (by omega)) e st m l L q₀ N Q H (hHcIdentity cF (by omega))
    lo hi hsupp hHiLeMul hlh Θ hm hQ logInProof_151 logInProof_149 J ν hν hk3 hkT realInProof_57 (fun u => (hWeierstrassP u).1) σ' hσ1 realInProof_65 hsuppInProof
    (hMulEqBy_23 cF (by omega)) Z hZImpl D hCastSuccIdentity hRMembership hDz (0, 1) hPowBound_94
  have hh : radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * rangeIoi_4 sc.n st) -
      2 * k * ((σ' : ℝ) * rangeIoi_10 e sc.n st) + err := by
    rw [errGam]; exact A2NegLeTheory.fLeColIdentity hstdImpl hValueNonneg_112 hAlgebraMapIdentity_53 hupImpl
  have hδ : 2 * radius (D.saturatedFiltration.fiber (0, 1)) ≤ err := by
    rw [errGam]; exact A2NegLeTheory.mulLeColIdentity_2 hstdImpl hS0 hTautoIdentity_2 hCardEqBy_164 hValueNonneg_112 hAlgebraMapIdentity_53 (valueNonneg _) hupImpl
  have hinf : (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * rangeIoi_4 sc.n st) + 2 * k * hi * ((σ' : ℝ) * rangeIoiInr_2 e sc.n st) - err ≤
      radius (supportMonomialData_12.saturatedFiltration.fiber (0, 1)) ^ 2 := by
    have hLeRflIdentity_58 := hI spanBoundSubmodule le_rfl w sc g (isLtInProof_6 spanBoundSubmodule (by omega)) (hPowEqHc_3 spanBoundSubmodule (by omega)) e st m l L q₀ N Q H
      (hHcIdentity spanBoundSubmodule (by omega)) lo hi hsupp hHiLeMul hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hm hQ J ν hν hk3 hkT realInProof_57 σ' hσ1 realInProof_65 hsuppInProof
      (hMulEqBy_23 spanBoundSubmodule (by omega)) Z hZImpl (2 + (σ' : ℝ) / sc.T ^ 2) he₀ 0 (by simp; linarith) (fun u h => (hWeierstrassP u).1 h.symm)
      supportMonomialData_12 (fun u => (hgi u).trans (hCastSuccIdentity u)) (fun u => by rw [hzi u]; exact hDz u) lastInProof_9
      (by rw [lastInProof_7]; exact distInProof_13.trans hPowEqLeAddOfNonnegRight_2)
    rw [pow_one, Int.cast_zero] at hLeRflIdentity_58
    have hnfImpl := CardPiLeLogIffExpLeTheory.matrixLePow_26 w (supportMonomialData_12.saturatedFiltration.fiber (0, 1))
      ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) 0 N).Y Z) (a := k * σ') (by positivity)
    have valuationInProof_86 := A2NegLeTheory.mvPolynomialLePow_8 hstdImpl spanBoundSubmodule (Nat.cast_nonneg _) hKI (hErr_3 0 (by simp; linarith)) hnfImpl hLeRflIdentity_58
    rw [errGam]; linarith
  have hkeyImpl : ∀ v s : ℤ, (v = 0 ∨ v = 1) → (s = 0 ∨ s = 1) → s ≠ v → ∀ hSupportMonomialData_3 : BinaryForms.Data w.A.M (k + 1),
      (∀ u : Fin k, hSupportMonomialData_3.g u.castSucc = D.g u) → (∀ u : Fin k, hSupportMonomialData_3.z u.castSucc = D.z u) →
      hSupportMonomialData_3.g (Fin.last k) = zMod_9 v →
      dist (hSupportMonomialData_3.z (Fin.last k)) (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z)) ≤ 2 →
      (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * rangeIoi_4 sc.n st) - 2 * k * ((σ' : ℝ) * rangeIoi_10 e sc.n st) +
        2 * k * lo * ((σ' : ℝ) * rangeIoi_13 e sc.n st) - err ≤ radius (hSupportMonomialData_3.saturatedFiltration.fiber (0, 1)) ^ 2 := by
    intro v s errInProof_18 hSubNeSubNeZero hsvImpl hSupportMonomialData_3 hgcImpl hzcImpl hLastEqSupportMonomial hValuationIdentity_34
    have zMod_271 : ∀ u, s ≠ ν u := fun u h => by
      rcases hSubNeSubNeZero with h0 | h0
      · exact (hWeierstrassP u).1 (h.symm.trans h0)
      · exact (hWeierstrassP u).2 (h.symm.trans h0)
    have hVDistinct : ∀ u, ν u ≠ v := fun u h => by
      rcases errInProof_18 with h0 | h0
      · exact (hWeierstrassP u).1 (h.trans h0)
      · exact (hWeierstrassP u).2 (h.trans h0)
    have realInProof_43 : (|s| : ℝ) ≤ H := by
      rcases hSubNeSubNeZero with h0 | h0 <;> subst h0 <;> simp <;> linarith
    have hCardEqBy_76 := hP countablePolynomial le_rfl w sc g (isLtInProof_6 countablePolynomial (by omega)) (hPowEqHc_3 countablePolynomial (by omega)) e st m l L q₀ N Q H
      (hHcIdentity countablePolynomial (by omega)) lo hi hsupp hHiLeMul hlh CoprimeSupportSupMatrixToEData hMulIdentity_10 hMatrixBound Θ hm hQ J ν hν hk3 hkT realInProof_57 σ' hσ1 realInProof_65 hsuppInProof
      (hMulEqBy_23 countablePolynomial (by omega)) Z hZImpl (2 + (σ' : ℝ) / sc.T ^ 2) he₀ s realInProof_43 zMod_271 v errInProof_18 hVDistinct hsvImpl hSupportMonomialData_3
      (fun u => (hgcImpl u).trans (hCastSuccIdentity u)) (fun u => by rw [hzcImpl u]; exact hDz u) hLastEqSupportMonomial (hValuationIdentity_34.trans hPowEqLeAddOfNonnegRight_2)
    rw [pow_one] at hCardEqBy_76
    have hnfImpl := CardPiLeLogIffExpLeTheory.matrixLePow_26 w (hSupportMonomialData_3.saturatedFiltration.fiber ((s : ℚ), 1))
      ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s N).Y Z) (a := k * σ') (by positivity)
    have valuationInProof_86 := A2NegLeTheory.mvPolynomialLePow_8 hstdImpl countablePolynomial (Nat.cast_nonneg _) hKP (hErr_3 s realInProof_43) hnfImpl
      (mvPolynomialInProof_4 := -rangeIoi_10 e sc.n st + lo * rangeIoi_13 e sc.n st) (by linarith)
    have hps : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have hfeq : radius (hSupportMonomialData_3.saturatedFiltration.fiber ((s : ℚ), 1)) = radius (hSupportMonomialData_3.saturatedFiltration.fiber (0, 1)) := by
      rw [hSupportMonomialData_3.saturatedFiltration.oneMulSqrtSqEq hps, hSupportMonomialData_3.saturatedFiltration.oneMulSqrtSqEq hPowBound_94]
    rw [← hfeq, errGam]; linarith
  have hvImpl : ∀ v : Fin 2, (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * rangeIoi_4 sc.n st) - 2 * k * ((σ' : ℝ) * rangeIoi_10 e sc.n st) +
      2 * k * lo * ((σ' : ℝ) * rangeIoi_13 e sc.n st) - err ≤ radius ((Dv v).saturatedFiltration.fiber (0, 1)) ^ 2 := by
    intro v
    fin_cases v
    · exact hkeyImpl _ 1 (Or.inl rfl) (Or.inr rfl) (by decide) (Dv 0) (hgvImpl 0) (hzvImpl 0) (hgl 0)
        (by rw [hzlImpl 0]; exact hxd 0)
    · exact hkeyImpl _ 0 (Or.inr rfl) (Or.inl rfl) (by decide) (Dv 1) (hgvImpl 1) (hzvImpl 1) (hgl 1)
        (by rw [hzlImpl 1]; exact hxd 1)
  have hRangeIoi : ∀ u : Fin k, -((σ' : ℝ) * ((∑ α, rangeIoi_2 sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * radius (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ≤ conePairing (D.z u) (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
    intro u
    have hc3 := (hC mvPolynomialBound le_rfl w sc g (isLtInProof_6 mvPolynomialBound (by omega)) (hPowEqHc_3 mvPolynomialBound (by omega)) e st m l L q₀ N Q H
      (hHcIdentity mvPolynomialBound (by omega)) J (ν u) (realInProof_57 u)).2.2.1 Z hZImpl B₀ hB₀ (hTopEqBy_9.trans hLogEqBy_218)
    rw [pow_one] at hc3
    have h1 := matrixLeDist_2 (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (D.z u)
      (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z)
    have h2 := (abs_le.1 h1).1
    have e1 : conePairing (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (D.z u) = conePairing (D.z u) (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := matrixIdentity _ _
    have e2 : conePairing (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) =
        (σ' : ℝ) * conePairing ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
      rw [matrixIdentity_2, matrixIdentity]
    have h3 := mul_le_mul_of_nonneg_left (hDz u) (valueNonneg (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry))
    have h4 := mul_le_mul_of_nonneg_left hc3 (by positivity : (0 : ℝ) ≤ σ')
    linarith
  have hsum : (k : ℝ) * (-((σ' : ℝ) * ((∑ α, rangeIoi_2 sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * radius (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)) ≤ ∑ u, conePairing (D.z u) (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
    calc (k : ℝ) * (-((σ' : ℝ) * ((∑ α, rangeIoi_2 sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * radius (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)) =
        ∑ _u : Fin k, (-((σ' : ℝ) * ((∑ α, rangeIoi_2 sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * radius (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ u, conePairing (D.z u) (B₀.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := Finset.sum_le_sum fun u _ => hRangeIoi u
  have hb := A2NegLeTheory.matrixLeMul_9 hstdImpl hLogBound_61 (by linarith) (valueNonneg _) hCardEqBy_156 hsum
  have hny : radius (BinaryForms.roundedTruncation R (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z))) ≤
      hi * radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)) + 2 := by
    have h1 := CardPiLeLogIffExpLeTheory.distBound_74 w (BinaryForms.roundedTruncation R (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)))
      (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z))
    rw [valuationIdentity_3, Real.coe_toNNReal _ hHiNonneg] at h1
    linarith
  have hynImpl := A2NegLeTheory.powLeColIdentity hstdImpl (valueNonneg _) hny (valueNonneg _) hSubmoduleZModIdentity_28
  have hxn : ∀ v : Fin 2, radius (BinaryForms.roundedTruncation R (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e ((v : ℕ) : ℤ) Z))) ^ 2 ≤
      err := by
    intro v
    have h1 := CardPiLeLogIffExpLeTheory.distBound_74 w (BinaryForms.roundedTruncation R (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e ((v : ℕ) : ℤ) Z))
    rw [valuationIdentity_3, Real.coe_toNNReal _ hLoNonneg_2.le] at h1
    have h2 := mul_le_mul_of_nonneg_right hlh (valueNonneg (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e ((v : ℕ) : ℤ) Z)))
    rw [errGam]
    exact A2NegLeTheory.powLeColIdentity hstdImpl (valueNonneg _) (by linarith [hxd v]) (valueNonneg _) (hSubmoduleZModIdentity_26 _)
  have hMulIdentity_83 : ∀ v : Fin 2, w.A.reduceFiltration ℓ (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)) ⊞₂
      w.A.reduceFiltration ℓ (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e ((v : ℕ) : ℤ) Z)) = w.A.reduceFiltration ℓ (B₀.top w.A.toGaussianGeometry) := by
    intro v; rw [htop]; exact resIdentity_33 e ℓ ((v : ℕ) : ℤ) Z hZImpl
  have infinitePlaceInProof_41 : ((hi.toNNReal / lo.toNNReal : ℝ≥0) : ℝ) ≤ 19 / 10 := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hHiNonneg, Real.coe_toNNReal _ hLoNonneg_2.le, div_le_iff₀ hLoNonneg_2]; linarith
  have hiN : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiNonneg
  have hSubringMembershipIdentity : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg_2.le
  have key := zModLeErr ℓ (by omega) D supportMonomialData_12 Dv hgi hzi hCastSuccIdentity_2 hgvImpl hzvImpl hValueEqZero_16 (Real.toNNReal_pos.mpr hLoNonneg_2)
    (Real.toNNReal_le_toNNReal hlh) (by simpa using infinitePlaceInProof_41) (fun v : Fin 2 => entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e ((v : ℕ) : ℤ) Z))
    (resEqZero_2 w ℓ B₀) hMulIdentity_83 (le_max_right q (2 * R))
    (fun v : Fin 2 => BinaryForms.roundedTruncation R (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e ((v : ℕ) : ℤ) Z)))
    (BinaryForms.rangeStepIdentity R _) (fun v => BinaryForms.rangeStepIdentity R _) lastInProof_9 lastInProof_7 lastInProof_8 hgl hzlImpl lastInProof_6 distInProof_13 hxd hUnfoldIdentity_2 hz hh
    (by rw [hiN]; exact hinf) (by intro v; rw [hSubringMembershipIdentity]; exact hvImpl v) (by rw [hiN, errGam]; linarith)
    (by rw [errGam]; exact hynImpl) hxn (by linarith)
  have hcc : cF + 2 + 300 * (100 * (countablePolynomial + spanBoundSubmodule + 1)) ≤ c := by linarith
  have habs := CardPiLeLogIffExpLeTheory.powBoundInProof_383 (K := 300 * (100 * (countablePolynomial + spanBoundSubmodule + 1))) (a := cF + 2) (c := c) hcc hTBound_3
  push_cast at habs hK
  have hbrImpl : A2NegLeTheory.colIdentity k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) =
      k * hi * σ' * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
        k ^ 2 * (σ' : ℝ) ^ 2 / sc.T := rfl
  have hMb : 0 ≤ (Fintype.card σ : ℝ) * A2NegLeTheory.colIdentity k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := mul_nonneg (by linarith) hColIdentityNonneg
  have hfin : 300 * err ≤ Θ ^ c * Fintype.card σ * A2NegLeTheory.colIdentity k σ' hi (Fintype.card σ) sc.T
      (√(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [errGam, hK, hΦ]
    have := mul_le_mul_of_nonneg_right habs hMb
    linarith
  rw [← hbrImpl]
  calc ∑ v : ZMod ℓ, ValuationLamCondition ℓ D.saturatedFiltration v q ≤ ∑ v : ZMod ℓ, ValuationLamCondition ℓ D.saturatedFiltration v (max q (2 * R)) :=
        Finset.sum_le_sum fun v _ => monotoneGt ℓ D.saturatedFiltration v (le_max_left _ _)
    _ ≤ 300 * err := key
    _ ≤ _ := hfin

end ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory
