module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.GamPrimitiveElementConstant5
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityLeSubalgebra2
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DistLeSum
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.MemSuppDivLeSelfTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem subLeDist_35 {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData h c p) (y y' : h.W.M.F) {n : S.X}
    (hn : S.integralIdentity n = 0) : |S.b y n - S.b y' n| ≤ dist y y' * dist n L2Point.o := by
  have hENNRealGt : ArithmeticProofFramework.totalRank (h.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass
  have key := (S.surjectiveIffValuation.integralIdentityIdentity y y').2.2.2.2 n L2Point.o hn S.surjectiveIffValuation.integralIdentityEqZero
  rw [S.surjectiveIffValuation.valueEqZero_16, S.surjectiveIffValuation.valueEqZero_16, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (ArithmeticProofFramework.L2Filtration.distBound_2 hENNRealGt y y') dist_nonneg)

theorem distBound_278 {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData h c p) (y : h.W.M.F) :
    dist (S.isUnitIffEval y) L2Point.o ≤ radius y := by
  have hENNRealGt : ArithmeticProofFramework.totalRank (h.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass
  exact le_trans (le_of_eq (S.surjectiveIffValuation.distIdentity_5 y)) (ArithmeticProofFramework.L2Filtration.rBound_2 hENNRealGt y)

theorem powBoundInProof_1379 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ (120 : ℕ) ≤ x ^ (4 * (a + 30)) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)

theorem logBound_549 {x : ℝ} (hx : 16 ≤ x) :
    ⌈x⌉₊ ≤ ⌈x * Real.log x ^ 2⌉₊ ∧ ((⌈x * Real.log x ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hl1Impl : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x)
    rwa [Real.log_exp] at h
  have hLogLeLx : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hsq : 1 ≤ Real.log x ^ 2 := by nlinarith
  have hSqrtEqSqrtNonneg : Real.log x ^ 2 ≤ x ^ 2 := by nlinarith
  refine ⟨Nat.ceil_mono (by nlinarith), ?_⟩
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ x * Real.log x ^ 2)
  have hx3 : x * Real.log x ^ 2 ≤ x ^ 3 := by nlinarith
  have h1 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  linarith

theorem mulLePow_117 {x I d r s : ℝ} (hx : 16 ≤ x) (hI : 0 ≤ I) (hr0 : 0 ≤ r) (hs : 0 ≤ s)
    (hd2Impl : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hr : r ≤ s * Real.sqrt I * x ^ 2) :
    d * r ≤ I * s * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have hu : x ^ (-25 : ℝ) = (x ^ (-(25 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h0 : 0 ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by positivity
  have hdle : d ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hI, ← hu]; exact hd2Impl
    nlinarith
  have hkeyImpl : x ^ (-(25 : ℝ) / 2) * x ^ 2 ≤ x ^ (-8 : ℝ) / 8 := by
    have h2 : x ^ 2 = x ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    have hgeImpl : 16 ≤ x ^ ((5 : ℝ) / 2) := by
      calc (16 : ℝ) ≤ x := hx
        _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ ((5 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hMulLeMulOfNonnegRightIdentity_5 : x ^ (-(25 : ℝ) / 2) * x ^ (2 : ℝ) = x ^ (-8 : ℝ) * (x ^ ((5 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; norm_num
    have hinv : (x ^ ((5 : ℝ) / 2))⁻¹ ≤ 1 / 8 := by
      rw [inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) hgeImpl).trans (by norm_num)
    have h8Impl : 0 ≤ x ^ (-8 : ℝ) := by positivity
    rw [h2, hMulLeMulOfNonnegRightIdentity_5]
    nlinarith
  have hsIImpl : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hI
  calc d * r ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) * (s * Real.sqrt I * x ^ 2) :=
        mul_le_mul hdle hr hr0 h0
    _ = (Real.sqrt I * Real.sqrt I) * s * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by ring
    _ = (I * s) * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by rw [hsIImpl]
    _ ≤ (I * s) * (x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left hkeyImpl (by positivity)
    _ = I * s * x ^ (-8 : ℝ) / 8 := by ring

theorem powLeMvPolynomial {x Z q₀ P I mvPolynomialInProof_5 h β : ℝ} (hx : 16 ≤ x) (hZImpl : x ^ (120 : ℕ) ≤ Z) (hq₀ : 1 ≤ q₀)
    (hP : P ≤ q₀ ^ 2) (hP0 : 0 < P) (hI : 1 ≤ I) (hmqImpl : 1 ≤ mvPolynomialInProof_5) (hh : 0 < h) (hβ : β = h * x / q₀ ^ 3) :
    β * Z * (Z ^ 2)⁻¹ ≤ I * (mvPolynomialInProof_5 * (h * x) / P) * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have hSubalgebraEqPowNonneg : 0 < x ^ 8 := by positivity
  have hPowIdentity_69 : 8 * x ^ 8 ≤ Z := by
    have hsplit : x ^ (120 : ℕ) = x ^ 8 * x ^ 112 := by rw [← pow_add]
    have hPowEqLeTrans_58 : 8 ≤ x ^ 112 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    nlinarith
  have hZ0 : 0 < Z := by linarith
  have hq0Impl : 0 < q₀ := by linarith
  have hneg : x ^ (-8 : ℝ) = (x ^ 8)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hq3 : q₀ ^ 2 ≤ q₀ ^ 3 := pow_le_pow_right₀ hq₀ (by norm_num)
  have hlhs : β * Z * (Z ^ 2)⁻¹ = h * x / (q₀ ^ 3 * Z) := by rw [hβ]; field_simp
  rw [hlhs, hneg]
  have hc : P * (8 * x ^ 8) ≤ q₀ ^ 3 * Z := mul_le_mul (hP.trans hq3) hPowIdentity_69 (by positivity) (by positivity)
  calc h * x / (q₀ ^ 3 * Z) ≤ h * x / (P * (8 * x ^ 8)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hc
    _ ≤ (I * mvPolynomialInProof_5) * (h * x / (P * (8 * x ^ 8))) := le_mul_of_one_le_left (by positivity) (by nlinarith)
    _ = I * (mvPolynomialInProof_5 * (h * x) / P) * (x ^ 8)⁻¹ / 8 := by field_simp

theorem mvPolynomialLePow_29 {x Z T q₀ P I mvPolynomialInProof_5 h a : ℝ} (hx : 16 ≤ x) (ha : 0 ≤ a)
    (hZImpl : q₀ ^ 3 * x ^ (4 * (a + 30)) ≤ Z) (hT : Z ≤ T) (hq₀ : 1 ≤ q₀) (hP : 1 ≤ P) (hI1 : 1 ≤ I)
    (hI : I ≤ x ^ a) (hMvPolynomialNonneg : 0 ≤ mvPolynomialInProof_5) (hmqImpl : mvPolynomialInProof_5 ≤ 2 * x ^ 3) (hh : 0 < h) :
    mvPolynomialInProof_5 * (h * x) / P * Real.sqrt I * x ^ 2 ≤ h * x / q₀ ^ 3 * Z * T := by
  have hx0 : 0 < x := by linarith
  have hq0Impl : 0 < q₀ := by linarith
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have hhx : 0 < h * x := by positivity
  have hsIImpl : Real.sqrt I ≤ I := by
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ I), Real.sqrt_nonneg I]
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have hbig : x ^ (4 * (a + 30)) = x ^ a * x ^ (3 * a + 120) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have h120 : x ^ (120 : ℕ) ≤ x ^ (3 * a + 120) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h5 : 2 * x ^ 5 ≤ x ^ (120 : ℕ) := by
    have hsplit : x ^ (120 : ℕ) = x ^ 5 * x ^ 115 := by rw [← pow_add]
    have hPowEqLeTrans_86 : 2 ≤ x ^ 115 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    have : 0 < x ^ 5 := by positivity
    nlinarith
  have hZ1 : x ^ (4 * (a + 30)) ≤ Z / q₀ ^ 3 := by rw [le_div_iff₀ hq3]; linarith
  have coefficientNormInProof : 1 ≤ T := by
    have : 1 ≤ q₀ ^ 3 * x ^ (4 * (a + 30)) := by
      have h1 : 1 ≤ q₀ ^ 3 := one_le_pow₀ hq₀
      have h2 : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow (by linarith) (by linarith)
      nlinarith
    linarith
  have hs0 : 0 ≤ Real.sqrt I := Real.sqrt_nonneg I
  have hMulNonnegIdentity_28 : 0 ≤ Z := (mul_nonneg hq3.le (Real.rpow_nonneg hx0.le _)).trans hZImpl
  calc mvPolynomialInProof_5 * (h * x) / P * Real.sqrt I * x ^ 2 ≤ mvPolynomialInProof_5 * (h * x) * I * x ^ 2 := by
        have : mvPolynomialInProof_5 * (h * x) / P ≤ mvPolynomialInProof_5 * (h * x) := div_le_self (by positivity) hP
        gcongr
    _ ≤ 2 * x ^ 3 * (h * x) * x ^ a * x ^ 2 := by gcongr
    _ = (h * x) * (x ^ a * (2 * x ^ 5)) := by ring
    _ ≤ (h * x) * (x ^ a * x ^ (3 * a + 120)) := by gcongr; linarith
    _ = (h * x) * x ^ (4 * (a + 30)) := by rw [hbig]
    _ ≤ (h * x) * (Z / q₀ ^ 3) := by gcongr
    _ ≤ (h * x) * (Z / q₀ ^ 3) * T :=
        le_mul_of_one_le_right (mul_nonneg hhx.le (div_nonneg hMulNonnegIdentity_28 hq3.le)) coefficientNormInProof
    _ = h * x / q₀ ^ 3 * Z * T := by ring

theorem gamPrimitiveElementConstant (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p ∈ R.logLeFinrank, ∀ v : Fin subalgebraInProof.I → LocalResolutionData.PrimesResLargeErrData L, (∀ b, (R.L' p).SubringLocalResolutionDataCondition subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.bMembership p.1) (v b)) →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      haveI := subalgebraInProof.neZeroInProof
      ∑ k, (R.valuationSubringSubalgebra p.1).b (R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
          ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 v X Xb)) - subalgebraInProof.I * subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) / 4 ≤
        (R.valuationSubringSubalgebra p.1).b (R.submoduleZMod_17 X) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 v X Xb)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := ArtinLSeries.ToExtSuffixConsTheory.distLeSum_3 (L := L) 1 2
  obtain ⟨cF, hF⟩ := ArtinLSeries.SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  obtain ⟨continuousGtFderiv, hD⟩ := ArtinLSeries.IsLittleOConstIdAtTopIPosTheory.gamPrimitiveElementConstant_2 (L := L) β₀ A a K₀ Q cH
  obtain ⟨countablePolynomial, hP⟩ := ArtinLSeries.N'EqMemSuppTheory.expIdentityLeSubalgebra (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cS cF) (max (max continuousGtFderiv countablePolynomial) 1), fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  have hSO : cS ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hOneBound_41
  have ratFuncRatFunc : cF ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hOneBound_41
  have hMem_2 : continuousGtFderiv ≤ gamPrimitiveElementConstant_8 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hOneBound_41
  have hMulIdentity_11 : countablePolynomial ≤ gamPrimitiveElementConstant_8 :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hOneBound_41
  have hOIdentity_3 : 1 ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hOneBound_41
  obtain ⟨algebraMapIdentity_13, hxF⟩ := hF gamPrimitiveElementConstant_8 ratFuncRatFunc gam_2 primitiveElementConstantImpl c B
  obtain ⟨subfieldInProof_10, hxD⟩ := hD gamPrimitiveElementConstant_8 hMem_2 gam_2 primitiveElementConstantImpl c B
  obtain ⟨mvPolynomialGt_4, hxP⟩ := hP gamPrimitiveElementConstant_8 hMulIdentity_11 gam_2 primitiveElementConstantImpl c B
  refine ⟨max (max algebraMapIdentity_13 subfieldInProof_10) (max mvPolynomialGt_4 16), ?_⟩
  intro subalgebraInProof R hx p hp v hvImpl X Xb hJU
  have := subalgebraInProof.neZeroInProof
  have hSubalgebraEqLeTrans_6 : algebraMapIdentity_13 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxDImpl : subfieldInProof_10 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hDistIdentity_9 : mvPolynomialGt_4 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hSubalgebraEqLeTrans_3 : 16 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < subalgebraInProof.x := by linarith
  obtain ⟨hflatImpl, -, -, -, hAdm, -, -, -, -, -, hcard, -⟩ := hxF subalgebraInProof R hSubalgebraEqLeTrans_6
  have hp' := hp
  simp only [SubalgebraGamPrimitiveElementData.logLeFinrank, Finset.mem_filter, Finset.mem_attach, true_and] at hp'
  have realInProof_31 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact_mod_cast h.2
    · exfalso; have := R.hQBound; omega
  have h5 : 5 ≤ (p.1.1.P : ℕ) := (R.L' p).mBound
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have hPowEqOneLePow_2 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
  have hI1 : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
  have hZ0 : (0 : ℝ) < R.Z := by linarith [R.hZBound]
  have hh : 0 < subalgebraInProof.h := lt_of_lt_of_le (pow_pos hZ0 _) R.hGamLeSubalgebra
  have hOrderOfEqCard : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hAevalIdentity_10 : (R.q₀ : ℝ) ^ 3 * subalgebraInProof.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      pow_le_pow_right₀ hPowEqOneLePow_2 (by omega)
    have h2 : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by positivity
    exact (mul_le_mul_of_nonneg_right h1 h2).trans R.hCardLeZ
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ hPowEqOneLePow_2
  have hTensorProductEqAlgebraMap : subalgebraInProof.x ^ (120 : ℕ) ≤ R.Z := by
    have h1 := powBoundInProof_1379 (by linarith : (1 : ℝ) ≤ subalgebraInProof.x) R.hANonneg
    exact h1.trans ((le_mul_of_one_le_left (by positivity) hq3).trans hAevalIdentity_10)
  obtain ⟨hSubalgebraEqBy_11, hLogBound_124⟩ := logBound_549 hSubalgebraEqLeTrans_3
  have hSubalgebraIdentity_46 : ⌈subalgebraInProof.x⌉₊ ≤ subalgebraInProof.mvPolynomialInProof_5 := hSubalgebraEqBy_11
  have hSubalgebraIdentity_65 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ 2 * subalgebraInProof.x ^ 3 := hLogBound_124
  have hSubalgebraEqUnfold_2 : 1 ≤ subalgebraInProof.mvPolynomialInProof_5 := lt_of_lt_of_le (Nat.ceil_pos.2 hx0) hSubalgebraIdentity_46
  have h3 : 2 * subalgebraInProof.x ^ 3 ≤ subalgebraInProof.x ^ (120 : ℕ) := by
    have hsplit : subalgebraInProof.x ^ (120 : ℕ) = subalgebraInProof.x ^ 3 * subalgebraInProof.x ^ 117 := by rw [← pow_add]
    have hSubalgebraEqLeTrans_14 : 2 ≤ subalgebraInProof.x ^ 117 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ subalgebraInProof.x) (by norm_num))
    have : 0 < subalgebraInProof.x ^ 3 := by positivity
    nlinarith
  have hSubalgebraEqBy : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ R.Z := (hSubalgebraIdentity_65.trans h3).trans hTensorProductEqAlgebraMap
  have hSubalgebraIdentity_5 : ∀ k, (R.L' p).MatrixPosCardBitsData subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q := by
    intro k
    unfold LocalResolutionData.MatrixPosCardBitsData
    refine ⟨hSubalgebraEqUnfold_2, ?_, hSubalgebraEqBy, ?_, hAdm⟩
    · have : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ (R.sc'.n : ℝ) := hSubalgebraEqBy.trans R.hZLeSc
      exact_mod_cast this
    · refine ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_2.subringIdealInclusion _ (fun τ j => ?_)
      have h := ArtinLSeries.LocalResolutionData.finsuppIdentity_11 (hflatImpl p (R.subalgebraInProof_18 k)) ⟨k, rfl⟩ τ j
      have hn : subalgebraInProof.sc.n ≤ subalgebraInProof.mvPolynomialInProof_5 := by rw [subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq]; exact hSubalgebraIdentity_46
      exact h.trans hn
  have hSqrt_29 := hJU
  unfold SubalgebraGamPrimitiveElementData.HaveISubalgebraCondition at hSqrt_29
  have hSubalgebraEqBy_41 : (R.L' p).LocalResolutionDataCondition (q := fun _ => subalgebraInProof.q) X := by
    unfold LocalResolutionData.LocalResolutionDataCondition
    first
      | exact ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA hSqrt_29
      | exact ArithmeticProofFramework.ResidueGeometry.submoduleSubmoduleHA hSqrt_29
      | exact ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.computableGt hSqrt_29
  have epInProof_3 : (R.L' p).SubringLamCondition cS := LocalResolutionData.SubringLamCondition.mono hSO (R.hZBound_2 p.1 p.2)
  have hUnivEqLeTrans : (Fintype.card R.cardCharZero : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have hvol : (R.valuationSubringSubalgebra p.1).integralIdentity ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 v X Xb)) = 0 :=
    ((R.valuationSubringSubalgebra p.1).surjectiveIffValuation.integralIdentityIdentity (R.submoduleEqv p.1 p.2 v X Xb) 0).2.1
  have hr : dist ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 v X Xb)) L2Point.o ≤
      subalgebraInProof.bMembership p.1 * Real.sqrt subalgebraInProof.I * subalgebraInProof.x ^ 2 :=
    (distBound_278 _ _).trans (hxP subalgebraInProof R hDistIdentity_9 p hp v hvImpl X Xb hJU)
  have hExpPosIdentity : 0 < R.β := by
    rw [R.β_eq]; exact div_pos (mul_pos hh hx0) (pow_pos (by linarith) 3)
  have hMvPolynomialIdentity_6 : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold LocalResolutionData.A
    have hg : (R.L' p).g.β = R.β := R.hEqInProof_5 p.1 p.2
    rw [hg]
    exact Real.coe_toNNReal _ (mul_pos hExpPosIdentity hZ0).le
  have updateInProof_20 : R.Z ≤ R.sc'.T := by
    have hMatrixIdentity_210 : gamPrimitiveElementConstant_8 ≤ (R.L' p).matrixInProof_11 ∧ R.Z ^ gamPrimitiveElementConstant_8 ≤ R.sc'.T ∧ _ := R.hZBound_2 p.1 p.2
    exact (le_self_pow₀ (by linarith [R.hZBound]) (by omega)).trans hMatrixIdentity_210.2.1
  have hbEq : subalgebraInProof.bMembership p.1 = subalgebraInProof.mvPolynomialInProof_5 * (subalgebraInProof.h * subalgebraInProof.x) / ((p.1.1.P : ℕ) : ℝ) := rfl
  have hT : dist ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 v X Xb)) L2Point.o ≤
      ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [hMvPolynomialIdentity_6]
    refine hr.trans ?_
    rw [hbEq, R.β_eq]
    exact mvPolynomialLePow_29 hSubalgebraEqLeTrans_3 R.hANonneg hAevalIdentity_10 updateInProof_20 hPowEqOneLePow_2 hP1 hI1 subalgebraInProof.bMembership_3 (Nat.cast_nonneg _) hSubalgebraIdentity_65 hh
  have h1 : ∑ k, (R.valuationSubringSubalgebra p.1).b (R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
        ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 v X Xb)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
      (R.valuationSubringSubalgebra p.1).b (boxSum Finset.univ fun k =>
          R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
        ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 v X Xb)) :=
    hS (R.L' p) epInProof_3 subalgebraInProof.mvPolynomialInProof_5 (fun k => (R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) (fun _ => subalgebraInProof.q) X
      hUnivEqLeTrans hSubalgebraIdentity_5 hSubalgebraEqBy_41 _ hvol hT
  have h2 := subLeDist_35 (R.valuationSubringSubalgebra p.1) (R.submoduleZMod_17 X) (boxSum Finset.univ fun k =>
      R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k)) hvol
  have h2' := (abs_le.1 h2).1
  have hd2Impl := hxD subalgebraInProof R hxDImpl p X Xb hJU
  have hSubalgebraIdentity_11 : 0 ≤ subalgebraInProof.bMembership p.1 := by
    rw [hbEq]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_pos hh hx0).le) (Nat.cast_nonneg _)
  have hprodImpl := mulLePow_117 hSubalgebraEqLeTrans_3 (by linarith) dist_nonneg hSubalgebraIdentity_11 hd2Impl hr
  have hbase : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ subalgebraInProof.I * subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) / 8 := by
    rw [hMvPolynomialIdentity_6]
    exact powLeMvPolynomial hSubalgebraEqLeTrans_3 hTensorProductEqAlgebraMap hPowEqOneLePow_2 realInProof_31 (by linarith) hI1 (by exact_mod_cast hSubalgebraEqUnfold_2) hh R.β_eq
  linarith

end ArtinLSeries.MemSuppDivLeSelfTheory

end
