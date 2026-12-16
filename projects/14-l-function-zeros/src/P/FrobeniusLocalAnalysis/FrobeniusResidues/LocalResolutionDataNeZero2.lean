module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FoundationsLemmas
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FrameIdentity
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ZMODLtPow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ArtinLSeriesLocalResolutionData
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ResidualByPow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.SubgroupIffMatrix
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.AtTopAlgebraMap
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataNeZero4
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.HMHF
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powBoundInProof_1213 {K Z T : ℝ} {k n₀ M k₀ : ℕ} (hK : K ≤ n₀) (hK1 : 1 ≤ K) (hZImpl : 2 ≤ Z)
    (hk₀ : k₀ = 8 * (k + n₀ + M * n₀) + 1) (hT : Z ^ k₀ ≤ T) :
    K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ k)⁻¹ := by
  set B := k + n₀ + M * n₀ with hB
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hzkImpl : 0 < Z ^ k₀ := pow_pos hZ0 _
  have hs : (Z ^ k₀)⁻¹ + T⁻¹ ≤ ((Z ^ B) ^ 8)⁻¹ := by
    have h1 : T⁻¹ ≤ (Z ^ k₀)⁻¹ := inv_anti₀ hzkImpl hT
    have h2 : 2 * (Z ^ B) ^ 8 ≤ Z ^ k₀ := by
      rw [hk₀, ← pow_mul, pow_succ, mul_comm B 8]
      exact by nlinarith [pow_pos hZ0 (8 * B)]
    have h3 : 0 < (Z ^ B) ^ 8 := by positivity
    calc (Z ^ k₀)⁻¹ + T⁻¹ ≤ 2 * (Z ^ k₀)⁻¹ := by linarith
      _ ≤ ((Z ^ B) ^ 8)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ hzkImpl, inv_mul_eq_div, le_div_iff₀ h3]; linarith
  have hs0 : 0 ≤ (Z ^ k₀)⁻¹ + T⁻¹ := by
    have : 0 < T := lt_of_lt_of_le hzkImpl hT
    positivity
  have oneLeExpExp : ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ B)⁻¹ := by
    calc ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (((Z ^ B)⁻¹) ^ 8) ^ ((1 : ℝ) / 8) := by
          rw [inv_pow]; exact Real.rpow_le_rpow hs0 hs (by norm_num)
      _ = (Z ^ B)⁻¹ := by
          rw [show ((1 : ℝ) / 8) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have hSubgroupBound : K ≤ Z ^ n₀ := by
    have h1 : (n₀ : ℝ) ≤ 2 ^ n₀ := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (2 : ℝ) ^ n₀ ≤ Z ^ n₀ := pow_le_pow_left₀ (by norm_num) hZImpl _
    linarith
  have hZM : (Z ^ M) ^ K ≤ Z ^ (M * n₀) := by
    calc (Z ^ M) ^ K ≤ (Z ^ M) ^ (n₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hZ1) hK
      _ = Z ^ (M * n₀) := by rw [Real.rpow_natCast, ← pow_mul]
  have hK0 : 0 ≤ K := by linarith
  have hPowEqRpowNonneg_14 : 0 ≤ (Z ^ M) ^ K := Real.rpow_nonneg (by positivity) _
  calc K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8)
      ≤ Z ^ n₀ * Z ^ (M * n₀) * (Z ^ B)⁻¹ := by
        apply mul_le_mul (mul_le_mul hSubgroupBound hZM hPowEqRpowNonneg_14 (by positivity)) oneLeExpExp (Real.rpow_nonneg hs0 _) (by positivity)
    _ = (Z ^ k)⁻¹ := by
        rw [hB, pow_add, pow_add]
        field_simp

set_option maxHeartbeats 800000 in
open Classical in
theorem localResolutionDataNeZero_8 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r₁ F → E.SubmoduleLenCondition m r₂ F' → E.LogCondition_4 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) Q →
      E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IntegralIdentityLogCondition E.w E.sc m (q z)) → E.LocalResolutionDataCondition X → j₁ < E.intermediateFieldAlgebraicClosure → j₂ < E.intermediateFieldAlgebraicClosure →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.matrixPolynomialIdentity F F' t q X ≤
        E.matrixPolynomialIdentity F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨K, hK1, hK⟩ := ResidueInvariance.existsFieldFunctionField (L := L)
  obtain ⟨matrixInProof_11, hR⟩ := localResolutionDataNeZero_5 hH κ
  obtain ⟨mvPolynomialBound, hC⟩ := existsLocalResolutionDataRingHom (L := L)
  obtain ⟨algebraMapInProof, hL⟩ := MulSemiringActionHFTheory.subgroupIffMatrix hH κ
  obtain ⟨countableMvPolynomial, hM⟩ := MulSemiringActionHFTheory.atTopAlgebraMap hH κ
  obtain ⟨cS, hS⟩ := MulSemiringActionHFTheory.localResolutionDataNeZero_12 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨countablePolynomial, hP⟩ := MulSemiringActionHFTheory.localResolutionDataNeZero_10 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨cN, hN⟩ := MulSemiringActionHFTheory.dualInProof_3 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  refine ⟨matrixInProof_11 + mvPolynomialBound + algebraMapInProof + countableMvPolynomial + cS + countablePolynomial + cN + (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1) + 10 * (2 * κ + 8),
    fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54 hle hQ hS1
    hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl
  set n₀ := ⌈K⌉₊ with hn₀
  set M := 2 * κ + 8 with hM'
  set k₀ := 8 * (k + n₀ + M * n₀) + 1 with hk₀
  have epInProof_3 : ∀ c' : ℕ, c' ≤ matrixInProof_11 + mvPolynomialBound + algebraMapInProof + countableMvPolynomial + cS + countablePolynomial + cN + k₀ + 10 * M → E.SubringLamCondition c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZ2
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  obtain ⟨C, _, _, c₀, v₁, ul, gMemMvPolynomial, isUnitSubmoduleSubfield_2, hCardIdentity_11, evalEvalInProof_14, hinj, hinjImpl, hneg, hFderivEqBy, logMax_18⟩ :=
    hC E (epInProof_3 mvPolynomialBound (by omega)) τ τ' hkerImpl
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have hCastRingHomIdentity_2 : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have elimSym_2 : ∀ (f : MvPolynomialSubringCondition L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.MatrixPosCardBitsData m (E.idealInclusion f) (q z) :=
    fun f z hf => E.idealInclusion_3 f hf hm1 hmn realInProof_34 (hAdm z)
  have hByIdentity_284 : E.NumberFieldCloseLogHeightSetupData m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, hDX, hPowEqLtTwoPowSelf_2, hUpdateApply_12, hUpdateApply_18, hUpdateApply_22, hKaehlerDifferentialIdentity, hMulEqBy, hAddEqBy_2, hLogBoundAlgebraicNumbers_2, hLogBoundAlgebraicNumbers, hDF, hUpdateApply_14, hUpdateApply_17, hUpdateApply_6, hUpdateApply_3, hUpdateApply_13⟩ :=
    hR E (epInProof_3 matrixInProof_11 (by omega)) m i F (fun z => E.idealInclusion (F (t z).1)) x y Q q X τ j₁ C c₀ ul ∅ hcard hm1 realInProof_34 hmn hxy
      hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [intermediateFieldAdjoin_54]) hQ evalDerivative_2 hqz hByIdentity_284
      (fun z => elimSym_2 _ z (hbF _ (hle z).1)) (by simp only [intermediateFieldAdjoin_54]; exact elimSym_2 _ x (hbF i (by omega)))
      (by simp only [htx]; exact elimSym_2 _ y (hbF (i + 1) hi)) hJImpl (by simp) gMemMvPolynomial hCardIdentity_11 evalEvalInProof_14 hinj hneg logMax_18
  obtain ⟨G, hGX, evalAlgebraMapInProof_5, hUpdateApply_21, hUpdateApply_10, hSubgroupZModEqMonicOfInjective, hEvalEqZero_4, hDivisorsImageIdentity_7, hDivisorsImageIdentity_8, hUpdateApply_7, hUpdateApply, errInProof_15, hUpdateApply_5, hUpdateApply_9, hUpdateApply_20, hUpdateApply_2, hUpdateApply_15⟩ :=
    hR E (epInProof_3 matrixInProof_11 (by omega)) m j F' (fun z => E.idealInclusion (F' (t z).2)) x y Q q X τ' j₂ C c₀ ul ∅ hcard hm1 realInProof_34 hmn
      hxy hj₂ subfieldInProof_128 (hCastRingHomIdentity_2 (j + 1) hj) (by simp only [htx]) (by simp only [intermediateFieldAdjoin_54]) hQ evalDerivative_2 hqz hByIdentity_284
      (fun z => elimSym_2 _ z (hCastRingHomIdentity_2 _ (hle z).2)) (by simp only [intermediateFieldAdjoin_54]; exact elimSym_2 _ x (hCastRingHomIdentity_2 j (by omega)))
      (by simp only [htx]; exact elimSym_2 _ y (hCastRingHomIdentity_2 (j + 1) hj)) hJImpl (by simp) gMemMvPolynomial hCardIdentity_11 evalEvalInProof_14 hinjImpl hFderivEqBy logMax_18
  obtain ⟨b, b', elimNode, hCardEqBy_6, hDistEqBy_12, hPb, hSubringBound_3, hElimNode, hByIdentity_99, hβ, hValueNonneg_21, hPowBound_98, hOneBound_22⟩ :=
    hL E (epInProof_3 algebraMapInProof (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54
      hle hQ hS1 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl
  obtain ⟨hAddNonneg, algebraMapInProof_147⟩ :=
    hM E (epInProof_3 countableMvPolynomial (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54
      hle hQ hS1 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl
  have hst :=
    hS E (epInProof_3 cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54
      hle hQ hS1 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl
  obtain ⟨toExtInProof, oneLeMulOfOneLeOfOneLe, pXImpl, hToExt_27, pYImpl, hToExt_25, hImageMonoIdentity, hRatFuncIdentity, hToExt_32, hPart_6, hToExt_31, hMatrix_29, hToExt_28, hToExt_29, hPart_5, hToExt_30⟩ :=
    hP E (epInProof_3 countablePolynomial (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54
      hle hQ hS1 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl
  obtain ⟨hIsUnitEqMapNonunit, hny, hnuImpl, hUpdateApply_19, hUpdateApply_8, hUpdateApply_4, hUpdateApply_11, hUpdateApply_16, hAStrictBound, hMulLeMulOfNonnegLeftIdentity_9, hMulLeMulOfNonnegLeftIdentity_13, hSumEqBy_2⟩ :=
    hN E (epInProof_3 cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hF hF' sumCondition_5 hxy htx intermediateFieldAdjoin_54
      hle hQ hS1 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hAdm hJImpl hj₁ hj₂ hFi subfieldInProof_128 hkerImpl
  have hx0 : (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => ul c₀ * E.w.submoduleInProof_5 1 (X y) o)) = X := by
    rw [gMemMvPolynomial, hAddNonneg, Function.update_eq_self]
  have hPowEqOneLePow_92 : (1 : ℝ) ≤ E.Z ^ M := one_le_pow₀ hZ1
  have hPowEqPowLePowRight_6 : E.Z ^ 5 ≤ E.Z ^ M := pow_le_pow_right₀ hZ1 (by omega)
  have hPowEqLeTrans_7 : E.Z ^ 3 ≤ E.Z ^ M := pow_le_pow_right₀ hZ1 (by omega)
  have hPowEqPowLePowRight_192 : E.Z ^ 2 ≤ E.Z ^ M := pow_le_pow_right₀ hZ1 (by omega)
  have hZLePow : E.Z ≤ E.Z ^ M := by simpa using pow_le_pow_right₀ hZ1 (show 1 ≤ M by omega)
  have ncardInProof_5 : E.Z ^ k₀ ≤ E.sc.T := (epInProof_3 k₀ (by omega)).2.1
  have hExpBound_10 : E.Z ^ (10 * M) ≤ E.sc.T := (epInProof_3 (10 * M) (by omega)).2.1
  let Q' : ResidueInvariance.NeZeroAlgebraicNumbersToExtData E.w (UltrafilterTendstoAtTopRepData.depth E.sc m) E.g E.matrixInProof_11 (ArtinLSeriesLocalResolutionData x y) (∀ z : ArtinLSeriesLocalResolutionData x y, expIdentity E.w.D (q z.1))
      (expIdentity E.w.D (q y)) (q x) (elimInProof_113 q x y) C E.S :=
    { D := D
      E := G
      X_eq := hGX.trans hDX.symm
      prodSingleGt := evalAlgebraMapInProof_5.trans hPowEqLtTwoPowSelf_2.symm
      hDivisorsImageIdentity := hUpdateApply_21.trans hUpdateApply_12.symm
      hEqInProof_2 := hUpdateApply.trans hLogBoundAlgebraicNumbers.symm
      hEqInProof_7 := hUpdateApply_7.trans hLogBoundAlgebraicNumbers_2.symm
      hDivisorsImageIdentity_2 := hUpdateApply_22
      hDivisorsImageIdentity_3 := hSubgroupZModEqMonicOfInjective
      b := b
      b' := b'
      node := by rw [hKaehlerDifferentialIdentity, hEvalEqZero_4]; exact elimNode
      wide := by rw [hMulEqBy, hAddEqBy_2, hDivisorsImageIdentity_7, hDivisorsImageIdentity_8, ← hCardIdentity_11]; exact hCardEqBy_6
      matrixInProof_15 := by rw [hMulEqBy, hAddEqBy_2, hDivisorsImageIdentity_7, hDivisorsImageIdentity_8]; exact hDistEqBy_12
      xs := fun v => E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q
        (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => ul v * E.w.submoduleInProof_5 1 (X y) o))
      toExtInProof_3 := fun v => by rw [hLogBoundAlgebraicNumbers]; exact hUpdateApply_3 (ul v) (logMax_18 v)
      us := fun v => E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q
        (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => ul v * E.w.submoduleInProof_5 1 (X y) o))
      toExtInProof_6 := fun v => by rw [hLogBoundAlgebraicNumbers]; exact hUpdateApply_2 (ul v) (logMax_18 v)
      resIdentity_12 := fun v => by rw [hLogBoundAlgebraicNumbers_2]; exact ((algebraMapInProof_147 (ul v)).1).trans ((algebraMapInProof_147 (ul c₀)).1).symm
      resIdentity_15 := fun v => by rw [hLogBoundAlgebraicNumbers_2]; exact ((algebraMapInProof_147 (ul v)).2.1).trans ((algebraMapInProof_147 (ul c₀)).2.1).symm
      lowIdentity := fun v => by rw [hLogBoundAlgebraicNumbers_2]; exact ((algebraMapInProof_147 (ul v)).2.2).trans ((algebraMapInProof_147 (ul c₀)).2.2).symm
      u' := E.spanUniv (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) q X
      toExtInProof_5 := hUpdateApply_15
      v₁ := v₁
      realInProof_3 := (E.Z ^ k₀)⁻¹
      hRealNonneg := by positivity
      hMatrixLeAdd := by
        show conePairing (E.S.polynomialIdentity (E.spanUniv _ q _)) (E.S.repEqZero G.divisorsImage.X) ≤ _
        rw [hGX, hUpdateApply_9, isUnitSubmoduleSubfield_2]; exact hst
      toExtInProof := toExtInProof
      oneLeMulOfOneLeOfOneLe := oneLeMulOfOneLeOfOneLe
      quantitativeDivisorsImage := by rw [hDX]; exact pXImpl
      quantitativeInProof_18 := hToExt_27
      quantitativeInProof_21 := by rw [hPowEqLtTwoPowSelf_2]; exact pYImpl
      quantitativeInProof_16 := hToExt_25
      divisorsImage_3 := by rw [hDX]; exact hImageMonoIdentity
      toExtInProof_13 := by rw [hPowEqLtTwoPowSelf_2]; exact hRatFuncIdentity
      divisorsImage_4 := by rw [hDX, hLogBoundAlgebraicNumbers_2]; show L2Filtration.PairingsCancelOnSteps _ _ (E.spanUniv _ q _); rw [hx0]; exact hToExt_32
      divisorsImage_5 := by rw [hDX]; exact hPart_6
      toExtInProof_9 := by rw [hPowEqLtTwoPowSelf_2, hLogBoundAlgebraicNumbers_2]; show L2Filtration.PairingsCancelOnSteps _ _ (E.spanUniv _ q _); rw [hx0]; exact hToExt_31
      toExtInProof_11 := by rw [hPowEqLtTwoPowSelf_2]; exact hMatrix_29
      hMatrixLeAdd_2 := by rw [hDX, hLogBoundAlgebraicNumbers_2, hUpdateApply_14]; show conePairing (E.spanUniv _ q _) _ ≤ _; rw [hx0]; exact hToExt_28
      hMatrixLeAdd_4 := by rw [hPowEqLtTwoPowSelf_2, hLogBoundAlgebraicNumbers_2, hUpdateApply_17]; show conePairing (E.spanUniv _ q _) _ ≤ _; rw [hx0]; exact hToExt_29
      hMatrixLeAdd_5 := by rw [hDX, hUpdateApply_9]; exact hPart_5
      hMatrixLeAdd_3 := by rw [hPowEqLtTwoPowSelf_2, hUpdateApply_5]; exact hToExt_30
      resResIdentity := by rw [hLogBoundAlgebraicNumbers_2]; show |radius (E.S.polynomialIdentity _) ^ 2 - radius (E.S.polynomialIdentity (E.spanUniv _ q _)) ^ 2| ≤ _; rw [hx0]; exact hIsUnitEqMapNonunit
      subringInProof_16 := E.Z ^ M
      hOneLeSubring := hPowEqOneLePow_92
      lamBound_5 := ⟨by rw [hAddEqBy_2]; nlinarith, by rw [hDivisorsImageIdentity_8]; nlinarith⟩
      hPowLeSubring := ⟨by
          rw [hAddEqBy_2]
          have h0 : 0 ≤ E.expInProof_12 j₁ * Real.exp E.localResolutionData_2 := by unfold LocalResolutionData.expInProof_12; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b * (E.expInProof_12 j₁ * Real.exp E.localResolutionData_2) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul hPb hElimNode h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_6 hβ, by
          rw [hDivisorsImageIdentity_8]
          have h0 : 0 ≤ E.expInProof_12 j₂ * Real.exp E.localResolutionData_2 := by unfold LocalResolutionData.expInProof_12; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.expInProof_12 j₂ * Real.exp E.localResolutionData_2) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul hSubringBound_3 hByIdentity_99 h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_6 hβ⟩
      pow_le := ⟨le_trans hPb (le_trans hPowEqLeTrans_7 (by simpa using pow_le_pow_right₀ hPowEqOneLePow_92 (show 1 ≤ 3 by norm_num))),
        le_trans hSubringBound_3 (le_trans hPowEqLeTrans_7 (by simpa using pow_le_pow_right₀ hPowEqOneLePow_92 (show 1 ≤ 3 by norm_num)))⟩
      filterLeB := ⟨by rw [hLogBoundAlgebraicNumbers_2]; show radius (E.S.polynomialIdentity (E.spanUniv _ q _)) ^ 2 ≤ _; rw [hx0]; exact hny,
        by rw [hLogBoundAlgebraicNumbers_2]; show radius (E.S.polynomialIdentity (E.spanUniv _ q _)) ^ 2 ≤ _; rw [hx0]; exact hnuImpl, hUpdateApply_19⟩
      hSubringBound := le_trans hPowBound_98 hZLePow
      arithmeticPos := hOneBound_22
      rangeLeAdd := ⟨by
          rw [hUpdateApply_6]; show rangeIoi_6 m (E.idealInclusion (F (t x).1)) + _ ≤ _; rw [htx]; exact hUpdateApply_11,
        by rw [hUpdateApply_17]; exact hMulLeMulOfNonnegLeftIdentity_9, by rw [hUpdateApply_14]; exact hAStrictBound, by
          rw [hUpdateApply_20]; show rangeIoi_6 m (E.idealInclusion (F' (t x).2)) + _ ≤ _; rw [htx]; exact hUpdateApply_16,
        by rw [hUpdateApply_9]; exact hSumEqBy_2,
        by rw [hUpdateApply_5]; exact hMulLeMulOfNonnegLeftIdentity_13⟩
      hSubringLePow := by
        show E.Z ^ M ≤ E.sc.T ^ ((1 : ℝ) / 10)
        calc E.Z ^ M = ((E.Z ^ M) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
              (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
          _ ≤ E.sc.T ^ ((1 : ℝ) / 10) := by
              rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
              exact Real.rpow_le_rpow (by positivity) (by rw [← pow_mul, mul_comm]; exact hExpBound_10) (by positivity)
      powIdentity_12 := ⟨by rw [hDX]; exact hUpdateApply_8, by rw [hPowEqLtTwoPowSelf_2]; exact hUpdateApply_4⟩ }
  have hcmp : conePairing (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => ul c₀ * E.w.submoduleInProof_5 1 (X y) o)))) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => ul c₀ * E.w.submoduleInProof_5 1 (X y) o)))) ≤
      conePairing (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => ul c₀ * E.w.submoduleInProof_5 1 (X y) o)))) (E.S.polynomialIdentity (E.spanUniv (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) q X)) +
        K * (E.Z ^ M) ^ K * ((E.Z ^ k₀)⁻¹ + E.sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
    rw [← hLogBoundAlgebraicNumbers_2]
    exact hK E.w (UltrafilterTendstoAtTopRepData.depth E.sc m) E.g E.matrixInProof_11 (ArtinLSeriesLocalResolutionData x y) _ _ (q x) (elimInProof_113 q x y) C E.cp E.p E.S Q'
  rw [hx0] at hcmp
  have hErrBound := powBoundInProof_1213 (K := K) (T := E.sc.T) (k := k) (M := M) (Nat.le_ceil K) hK1 hZ2 rfl ncardInProof_5
  have ht1Impl : (fun z => E.idealInclusion (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      (fun z => E.idealInclusion (F (t z).1)) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [intermediateFieldAdjoin_54]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, htx]
      · simp [Function.update_apply, hzy, hzx]
  have ht2Impl : (fun z => E.idealInclusion (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y := by
    funext z
    unfold artinLSeriesLocalResolutionData_5
    by_cases hzy : z = y
    · subst hzy; simp [Function.update_apply, Ne.symm hxy, htx]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, intermediateFieldAdjoin_54]
      · simp [Function.update_apply, hzy, hzx]
  unfold LocalResolutionData.matrixPolynomialIdentity
  rw [ht1Impl, ht2Impl]
  linarith

end ArtinLSeries.LocalResolutionData

end
