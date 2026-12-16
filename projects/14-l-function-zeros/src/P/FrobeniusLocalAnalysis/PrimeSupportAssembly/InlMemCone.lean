module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.GamPrimitiveElementConstant8
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.UnivRangeIdentity
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.PIdentity
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.NormLeEval
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.UnivEqSum
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ValDual
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem SubalgebraGamPrimitiveElementData.inlMemCone (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      conePairing (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) (R.NumberFieldLamCondition X Xb) ≤ R.cardSubalgebra + subalgebraInProof.I * subalgebraInProof.x ^ (-9 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  obtain ⟨cN, hN⟩ := SubalgebraGamPrimitiveElementData.gamPrimitiveElementConstant_3 (L := L) β₀ A a K₀ Q cH
  obtain ⟨algebraMapInProof, hL⟩ := LocalResolutionData.univRangeIdentity (L := L) hH 4 1
  obtain ⟨aevalSubalgebraCoe, hB⟩ := IsLittleOConstIdAtTopIsLittleOLogTheory.normLeEval (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cF cN) (max algebraMapInProof 8), fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  have hcF : cF ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have cardInProof_126 : cN ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hAlgebraMapLeT : algebraMapInProof ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hPowEqOne_4 : 8 ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨algebraMapIdentity_13, hxF⟩ := hF gamPrimitiveElementConstant_8 hcF gam_2 primitiveElementConstantImpl c B
  obtain ⟨hExpEqBy_5, hxNImpl⟩ := hN gamPrimitiveElementConstant_8 cardInProof_126 gam_2 primitiveElementConstantImpl c B
  refine ⟨max (max algebraMapIdentity_13 hExpEqBy_5) (max aevalSubalgebraCoe (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun subalgebraInProof R hx X Xb hJU => ?_⟩
  have hSubalgebraEqLeTrans_6 : algebraMapIdentity_13 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have matrixCondition_96 : hExpEqBy_5 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hSubalgebraEqLeTrans_13 : aevalSubalgebraCoe ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hLeTransIdentity_6 : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ subalgebraInProof.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hd1Impl : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have hSubalgebraEqLeTrans_7 : 100 ≤ subalgebraInProof.x := by nlinarith
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hx1 : 1 ≤ subalgebraInProof.x := by linarith
  haveI := subalgebraInProof.neZeroInProof
  obtain ⟨hFlatEqBy, hCoeffInProof_12, hSubalgebra_8, initInProof_2, hSubalgebra_7, hSubalgebra_11, elimInProof_182, -, hSubalgebra_13, hDLtQ, hCardIdentity_6, hSubgroupIdentity_2⟩ := hxF subalgebraInProof R hSubalgebraEqLeTrans_6
  obtain ⟨-, -, -, -, -, hPowLeMul_4⟩ := hxNImpl subalgebraInProof R matrixCondition_96 X Xb hJU
  have hX1 := hB gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c B subalgebraInProof R hSubalgebraEqLeTrans_13
  have hgood : ValuationCondition L ⟨R.q₀, R.primeInProof_2⟩ := by
    show ¬ ((R.q₀ : ℕ) : ℤ) ∣ NumberField.discr L
    intro hdvd
    have hNeInProof : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : R.q₀ ≤ (NumberField.discr L).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      rw [Int.natAbs_natCast] at this
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hNeInProof) this
    have h2 : ((NumberField.discr L).natAbs : ℤ) ≤ K₀ := by
      rw [Int.natCast_natAbs]; exact R.logLeFinrank_3
    have h3 := R.hLtInProof_5
    omega
  obtain ⟨p₀, hp₀⟩ := OverDefPrincipalIdealRingTheory.pIdentity_27 ⟨R.q₀, R.primeInProof_2⟩ hgood
  have hP : (p₀.1.P : ℕ) = R.q₀ := by rw [hp₀]
  have hmem : p₀ ∈ R.supp := (R.mem_supp p₀).2 (Or.inl ⟨by rw [hP]; exact R.hLtInProof_5,
    by rw [hP]; exact Nat.le_self_pow two_ne_zero _⟩)
  set p : R.supp := ⟨p₀, hmem⟩ with optionEquivLeftInProof_9
  have hPp : (p.1.1.P : ℕ) = R.q₀ := hP
  set E : LocalResolutionData L := R.L' p with hE
  have epInProof_3 : E.SubringLamCondition gamPrimitiveElementConstant_8 := R.hZBound_2 p₀ hmem
  have numInProof_6 : E.P = R.q₀ := hP
  set f : R.cardCharZero → LocalResolutionData.MvPolynomialSubringCondition L := fun k => E.flat subalgebraInProof.a₀ (R.S k) with eNNReal_17
  have hSumMemRange_6 : ∀ (b : Fin subalgebraInProof.I) τ u, ∑ i ∈ Finset.range (E.intermediateFieldAlgebraicClosure + 1), ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b},
      R.S k.1 (E.frameInProof ^ i * τ) (u + i * Real.log E.P) ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 := by
    intro b τ u
    have := hCoeffInProof_12 p b τ u
    simpa only [SInfNonnegSumSubtypeTheory.univEqSum_2 R.subalgebraInProof_18 b] using this
  have hSumMemRange_11 : ∀ (b : Fin subalgebraInProof.I) τ u, ∑ i ∈ Finset.range (E.intermediateFieldAlgebraicClosure + 1), ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b},
      R.S k.1 (E.frameInProof ^ i * τ) (u + i * Real.log E.P) ≤ subalgebraInProof.sc.n := by
    intro b τ u
    have := hSubalgebra_8 p hPp b τ u
    simpa only [SInfNonnegSumSubtypeTheory.univEqSum_2 R.subalgebraInProof_18 b] using this
  have hMvPolynomialNonneg : (0 : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 / 2 := by positivity
  have hfleImpl : ∀ k τ j, f k τ j ≤ subalgebraInProof.mvPolynomialInProof_5 := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 / 2 :=
      SInfNonnegSumSubtypeTheory.flatLeM_2 (hFlatEqBy p (R.subalgebraInProof_18 k)) hMvPolynomialNonneg (hSumMemRange_6 (R.subalgebraInProof_18 k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 := by linarith [show (0 : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 from Nat.cast_nonneg _]
    exact_mod_cast h2
  have hdisj : ∀ k k', k ≠ k' → R.subalgebraInProof_18 k = R.subalgebraInProof_18 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 :=
    fun k k' hkkImpl hb τ j h0 => SInfNonnegSumSubtypeTheory.flatEqZero (hFlatEqBy p (R.subalgebraInProof_18 k))
      (k := ⟨k, rfl⟩) (k' := ⟨k', hb.symm⟩) (fun h => hkkImpl (congrArg Subtype.val h)) τ j h0
  have topInProof_65 : ∀ b V, E.univRange (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.subalgebraInProof_18 k₁ = b), f k₁ τ j) V ≤
      subalgebraInProof.sc.n := by
    intro b V
    have h := SInfNonnegSumSubtypeTheory.flatLeM (hFlatEqBy p b) (hSumMemRange_11 b) V
    have he : (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.subalgebraInProof_18 k₁ = b), f k₁ τ j) =
        (fun τ j => ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, E.flat subalgebraInProof.a₀ (R.S k.1) τ j) := by
      funext τ j; exact SInfNonnegSumSubtypeTheory.univEqSum_2 R.subalgebraInProof_18 b (fun k => f k τ j)
    rw [he]; exact_mod_cast h
  have ha := R.hANonneg
  have hZ1 : (1 : ℝ) ≤ R.Z := by linarith [R.hZBound]
  have hPowEqOneLePow_2 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
  have hSubalgebraEqBy_7 : subalgebraInProof.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ hPowEqOneLePow_2
    have h3 : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.hCardLeZ]
  have hxZImpl : subalgebraInProof.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ hSubalgebraEqBy_7
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hPowLeX_3 : subalgebraInProof.x ^ (4 : ℕ) ≤ R.Z := (pow_le_pow_right₀ hx1 (by norm_num)).trans hxZImpl
  have hPowEqLeSelfPow : R.Z ≤ R.Z ^ 4 := le_self_pow₀ hZ1 (by norm_num)
  have hIZ : (subalgebraInProof.I : ℝ) ≤ R.Z := by
    refine subalgebraInProof.bMembership_3.trans (le_trans ?_ hSubalgebraEqBy_7)
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hLogEqLogNonneg_20 : 0 < Real.log subalgebraInProof.x := Real.log_pos (by linarith)
  have hLogLeLx : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hSubalgebraEqUnfold_2 : 1 ≤ subalgebraInProof.mvPolynomialInProof_5 := by
    unfold QuantitativeNeZeroStartScData.mvPolynomialInProof_5; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hSubalgebraEqBy : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ R.Z := by
    have h1 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) < subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 + 1 := by
      unfold QuantitativeNeZeroStartScData.mvPolynomialInProof_5; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x * subalgebraInProof.x ^ 2 := by gcongr
    have h3 : subalgebraInProof.x * subalgebraInProof.x ^ 2 + 1 ≤ subalgebraInProof.x ^ 4 := by nlinarith
    linarith
  have hByIdentity_521 : (100 : ℝ) ≤ R.q₀ := by
    have h1 : subalgebraInProof.x ≤ subalgebraInProof.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      conv_lhs => rw [← Real.rpow_one subalgebraInProof.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1
        (by have : (0 : ℝ) ≤ (a + 12) * cH := by positivity
            linarith)
    linarith [R.hSubalgebraBound_2]
  have hτ : R.sc'.τ ≤ 1 := ZeroFreeHalfPlane.Field.QuantitativeImpl.CardEqNatCardCardAutEqFinrankTheory.oneBound_60 R.sc'
  have hD1 : (1 : ℝ) ≤ Fintype.card subalgebraInProof.w.D := by rw [← ZeroFreeHalfPlane.Field.QuantitativeImpl.CardEqNatCardCardAutEqFinrankTheory.cardIdentity_22 subalgebraInProof.w]; exact hd1Impl
  have hPosOfNeZeroIdentity_2 : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
  have realInProof_54 : (R.q' : ℝ) ≤ subalgebraInProof.q := by
    have hq0Impl : (0 : ℝ) ≤ subalgebraInProof.q := Nat.cast_nonneg _
    have h1 : (R.q' : ℝ) ≤ Fintype.card subalgebraInProof.w.D * R.q' := le_mul_of_one_le_left hPosOfNeZeroIdentity_2.le hD1
    have h2 : R.sc'.τ * subalgebraInProof.q ≤ 1 * subalgebraInProof.q := mul_le_mul_of_nonneg_right hτ hq0Impl
    linarith [hDLtQ]
  have hCIdentity_3 : (Fintype.card (Fin subalgebraInProof.I) : ℝ) ≤ E.Z ^ 4 := by rw [Fintype.card_fin]; exact hIZ.trans hPowEqLeSelfPow
  have hcP : (Fintype.card R.cardCharZero : ℝ) ≤ E.Z ^ 4 := hCardIdentity_6.trans hPowEqLeSelfPow
  have algebraMapInProof_158 : E.cardLog R.cardCharZero subalgebraInProof.q ≤ E.Z ^ 4 := hSubgroupIdentity_2.trans hPowEqLeSelfPow
  have hHIPos : E.cardLog (Fin subalgebraInProof.I) R.q' ≤ E.Z ^ 4 := by
    show (Fintype.card (Fin subalgebraInProof.I) : ℝ) * Fintype.card subalgebraInProof.w.D * Real.log R.q' ≤ R.Z ^ 4
    rw [Fintype.card_fin, ← ZeroFreeHalfPlane.Field.QuantitativeImpl.CardEqNatCardCardAutEqFinrankTheory.cardIdentity_22 subalgebraInProof.w]
    have hl : Real.log R.q' ≤ 2 * subalgebraInProof.x ^ 2 := (Real.log_le_log hPosOfNeZeroIdentity_2 realInProof_54).trans subalgebraInProof.logBound_14
    have hAlgebraMapNeZero : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne R.q'))
    have hdx : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ subalgebraInProof.x := by nlinarith
    have hPowEqBy_314 : 2 * subalgebraInProof.x ^ 3 ≤ R.Z := by nlinarith
    calc (subalgebraInProof.I : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * Real.log R.q' ≤ R.Z * subalgebraInProof.x * (2 * subalgebraInProof.x ^ 2) := by gcongr
      _ = R.Z * (2 * subalgebraInProof.x ^ 3) := by ring
      _ ≤ R.Z * R.Z := mul_le_mul_of_nonneg_left hPowEqBy_314 (by linarith)
      _ ≤ R.Z ^ 4 := by rw [← sq]; exact pow_le_pow_right₀ hZ1 (by norm_num)
  have hTopIdentity_3 : subalgebraInProof.q * E.Υ ≤ E.top := by
    have h1 : (subalgebraInProof.q : ℝ) * E.Υ ≤ Real.exp (R.Z ^ 2) := (elimInProof_182 p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) :=
      Real.exp_le_exp.2 ((pow_le_pow_right₀ hZ1 (by norm_num)).trans (Nat.le_ceil _))
    have h3 : Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) ≤ (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by rw [numInProof_6]; linarith [Real.exp_one_lt_d9]) _
    have h4 : ((subalgebraInProof.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
      have ht : (E.top : ℝ) = (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
        show ((E.P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
        exact Nat.cast_pow _ _
      rw [ht]; push_cast; linarith
    exact_mod_cast h4
  have hClosedBallCons : E.CardInfinitePlaceCondition 4 R.subalgebraInProof_18 subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q R.q' X Xb :=
    ⟨hSubalgebraEqUnfold_2, hSubalgebraEqBy, hJU, hCIdentity_3, hcP, algebraMapInProof_158, hHIPos, hSubalgebra_7, hSubalgebra_11, hDLtQ, hTopIdentity_3, (elimInProof_182 p).2.2.1⟩
  have hPosIdentity : E.NumberFieldCloseLogHeightSetupData subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.sc.n R.q' := hSubalgebra_13 p hPp
  have hnx : (subalgebraInProof.sc.n : ℝ) ≤ 2 * subalgebraInProof.x ^ 2 := by
    have h1 : R.q₀ ^ subalgebraInProof.sc.n ≤ R.q' := by
      have := hPosIdentity.2.1
      rw [numInProof_6] at this
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) this
    have h1Impl : ((R.q₀ ^ subalgebraInProof.sc.n : ℕ) : ℝ) ≤ R.q' := by exact_mod_cast h1
    push_cast at h1Impl
    have h2 : (R.q₀ : ℝ) ^ subalgebraInProof.sc.n ≤ subalgebraInProof.q := h1Impl.trans realInProof_54
    have hl1Impl : 1 ≤ Real.log R.q₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
        ((Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 100)).trans hByIdentity_521)
    have h3 : (subalgebraInProof.sc.n : ℝ) * Real.log R.q₀ ≤ Real.log subalgebraInProof.q := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith only [hByIdentity_521]) _) h2
    have h4 : (subalgebraInProof.sc.n : ℝ) ≤ subalgebraInProof.sc.n * Real.log R.q₀ := le_mul_of_one_le_right (Nat.cast_nonneg _) hl1Impl
    linarith only [h3, h4, subalgebraInProof.logBound_14]
  have hZModDistinct : (subalgebraInProof.sc.n : ℝ) ≤ E.Z ^ 3 := by
    have h1 : 2 * subalgebraInProof.x ^ 2 ≤ R.Z := by
      have hMulMemLattice : (2 : ℝ) ≤ subalgebraInProof.x ^ 2 := by nlinarith only [hSubalgebraEqLeTrans_7]
      calc 2 * subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 2 * subalgebraInProof.x ^ 2 := mul_le_mul_of_nonneg_right hMulMemLattice (sq_nonneg _)
        _ = subalgebraInProof.x ^ 4 := by ring
        _ ≤ R.Z := hPowLeX_3
    have hPowEqLeTrans_7 : R.Z ≤ R.Z ^ 3 := le_self_pow₀ hZ1 (by norm_num)
    show (subalgebraInProof.sc.n : ℝ) ≤ R.Z ^ 3
    linarith
  have hq' : R.q' = Q ^ R.r' * E.P ^ subalgebraInProof.sc.n := by
    show Q ^ R.r' * R.q₀ ^ subalgebraInProof.sc.n = Q ^ R.r' * E.P ^ subalgebraInProof.sc.n
    rw [numInProof_6]
  have hcop : (Q ^ R.r').Coprime E.P := by
    rw [numInProof_6]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes R.primeInProof_3 R.primeInProof_2).2
      (by have := R.hQBound; have := R.hLtInProof_5; omega))
  have submoduleZMod_126 := hL E (epInProof_3.mono hAlgebraMapLeT) R.subalgebraInProof_18 subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q R.q' X Xb hClosedBallCons f hfleImpl hdisj subalgebraInProof.sc.n (Q ^ R.r')
    topInProof_65 hZModDistinct hPosIdentity hq' hcop
  have hZ0 : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.matrixInProof_11 := le_trans hPowEqOne_4 epInProof_3.1
  have hU : IsUniformLocal (fun o (k : R.cardCharZero) => X k o) :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E := fun o (k : R.cardCharZero) => X k o) (E' := fun o (b : Fin subalgebraInProof.I) => Xb b o) hJU
  have hUkImpl : ∀ k, IsUniformLocal (X k) := fun k => (iffCardSubmoduleIndep.mp hU).1 k
  have isPreconnectedInProof_12 : ∀ k, lamInProof subalgebraInProof.w R.sc' R.matrixInProof_11 R.B' subalgebraInProof.mvPolynomialInProof_5 (E.idealInclusion (f k)) := fun k =>
    ⟨(initInProof_2 k).1, (initInProof_2 k).2.1, E.g, E.logBound, E.hMulLeB, LocalResolutionData.IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ j => hfleImpl k τ j)⟩
  set hLogBound_4 : R.cardCharZero → subalgebraInProof.w.W.M.F := fun k => R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S k)) subalgebraInProof.q (X k) with hyuImpl
  set pointSubmodule_2 : R.cardCharZero → subalgebraInProof.w.W.M.F := fun k => R.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k)) subalgebraInProof.q (X k) with hyc
  have hSubmoduleZModEqSpan : R.submoduleZMod_17 X = boxSum Finset.univ hLogBound_4 := rfl
  have hDistLeLam : dist (R.submoduleZMod_17 X) (boxSum Finset.univ pointSubmodule_2) ^ 2 = ∑ k, dist (hLogBound_4 k) (pointSubmodule_2 k) ^ 2 := by
    rw [hSubmoduleZModEqSpan]
    exact QuantitativeNeZeroSubmoduleDepthData.distIdentity_92 (w := subalgebraInProof.w) hU hLogBound_4 pointSubmodule_2
      (fun k => R.ℛ.topInProof_2 (X k) (initInProof_2 k) hSubalgebra_7 (hUkImpl k)) (fun k => R.ℛ.topInProof_2 (X k) (isPreconnectedInProof_12 k) hSubalgebra_7 (hUkImpl k))
      (fun k => R.ℛ.fix (X k) (initInProof_2 k) hSubalgebra_7 (hUkImpl k)) (fun k => R.ℛ.fix (X k) (isPreconnectedInProof_12 k) hSubalgebra_7 (hUkImpl k))
  have hk : ∀ k, dist (hLogBound_4 k) (pointSubmodule_2 k) ^ 2 ≤
      rangeIoi_12 subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k)) (E.idealInclusion (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.onePointLeCard (by omega) (by omega) (initInProof_2 k) (isPreconnectedInProof_12 k) hSubalgebra_7 (hUkImpl k)
  have hAddBound_18 : ∀ b : Fin subalgebraInProof.I, ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b},
      rangeIoi_12 subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k.1)) (E.idealInclusion (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * subalgebraInProof.sc.n * (8 * subalgebraInProof.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (LocalResolutionData.logLeCard_6 (hFlatEqBy p b) subalgebraInProof.mvPolynomialInProof_5) ?_
    exact mul_le_mul_of_nonneg_left (hX1 p hPp) (by positivity)
  have hsum2 : ∑ k, rangeIoi_12 subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k)) (E.idealInclusion (f k)) ≤
      subalgebraInProof.I * (Fintype.card (L ≃ₐ[ℚ] L) * subalgebraInProof.sc.n * (8 * subalgebraInProof.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.subalgebraInProof_18 (fun k => rangeIoi_12 subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k)) (E.idealInclusion (f k)))]
    calc _ ≤ ∑ _b : Fin subalgebraInProof.I, (Fintype.card (L ≃ₐ[ℚ] L) * subalgebraInProof.sc.n * (8 * subalgebraInProof.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => hAddBound_18 b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have coefficientNormInProof : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.tEqLeSelfPowLe
  have hT0Impl : 0 < R.sc'.T := by linarith
  have hEBound : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have hderivPowAt : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ hZ1 hPowEqOne_4) epInProof_3.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos hT0Impl 8) hderivPowAt)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 hT0Impl.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ hT0Impl (le_self_pow₀ coefficientNormInProof (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos hZ0 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos hZ0 2) (pow_le_pow_right₀ hZ1 (by norm_num))
  have hCardEqBy_95 : (Fintype.card R.cardCharZero : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.cardCharZero : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul hCardIdentity_6 hEBound (mul_nonneg R.sc'.valuePos.le (sq_nonneg _)) hZ0.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hZ0.ne', one_mul]
  have memComplSingletonIff_3 : subalgebraInProof.x ^ (-27 : ℝ) = (subalgebraInProof.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hSubalgebraEqBy_25 : (subalgebraInProof.sc.n : ℝ) * (subalgebraInProof.x ^ 27)⁻¹ ≤ 2 * (subalgebraInProof.x ^ 25)⁻¹ := by
    have hx2 : subalgebraInProof.x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
    have memComplSingletonIff_5 : (0 : ℝ) ≤ (subalgebraInProof.x ^ 25)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le _)
    rw [show subalgebraInProof.x ^ 27 = subalgebraInProof.x ^ 25 * subalgebraInProof.x ^ 2 by ring, mul_inv, ← mul_assoc]
    calc (subalgebraInProof.sc.n : ℝ) * (subalgebraInProof.x ^ 25)⁻¹ * (subalgebraInProof.x ^ 2)⁻¹ ≤ 2 * subalgebraInProof.x ^ 2 * (subalgebraInProof.x ^ 25)⁻¹ * (subalgebraInProof.x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnx memComplSingletonIff_5) (inv_nonneg.2 (sq_nonneg _))
      _ = 2 * (subalgebraInProof.x ^ 25)⁻¹ * (subalgebraInProof.x ^ 2 * (subalgebraInProof.x ^ 2)⁻¹) := by ring
      _ = 2 * (subalgebraInProof.x ^ 25)⁻¹ := by rw [mul_inv_cancel₀ hx2, mul_one]
  have hS2 : dist (R.submoduleZMod_17 X) (boxSum Finset.univ pointSubmodule_2) ^ 2 ≤
      16 * subalgebraInProof.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (subalgebraInProof.x ^ 25)⁻¹ + R.Z⁻¹ := by
    rw [hDistLeLam]
    have hs1 : ∑ k, dist (hLogBound_4 k) (pointSubmodule_2 k) ^ 2 ≤ ∑ k, rangeIoi_12 subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k)) (E.idealInclusion (f k)) +
        Fintype.card R.cardCharZero * (R.sc'.e * R.sc'.T ^ 2) := by
      calc _ ≤ ∑ k, (rangeIoi_12 subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k)) (E.idealInclusion (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
            Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hI0 : (0 : ℝ) ≤ subalgebraInProof.I := Nat.cast_nonneg _
    have hd0Impl : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have hmainImpl : (subalgebraInProof.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * subalgebraInProof.sc.n * (8 * subalgebraInProof.x ^ (-27 : ℝ))) ≤
        16 * subalgebraInProof.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (subalgebraInProof.x ^ 25)⁻¹ := by
      rw [memComplSingletonIff_3]
      have h8Impl : (0 : ℝ) ≤ 8 * subalgebraInProof.I * Fintype.card (L ≃ₐ[ℚ] L) := by positivity
      calc (subalgebraInProof.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * subalgebraInProof.sc.n * (8 * (subalgebraInProof.x ^ 27)⁻¹)) =
            8 * subalgebraInProof.I * Fintype.card (L ≃ₐ[ℚ] L) * ((subalgebraInProof.sc.n : ℝ) * (subalgebraInProof.x ^ 27)⁻¹) := by ring
        _ ≤ 8 * subalgebraInProof.I * Fintype.card (L ≃ₐ[ℚ] L) * (2 * (subalgebraInProof.x ^ 25)⁻¹) := mul_le_mul_of_nonneg_left hSubalgebraEqBy_25 h8Impl
        _ = _ := by ring
    linarith
  have hMatrixIdentity_174 : conePairing (boxSum Finset.univ pointSubmodule_2 ⊞₂ R.subalgebraInProof_13 X Xb) (R.NumberFieldLamCondition X Xb) ≤ R.cardSubalgebra + (R.Z ^ 1)⁻¹ := submoduleZMod_126
  have hlip : conePairing (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) (R.NumberFieldLamCondition X Xb) - conePairing (boxSum Finset.univ pointSubmodule_2 ⊞₂ R.subalgebraInProof_13 X Xb) (R.NumberFieldLamCondition X Xb) ≤
      radius (R.NumberFieldLamCondition X Xb) * dist (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) (boxSum Finset.univ pointSubmodule_2 ⊞₂ R.subalgebraInProof_13 X Xb) := by
    rw [RadialMetricAction.matrixIdentity (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb), RadialMetricAction.matrixIdentity (boxSum Finset.univ pointSubmodule_2 ⊞₂ R.subalgebraInProof_13 X Xb)]
    exact RadialMetricAction.matrixLeDist _ _ _
  have hdb : dist (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) (boxSum Finset.univ pointSubmodule_2 ⊞₂ R.subalgebraInProof_13 X Xb) ≤
      dist (R.submoduleZMod_17 X) (boxSum Finset.univ pointSubmodule_2) := by
    have h := RadialMetricAction.distBound (R.submoduleZMod_17 X) (R.subalgebraInProof_13 X Xb) (boxSum Finset.univ pointSubmodule_2) (R.subalgebraInProof_13 X Xb)
    rwa [dist_self, add_zero] at h
  have inlInr : 0 ≤ radius (R.NumberFieldLamCondition X Xb) := dist_nonneg
  have hfin := PowLePowIffLeftHSTheory.valDual hLeTransIdentity_6 hd1Impl (by exact_mod_cast R.I_pos) hxZImpl hPowLeMul_4 inlInr dist_nonneg hS2
  have hAlgebraicIndependentGt : (R.Z ^ 1)⁻¹ ≤ R.Z⁻¹ := by rw [pow_one]
  have h9Impl : subalgebraInProof.x ^ (-9 : ℝ) = (subalgebraInProof.x ^ 9)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hmul := mul_le_mul_of_nonneg_left hdb inlInr
  rw [h9Impl]
  linarith

end ArtinLSeries
