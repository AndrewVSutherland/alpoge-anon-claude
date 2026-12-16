module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.MemSuppDivLeSelfTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem fieldIdentity :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p : R.supp,
      haveI := subalgebraInProof.neZeroInProof
      (∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
        (R.L' p).CardInfinitePlaceCondition 3 R.subalgebraInProof_18 subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q R.q' X Xb) ∧
      (R.L' p).NumberFieldCloseLogHeightSetupData subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.mvPolynomialInProof_5 / 2) subalgebraInProof.q ∧ (R.L' p).NumberFieldCloseLogHeightSetupData subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.mvPolynomialInProof_5 / 2) R.q' ∧
      ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 ∧ subalgebraInProof.bMembership p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ subalgebraInProof.bMembership p.1 ∧
      (Fintype.card R.cardCharZero : ℝ) * ((R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹) ≤ subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) / 2 ∧
      0 ≤ subalgebraInProof.bMembership p.1 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₀, hstalk⟩ := hF gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B
  refine ⟨max x₀ 3, fun subalgebraInProof R hx p => ?_⟩
  have hx0 : x₀ ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, hALeAdd, hHcardHstalk, hSd, -, -, hDLtQ, hcard, hSubgroupIdentity_2⟩ := hstalk subalgebraInProof R hx0
  obtain ⟨h4, hS', hTopEqLeTrans_2, hExpEqBy_20⟩ := hSd p
  haveI := subalgebraInProof.neZeroInProof
  have hZ1 : (1 : ℝ) ≤ R.Z := by linarith [R.hZBound]
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hTwoLeIdentity : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.two_le
  have ha := R.hANonneg
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := by linarith
  have hxpos : (0 : ℝ) < subalgebraInProof.x := by linarith
  have hSubalgebraIdentity_51 : subalgebraInProof.x ^ (120 : ℝ) ≤ subalgebraInProof.x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hSubalgebraEqRpowLeRpowOfExponentLe : subalgebraInProof.x ^ a ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hSubalgebraIdentity_18 : subalgebraInProof.x ^ (120 : ℝ) = subalgebraInProof.x ^ (120 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have hMapDivIdentity_2 : (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hPowEqOneLePow_50 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := one_le_pow₀ (by linarith)
  have hAevalIdentity_10 : (R.q₀ : ℝ) ^ 10 * subalgebraInProof.x ^ (120 : ℕ) ≤ R.Z := by
    calc (R.q₀ : ℝ) ^ 10 * subalgebraInProof.x ^ (120 : ℕ)
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * subalgebraInProof.x ^ (4 * (a + 30)) := by
          rw [← hSubalgebraIdentity_18]; exact mul_le_mul hMapDivIdentity_2 hSubalgebraIdentity_51 (by positivity) (by positivity)
      _ ≤ R.Z := R.hCardLeZ
  have hSubalgebraEqBy_7 : subalgebraInProof.x ^ a ≤ R.Z := by
    calc subalgebraInProof.x ^ a ≤ subalgebraInProof.x ^ (4 * (a + 30)) := hSubalgebraEqRpowLeRpowOfExponentLe
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * subalgebraInProof.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) (hPowEqOneLePow_50.trans hMapDivIdentity_2)
      _ ≤ R.Z := R.hCardLeZ
  have hLogNonneg : 0 < Real.log subalgebraInProof.x := Real.log_pos (by linarith)
  have differentiableOnEqExp : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have hSubalgebraEqUnfold_2 : 1 ≤ subalgebraInProof.mvPolynomialInProof_5 := Nat.one_le_ceil_iff.2 (by positivity)
  have hSubalgebraEqBy_44 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ 2 * subalgebraInProof.x ^ 3 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 by positivity)
    have hl2Impl : Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 2 := pow_le_pow_left₀ hLogNonneg.le differentiableOnEqExp 2
    have hm : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) = (⌈subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2⌉₊ : ℝ) := rfl
    have hSubEqMapSubEqOfLtLeft : (1 : ℝ) ≤ subalgebraInProof.x ^ 3 := one_le_pow₀ hx1
    nlinarith
  have hSubalgebraEqPowLePowRight_4 : subalgebraInProof.x ^ 3 ≤ subalgebraInProof.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have hSubalgebraEqPowLePowRight : subalgebraInProof.x ^ 8 ≤ subalgebraInProof.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have hPowEqBy_792 : (R.q₀ : ℝ) ^ 3 * 2 ≤ (R.q₀ : ℝ) ^ 10 := by
    have h7 : (2 : ℝ) ^ 7 ≤ (R.q₀ : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hTwoLeIdentity 7
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    rw [show (10 : ℕ) = 3 + 7 from rfl, pow_add]; nlinarith
  have hSubalgebraEqBy_42 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    have hValueNonneg_37 : (0 : ℝ) ≤ subalgebraInProof.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hPowEqBy_792 hValueNonneg_37]
  have hSubalgebraEqBy_28 : 2 * subalgebraInProof.x ^ 8 ≤ R.Z := by
    have hValueNonneg_37 : (0 : ℝ) ≤ subalgebraInProof.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hPowEqBy_792 hValueNonneg_37, one_le_pow₀ (M₀ := ℝ) (show (1:ℝ) ≤ R.q₀ by linarith) (n := 3)]
  have hSubalgebraEqBy : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ R.Z := by
    have : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hPowEqLeTrans_7 : R.Z ≤ R.Z ^ 3 := le_self_pow₀ hZ1 (by norm_num)
  have ncardInProof_6 := (R.pl p.1 p.2).mBound
  have realInProof_31 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have hq1Impl : (1 : ℝ) ≤ R.q₀ := by linarith
    rcases (R.mem_supp p.1).1 p.2 with ⟨-, h⟩ | h
    · have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h
      exact this.trans (pow_le_pow_right₀ hq1Impl (by norm_num))
    · have hQ : ((p.1.1.P : ℕ) : ℝ) ≤ R.q₀ := by
        have h1 : (p.1.1.P : ℕ) ≤ R.q₀ := by
          rw [h]; exact le_of_lt (lt_of_le_of_lt R.hQBound R.hLtInProof_5)
        exact_mod_cast h1
      exact hQ.trans (le_self_pow₀ hq1Impl (by norm_num))
  have hPosOfMulPosRightIdentity : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (p.1.1.P : ℕ))
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have hh : 0 < subalgebraInProof.h := lt_of_lt_of_le (pow_pos (by linarith) _) R.hGamLeSubalgebra
  have ha₀ : 0 < subalgebraInProof.a₀ := mul_pos hh hxpos
  have hβ : (R.L' p).g.β = subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show (R.L' p).g.β = R.β from R.hEqInProof_5 p.1 p.2, R.β_eq]; rfl
  have hbEq : subalgebraInProof.bMembership p.1 = subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have hSubalgebraIdentity_11 : 0 ≤ subalgebraInProof.bMembership p.1 := by rw [hbEq]; positivity
  have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have hSubalgebraEqBy_29 : (R.L' p).g.β ≤ subalgebraInProof.bMembership p.1 := by
    rw [hβ, hbEq]
    calc subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 3 ≤ subalgebraInProof.a₀ / ((p.1.1.P : ℕ) : ℝ) := div_le_div_of_nonneg_left ha₀.le hPosOfMulPosRightIdentity realInProof_31
      _ ≤ subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ / ((p.1.1.P : ℕ) : ℝ) := by
          gcongr; exact le_mul_of_one_le_left ha₀.le (by exact_mod_cast hSubalgebraEqUnfold_2)
  have hSubalgebraEqBy_32 : subalgebraInProof.bMembership p.1 ≤ ((R.L' p).A : ℝ) := by
    have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z := by
      show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
      rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]; rfl
    rw [hA, hβ, hbEq]
    calc subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ / ((p.1.1.P : ℕ) : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ := div_le_self (by positivity) hP1
      _ = (subalgebraInProof.mvPolynomialInProof_5 * (R.q₀ : ℝ) ^ 3) * (subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 3) := by field_simp
      _ ≤ R.Z * (subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hSubalgebraEqBy_42 (by positivity)
      _ = subalgebraInProof.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z := by ring
  refine ⟨fun X Xb hJU => ?_, ?_, hS', ?_, hSubalgebraEqBy_32, hSubalgebraEqBy_29, ?_, hSubalgebraIdentity_11⟩
  · have hd1Impl : (Fintype.card subalgebraInProof.w.D : ℝ) ≤ R.Z := by
      have hP := (R.pl p.1 p.2).pow_le
      have h5 : (Fintype.card subalgebraInProof.w.D : ℝ) < (5 : ℝ) ^ Fintype.card subalgebraInProof.w.D := by
        exact_mod_cast Nat.lt_pow_self (by norm_num)
      have h5' : (5 : ℝ) ^ Fintype.card subalgebraInProof.w.D ≤ ((p.1.1.P : ℕ) : ℝ) ^ Fintype.card subalgebraInProof.w.D :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ncardInProof_6) _
      linarith
    have hq0Impl : (0 : ℝ) < subalgebraInProof.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne subalgebraInProof.q)
    have hCastPosIdentity_2 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
    have hlq : 0 ≤ Real.log subalgebraInProof.q := by linarith [subalgebraInProof.hPowLeLog, sq_nonneg subalgebraInProof.x]
    have hLogEqBy_127 : Real.log subalgebraInProof.q ≤ R.Z := by
      have h2 : subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
      have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      have hq2Impl : (2 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := by linarith
      have h3 : 2 * subalgebraInProof.x ^ (120 : ℕ) ≤ (R.q₀ : ℝ) ^ 10 * subalgebraInProof.x ^ (120 : ℕ) :=
        mul_le_mul_of_nonneg_right hq2Impl (by positivity)
      linarith [subalgebraInProof.logBound_14]
    have hIZ : (subalgebraInProof.I : ℝ) ≤ R.Z := subalgebraInProof.bMembership_3.trans hSubalgebraEqBy_7
    have hτ1 : R.sc'.τ ≤ 1 := by
      have h1 := R.sc'.hPowBound_2
      have he := R.sc'.addLeLog
      have hT := R.sc'.tEqLeSelfPowLe
      have he0 := R.sc'.valuePos
      have h2 : R.sc'.e / R.sc'.T ≤ 1 := by
        rw [div_le_one (by linarith)]
        have : 1 / R.sc'.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have h3 : (R.sc'.e / R.sc'.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h2
      linarith
    have hLogIdentity_15 : Real.log R.q' ≤ Real.log subalgebraInProof.q ∨ Fintype.card subalgebraInProof.w.D = 0 := by
      rcases Nat.eq_zero_or_pos (Fintype.card subalgebraInProof.w.D) with h0 | h0
      · exact Or.inr h0
      · left
        apply Real.log_le_log hCastPosIdentity_2
        have hDifferentiableAtIdentity_7 : (Fintype.card subalgebraInProof.w.D : ℝ) * R.q' ≤ subalgebraInProof.q := by
          have h1 : R.sc'.τ * subalgebraInProof.q / 32 ≤ subalgebraInProof.q := by
            have := mul_le_mul_of_nonneg_right hτ1 hq0Impl.le
            linarith
          exact hDLtQ.trans h1
        have : (1 : ℝ) ≤ Fintype.card subalgebraInProof.w.D := by exact_mod_cast h0
        exact (le_mul_of_one_le_left hCastPosIdentity_2.le this).trans hDifferentiableAtIdentity_7
    have htop : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      unfold LocalResolutionData.top
      push_cast
      have hPowEqPowLePowRight_6 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ hZ1 (by norm_num)).trans (Nat.le_ceil _)
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 hPowEqPowLePowRight_6
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ (((R.L' p).P : ℕ) : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
          apply pow_le_pow_left₀ (Real.exp_pos 1).le
          have he := Real.exp_one_lt_d9
          have : (5 : ℝ) ≤ (((R.L' p).P : ℕ) : ℝ) := by exact_mod_cast ncardInProof_6
          linarith
    refine ⟨hSubalgebraEqUnfold_2, hSubalgebraEqBy, hJU, ?_, ?_, ?_, ?_, hALeAdd, hHcardHstalk, hDLtQ, ?_, hTopEqLeTrans_2⟩
    · show ((Fintype.card (Fin subalgebraInProof.I) : ℕ) : ℝ) ≤ R.Z ^ 3
      rw [Fintype.card_fin]; linarith
    · exact hcard.trans hPowEqLeTrans_7
    · exact hSubgroupIdentity_2.trans hPowEqLeTrans_7
    · show (Fintype.card (Fin subalgebraInProof.I) : ℝ) * Fintype.card subalgebraInProof.w.D * Real.log R.q' ≤ R.Z ^ 3
      simp only [Fintype.card_fin]
      rcases hLogIdentity_15 with h | h
      · have key : ∀ i ddImpl l l' z : ℝ, 0 ≤ i → 0 ≤ ddImpl → 0 ≤ l → l' ≤ l → i ≤ z → ddImpl ≤ z → l ≤ z →
            i * ddImpl * l' ≤ z ^ 3 := by
          intro i ddImpl l l' z hi hdd hl hll hFromSpecStalkEqContinuous hDistStrictBound hNormStrictBound
          have hz : 0 ≤ z := le_trans hi hFromSpecStalkEqContinuous
          have h1 : i * ddImpl * l' ≤ i * ddImpl * l := mul_le_mul_of_nonneg_left hll (mul_nonneg hi hdd)
          have h2 : i * ddImpl ≤ z * z := mul_le_mul hFromSpecStalkEqContinuous hDistStrictBound hdd hz
          have h3 : i * ddImpl * l ≤ z * z * z := mul_le_mul h2 hNormStrictBound hl (mul_nonneg hz hz)
          calc i * ddImpl * l' ≤ z * z * z := h1.trans h3
            _ = z ^ 3 := by ring
        exact key _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlq h hIZ hd1Impl hLogEqBy_127
      · have h0 : (Fintype.card subalgebraInProof.w.D : ℝ) = 0 := Nat.cast_eq_zero.2 h
        calc (subalgebraInProof.I : ℝ) * Fintype.card subalgebraInProof.w.D * Real.log R.q' = 0 := by rw [h0]; ring
          _ ≤ R.Z ^ 3 := pow_nonneg (zero_le_one.trans hZ1) 3
    · have h1 : ((subalgebraInProof.q * (R.L' p).Υ : ℕ) : ℝ) ≤ ((R.L' p).top : ℝ) := by
        push_cast; exact hExpEqBy_20.trans htop
      exact_mod_cast h1
  · obtain ⟨s1, s2, s3Impl⟩ := h4
    have hScInProof_26 : 5 ≤ (R.L' p).P := ncardInProof_6
    have hOneBound_29 : 1 ≤ (R.L' p).Υ := Nat.one_le_pow _ _ (by omega)
    refine ⟨?_, ?_, s3Impl⟩
    · have hPowEqLocalResolutionData : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast hOneBound_29
      have hq0Impl : (0 : ℝ) ≤ subalgebraInProof.q := Nat.cast_nonneg _
      rcases le_or_gt 0 ((R.L' p).sc.Y ^ subalgebraInProof.mvPolynomialInProof_5) with hY | hY
      · have : ((R.L' p).Υ : ℝ) ^ 2 ≤ ((R.L' p).Υ :    ℝ) ^ 4 := pow_le_pow_right₀ hPowEqLocalResolutionData (by norm_num)
        nlinarith
      · nlinarith [sq_nonneg ((R.L' p).Υ : ℝ)]
    · have hP1 : 1 ≤ (R.L' p).P := by omega
      calc (R.L' p).P ^ (subalgebraInProof.mvPolynomialInProof_5 / 2) * (R.L' p).Υ ^ 2 ≤ (R.L' p).P ^ subalgebraInProof.mvPolynomialInProof_5 * (R.L' p).Υ ^ 4 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (Nat.div_le_self _ _)) (Nat.pow_le_pow_right hOneBound_29 (by norm_num))
        _ ≤ subalgebraInProof.q := s2
  · have : (((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℕ) : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 := by exact_mod_cast Nat.div_le_self _ _
    change (((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℕ) : ℝ) ≤ R.Z ^ 3
    linarith
  · have hSubalgebraEqPowNonneg : subalgebraInProof.x ^ (-8 : ℝ) = (subalgebraInProof.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hxpos.le]; norm_cast
    have hAlgebraMapEqBy_3 : 0 < R.Z := by linarith
    change (Fintype.card R.cardCharZero : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹) ≤ _
    rw [hSubalgebraEqPowNonneg]
    calc (Fintype.card R.cardCharZero : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹)
        ≤ R.Z * (subalgebraInProof.bMembership p.1 * (R.Z ^ 2)⁻¹) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right hSubalgebraEqBy_29 (by positivity)) (by rw [hβ]; positivity)
            (by linarith)
      _ = subalgebraInProof.bMembership p.1 / R.Z := by field_simp
      _ ≤ subalgebraInProof.bMembership p.1 / (2 * subalgebraInProof.x ^ 8) := div_le_div_of_nonneg_left hSubalgebraIdentity_11 (by positivity) hSubalgebraEqBy_28
      _ = subalgebraInProof.bMembership p.1 * (subalgebraInProof.x ^ 8)⁻¹ / 2 := by field_simp

end ArtinLSeries.MemSuppDivLeSelfTheory

end
