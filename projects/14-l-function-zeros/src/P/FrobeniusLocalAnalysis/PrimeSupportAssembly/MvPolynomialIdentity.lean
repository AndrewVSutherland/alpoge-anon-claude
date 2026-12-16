module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.UnivEqSum
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.FieldIdentity
public import P.GaloisReductionEstimates.UniformModularVariables.ToNNRealBound
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IPosFlatTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mvPolynomialIdentity_6 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p ∈ R.suppInProof_2, ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb → ∀ bi : Fin subalgebraInProof.I × Fin R.evalIdentity_12,
      haveI := subalgebraInProof.neZeroInProof;
      -(subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) / (2 * (Fintype.card R.cardCharZero : ℝ))) ≤
        (R.valuationSubringSubalgebra p.1).b (R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S (.inr bi)))) subalgebraInProof.q (X (.inr bi)))
          ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  obtain ⟨hFieldIdentity_14, hLinearIndependentGt⟩ := MemSuppDivLeSelfTheory.fieldIdentity (L := L) β₀ A a K₀ Q cH
  obtain ⟨algebraMapInProof, hL⟩ := LocalResolutionData.toNNRealBound_7 hH 3 3
  refine ⟨max (max cF hFieldIdentity_14) algebraMapInProof, fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨algebraMapIdentity_13, equivFinInProof⟩ := hF gamPrimitiveElementConstant_8 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨hLeTransLeMaxRight_2, hLeTransLeMaxRight⟩ := hLinearIndependentGt gamPrimitiveElementConstant_8 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) gam_2 primitiveElementConstantImpl c B
  refine ⟨max (max algebraMapIdentity_13 hLeTransLeMaxRight_2) 1, fun subalgebraInProof R hx p hp X Xb hJU bi => ?_⟩
  haveI := subalgebraInProof.neZeroInProof
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hx0 : max algebraMapIdentity_13 hLeTransLeMaxRight_2 ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hx
  obtain ⟨hFlatEqBy, hCoeffInProof_12, -, -, -, -, -, hEquivFinSubalgebra, -, -, -, -⟩ := equivFinInProof subalgebraInProof R (le_trans (le_max_left _ _) hx0)
  obtain ⟨hClosedBallCons, -, -, -, -, -, hCardIdentity_24, -⟩ := hLeTransLeMaxRight subalgebraInProof R (le_trans (le_max_right _ _) hx0) p
  have hLinearIndependentGt := hClosedBallCons X Xb hJU
  set E : LocalResolutionData L := R.L' p with hE
  have epInProof_3 : E.SubringLamCondition gamPrimitiveElementConstant_8 := R.hZBound_2 p.1 p.2
  have hP : E.P = Q := (Finset.mem_filter.mp hp).2
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast R.primeInProof_3.one_lt.le
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) R.hZBound
  have hh : 0 ≤ subalgebraInProof.h := le_trans (pow_nonneg (by linarith [R.hZBound]) _) R.hGamLeSubalgebra
  have ha₀ : 0 ≤ subalgebraInProof.a₀ := by unfold QuantitativeNeZeroStartScData.a₀; exact mul_nonneg hh (by linarith)
  have hSumMemRange_6 : ∀ (b : Fin subalgebraInProof.I) τ u, ∑ i ∈ Finset.range (E.intermediateFieldAlgebraicClosure + 1), ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b},
      R.S k.1 (E.frameInProof ^ i * τ) (u + i * Real.log E.P) ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 := by
    intro b τ u
    have := hCoeffInProof_12 p b τ u
    simpa only [SInfNonnegSumSubtypeTheory.univEqSum_2 R.subalgebraInProof_18 b] using this
  have hMvPolynomialNonneg : (0 : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 / 2 := by positivity
  have hfleImpl : ∀ τ j, E.flat subalgebraInProof.a₀ (R.S (.inr bi)) τ j ≤ subalgebraInProof.mvPolynomialInProof_5 := fun τ j => by
    have h1 : (E.flat subalgebraInProof.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 / 2 :=
      SInfNonnegSumSubtypeTheory.flatLeM_2 (hFlatEqBy p (R.subalgebraInProof_18 (.inr bi))) hMvPolynomialNonneg (hSumMemRange_6 (R.subalgebraInProof_18 (.inr bi))) ⟨.inr bi, rfl⟩ τ j
    have h2 : (E.flat subalgebraInProof.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 := by
      linarith [show (0 : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 from Nat.cast_nonneg _]
    exact_mod_cast h2
  obtain ⟨hm1, realInProof_34, -, -, -, -, -, hAdm, -⟩ := id hLinearIndependentGt
  have hSubalgebraIdentity_5 : E.MatrixPosCardBitsData subalgebraInProof.mvPolynomialInProof_5 (E.idealInclusion (E.flat subalgebraInProof.a₀ (R.S (.inr bi)))) subalgebraInProof.q :=
    ⟨hm1, by exact_mod_cast le_trans realInProof_34 R.hZLeSc, realInProof_34, LocalResolutionData.IsGaloisNeZeroTheory_2.subringIdealInclusion E hfleImpl, hAdm⟩
  have hTwoLeIdentity : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.two_le
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hPowEqBy_235 : 2 * (R.q₀ : ℝ) ^ 3 * subalgebraInProof.x ^ 2 ≤ E.Z := by
    have h1 : 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
      calc 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) * (R.q₀ : ℝ) ^ 3 := by gcongr
        _ = (R.q₀ : ℝ) ^ (3 + 1) := by ring
        _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.hANonneg])
    have h3 := R.hCardLeZ
    calc 2 * (R.q₀ : ℝ) ^ 3 * subalgebraInProof.x ^ 2
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * subalgebraInProof.x ^ (4 * (a + 30)) := by
          gcongr
      _ ≤ E.Z := h3
  have hβ : E.g.β = subalgebraInProof.h * subalgebraInProof.x / (R.q₀ : ℝ) ^ 3 := by rw [← R.β_eq]; exact R.hEqInProof_5 p.1 p.2
  have hSubalgebraEqUnfold_3 : 0 ≤ subalgebraInProof.spanInsert_2 := by unfold QuantitativeNeZeroStartScData.spanInsert_2; positivity
  have hSubalgebraEqBy_26 : subalgebraInProof.spanInsert_2 ≤ (E.A : ℝ) := by
    unfold LocalResolutionData.A
    rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]
    unfold QuantitativeNeZeroStartScData.spanInsert_2 QuantitativeNeZeroStartScData.a₀
    rw [hβ]
    have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hq3]
    have := mul_le_mul_of_nonneg_left hPowEqBy_235 (mul_nonneg hh (by linarith : (0 : ℝ) ≤ subalgebraInProof.x))
    nlinarith [this]
  have hdvd : E.P ^ R.r' ∣ R.q' := by
    rw [hP]; unfold SubalgebraGamPrimitiveElementData.q'; exact Dvd.intro _ rfl
  have realInProof_42 : (R.r' : ℝ) ≤ E.Z ^ 3 := by
    have hS := (hEquivFinSubalgebra p hp).2.1
    rw [hP] at hS
    have hOneBound_29 : 1 ≤ E.Υ ^ 4 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
    have hQq : (Q : ℝ) ^ R.r' ≤ subalgebraInProof.q := by
      have : Q ^ R.r' ≤ subalgebraInProof.q := le_trans (Nat.le_mul_of_pos_right _ hOneBound_29) hS
      exact_mod_cast this
    have hLogLePow_12 : 1 ≤ Real.log Q := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      have : (5 : ℝ) ≤ Q := by exact_mod_cast R.hQBound_2
      linarith
    have hr : (R.r' : ℝ) ≤ 2 * subalgebraInProof.x ^ 2 := by
      have h1 : (R.r' : ℝ) * Real.log Q ≤ Real.log subalgebraInProof.q := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hQq
      have h2 := subalgebraInProof.logBound_14
      nlinarith [Nat.cast_nonneg (α := ℝ) R.r']
    have h4 : 2 * subalgebraInProof.x ^ 2 ≤ E.Z := by
      have h := one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ R.q₀)
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg subalgebraInProof.x)]
    calc (R.r' : ℝ) ≤ E.Z := le_trans hr h4
      _ ≤ E.Z ^ 3 := le_self_pow₀ hZ1 (by norm_num)
  have hLamIdentity_4 := (hL E (epInProof_3.mono (le_trans (le_max_right _ _) hc)) R.subalgebraInProof_18 subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q R.q' X Xb (hClosedBallCons X Xb hJU)
    R.r' subalgebraInProof.spanInsert_2 hSubalgebraEqUnfold_3 hSubalgebraEqBy_26 hdvd realInProof_42 (E.idealInclusion (E.flat subalgebraInProof.a₀ (R.S (.inr bi)))) (.inr bi) hSubalgebraIdentity_5).2
  have hMap_2 : E.submoduleInProof_159 R.subalgebraInProof_18 (E.P ^ R.r') X Xb = R.NumberFieldLamCondition X Xb := by rw [hP]; rfl
  rw [hMap_2] at hLamIdentity_4
  have hNeInProof : (0 : ℝ) < (Fintype.card R.cardCharZero : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨.inr bi⟩)
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hTopIdentity_13 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ E.Z := (id hLinearIndependentGt).2.1
  have hbEq : subalgebraInProof.bMembership p.1 ≤ E.Z * subalgebraInProof.a₀ := by
    unfold QuantitativeNeZeroStartScData.bMembership
    have hPQ : ((p.1.1.P : ℕ) : ℝ) = Q := by exact_mod_cast hP
    rw [hPQ, div_le_iff₀ (by linarith)]
    calc (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * subalgebraInProof.a₀ ≤ E.Z * subalgebraInProof.a₀ := mul_le_mul_of_nonneg_right hTopIdentity_13 ha₀
      _ ≤ E.Z * subalgebraInProof.a₀ * Q := le_mul_of_one_le_right (mul_nonneg hZ0.le ha₀) hQ1Impl
  have hSubalgebraEqPowNonneg : 0 ≤ subalgebraInProof.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
  have hErrBound : E.g.β * (E.Z ^ 3)⁻¹ ≤ subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) / (2 * (Fintype.card R.cardCharZero : ℝ)) := by
    have k1Impl : E.g.β * (E.Z ^ 2)⁻¹ ≤ subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) / 2 / (Fintype.card R.cardCharZero : ℝ) := by
      rw [le_div_iff₀ hNeInProof]; linarith [hCardIdentity_24]
    have k2Impl : E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := by ring
    have k4 : subalgebraInProof.bMembership p.1 / E.Z ≤ subalgebraInProof.I * subalgebraInProof.a₀ := by
      rw [div_le_iff₀ hZ0]
      nlinarith [le_mul_of_one_le_left ha₀ hI, mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha₀ hI) hZ0.le]
    have k5 : 0 ≤ subalgebraInProof.x ^ (-8 : ℝ) / (2 * (Fintype.card R.cardCharZero : ℝ)) := by positivity
    calc E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := k2Impl
      _ ≤ subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) / 2 / (Fintype.card R.cardCharZero : ℝ) / E.Z := div_le_div_of_nonneg_right k1Impl hZ0.le
      _ = subalgebraInProof.bMembership p.1 / E.Z * (subalgebraInProof.x ^ (-8 : ℝ) / (2 * (Fintype.card R.cardCharZero : ℝ))) := by ring
      _ ≤ subalgebraInProof.I * subalgebraInProof.a₀ * (subalgebraInProof.x ^ (-8 : ℝ) / (2 * (Fintype.card R.cardCharZero : ℝ))) := mul_le_mul_of_nonneg_right k4 k5
      _ = subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) / (2 * (Fintype.card R.cardCharZero : ℝ)) := by ring
  have hR : E.S = R.valuationSubringSubalgebra p.1 := rfl
  have hℛ : E.ℛ = R.ℛ := rfl
  rw [hR, hℛ] at hLamIdentity_4
  exact le_trans (neg_le_neg hErrBound) hLamIdentity_4

end ArtinLSeries.IPosFlatTheory

end
