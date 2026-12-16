module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.FlatBlock
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.FieldIdentity
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AevalIdentity
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.HfH
public import P.GaloisReductionEstimates.UniformModularVariables.ToNNRealBound
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubmoduleEqvEqZero
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound5
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubmoduleMemSubring

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IPosFlatTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gamPrimitiveElementConstant_4 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p ∈ R.suppInProof_2, ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb → ∀ ν : Fin subalgebraInProof.N,
      haveI := subalgebraInProof.neZeroInProof
      ∑ τ, ∑ j ∈ Finset.range (R.L' p).intermediateFieldAlgebraicClosure, (R.L' p).localResolutionData_2 * (R.L' p).expInProof_12 j *
          ((R.r' : ℝ) * ((R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) - subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) / (4 * (Fintype.card R.cardCharZero : ℝ)) ≤
        (R.valuationSubringSubalgebra p.1).b (R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)))) subalgebraInProof.q (X (.inl ν)))
          ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hAevalEqDerivation⟩ := LocalResolutionData.sumMemRange_12 hH 2
  obtain ⟨cG, hGLeLam⟩ := LocalResolutionData.toNNRealBound_7 hH 3 2
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  obtain ⟨cBImpl, hB⟩ := MemSuppDivLeSelfTheory.fieldIdentity (L := L) β₀ A a K₀ Q cH
  obtain ⟨mvPolynomialBound, hC⟩ := MemSuppDivLeSelfTheory.aevalIdentity_4 hH 2 β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := Y'EqIPosTheory.submoduleMemSubring (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max cF cG) (max isAdicCompleteIdeal_2 cBImpl)) (max mvPolynomialBound cS), fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  have hcF : cF ≤ gamPrimitiveElementConstant_8 := le_trans (by simp) hc
  have rangeConst : cG ≤ gamPrimitiveElementConstant_8 := le_trans (by simp) hc
  obtain ⟨x₁, g₁⟩ := hA gamPrimitiveElementConstant_8 (le_trans (by simp) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, g₂⟩ := hB gamPrimitiveElementConstant_8 (le_trans (by simp) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₃, g₃⟩ := hC gamPrimitiveElementConstant_8 (le_trans (by simp) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₄, g₄⟩ := hS gamPrimitiveElementConstant_8 (le_trans (by simp) hc) gam_2 primitiveElementConstantImpl c B
  refine ⟨max (max x₁ x₂) (max x₃ x₄), fun subalgebraInProof R hx p hp X Xb hJU ν => ?_⟩
  haveI := subalgebraInProof.neZeroInProof
  obtain ⟨hFlatEqBy, -, -, -, -, -, elimInProof_182, hSubalgebraLeTrans, -, -, -, -⟩ := g₁ subalgebraInProof R (le_trans (by simp) hx)
  obtain ⟨hLinearIndependentGt, -, -, -, -, -, -, -⟩ := g₂ subalgebraInProof R (le_trans (by simp) hx) p
  obtain ⟨hSubalgebraIdentity_5, -⟩ := g₃ subalgebraInProof R (le_trans (by simp) hx) p
  obtain ⟨hnr, realInProof_42, hZModDistinct, hAdm, hSubalgebraEqUnfold_3, hSubEqBy, hra, hErrBound⟩ := g₄ subalgebraInProof R (le_trans (by simp) hx)
  have numInProof_6 : (R.L' p).P = Q := (Finset.mem_filter.1 hp).2
  have hLocalResolutionDataIdentity_2 : (R.L' p).SubringLamCondition cF := LocalResolutionData.SubringLamCondition.mono hcF (R.hZBound_2 p.1 p.2)
  have hLocalResolutionDataIdentity_5 : (R.L' p).SubringLamCondition cG := LocalResolutionData.SubringLamCondition.mono rangeConst (R.hZBound_2 p.1 p.2)
  have hβ : (R.L' p).g.β = R.β := R.hEqInProof_5 p.1 p.2
  have hZ1 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.hZBound
  have hfleImpl : ∀ τ j, (R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)) τ j ≤ subalgebraInProof.sc.n := fun τ j =>
    LocalResolutionData.finsuppIdentity_11 (hFlatEqBy p (R.subalgebraInProof_18 (.inl ν))) ⟨.inl ν, rfl⟩ τ j
  have topInProof_65 : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < (R.L' p).intermediateFieldAlgebraicClosure → y.2 < (R.L' p).intermediateFieldAlgebraicClosure →
      (R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)) x.1 x.2 ≠ 0 → (R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)) y.1 y.2 ≠ 0 →
      (R.L' p).logInProof_8 x = (R.L' p).logInProof_8 y → x = y := fun x y _ _ hx hy ht =>
    LocalResolutionData.xIdentity_76 (hFlatEqBy p (R.subalgebraInProof_18 (.inl ν))) ⟨.inl ν, rfl⟩ hx hy ht
  have hlowImpl : ∀ τ j, j < (R.L' p).intermediateFieldAlgebraicClosure → (R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)) τ j ≠ 0 →
      (R.r' : ℝ) * (R.L' p).expInProof_12 j ≤ subalgebraInProof.spanInsert_2 := fun τ j _ hf =>
    (mul_le_mul_of_nonneg_left
      (FloorEqZeroCsInfLeTheory.subalgebraBound_9 R p (hFlatEqBy p (R.subalgebraInProof_18 (.inl ν))) ⟨.inl ν, rfl⟩ τ j hf)
      (Nat.cast_nonneg _)).trans hra
  have hSubalgebraIdentity_35 : subalgebraInProof.spanInsert_2 ≤ (R.L' p).g.β * (R.L' p).Z := by rw [hβ]; exact hSubEqBy
  have hnn : subalgebraInProof.sc.n ≤ (R.L' p).sc.n := by
    show subalgebraInProof.sc.n ≤ R.sc'.n
    rw [R.n'_eq]; exact_mod_cast hZModDistinct.trans (Nat.le_ceil _)
  have hSubalgebraIdentity_50 : (R.L' p).MatrixPosCardBitsData subalgebraInProof.sc.n ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)))) subalgebraInProof.q :=
    ⟨subalgebraInProof.sc.nBound, hnn, hZModDistinct, LocalResolutionData.IsGaloisNeZeroTheory_2.subringIdealInclusion (R.L' p) hfleImpl, hAdm⟩
  have hTopIdentity_3 : (subalgebraInProof.q : ℝ) * (R.L' p).Υ ≤ Real.exp ((R.L' p).Z ^ 2) := (elimInProof_182 p).2.2.2
  have hX : IsUniformLocal (X (.inl ν)) := R.artinLSeries_28 hJU _
  have hF := hAevalEqDerivation (R.L' p) hLocalResolutionDataIdentity_2 subalgebraInProof.sc.n R.r' subalgebraInProof.q ((R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν))) subalgebraInProof.spanInsert_2 (X (.inl ν))
    subalgebraInProof.sc.nBound hnr realInProof_42 hfleImpl topInProof_65 hlowImpl hSubalgebraIdentity_35 hSubalgebraIdentity_50 (hSubalgebraLeTrans p hp) hTopIdentity_3 hX
  have htA : subalgebraInProof.spanInsert_2 ≤ ((R.L' p).A : ℝ) := hSubalgebraIdentity_35.trans (Real.le_coe_toNNReal _)
  have hdvd : (R.L' p).P ^ R.r' ∣ R.q' := by rw [numInProof_6]; exact dvd_mul_right _ _
  have hPowEqLeSelfPow_35 : (R.r' : ℝ) ≤ (R.L' p).Z ^ 3 := realInProof_42.trans (le_self_pow₀ hZ1 (by norm_num))
  have hG := (hGLeLam (R.L' p) hLocalResolutionDataIdentity_5 R.subalgebraInProof_18 subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q R.q' X Xb (hLinearIndependentGt X Xb hJU) R.r' subalgebraInProof.spanInsert_2 hSubalgebraEqUnfold_3 htA hdvd hPowEqLeSelfPow_35
    ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)))) (.inl ν) (hSubalgebraIdentity_5 (.inl ν))).1
  have linkInProof_3 : (R.L' p).submoduleInProof_159 R.subalgebraInProof_18 ((R.L' p).P ^ R.r') X Xb = R.NumberFieldLamCondition X Xb := by rw [numInProof_6]; rfl
  have key : (R.valuationSubringSubalgebra p.1).b (R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)))) subalgebraInProof.q (X (.inl ν)))
        ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) =
      (R.L' p).S.b ((R.L' p).ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S (.inl ν)))) subalgebraInProof.q (X (.inl ν)))
        ((R.L' p).S.isUnitIffEval (subalgebraInProof.spanInsert_2.toNNReal • (R.L' p).submoduleInProof_159 R.subalgebraInProof_18 ((R.L' p).P ^ R.r') X Xb)) := by
    rw [linkInProof_3]; rfl
  have hErrLePow : (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ + (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
      subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) / (4 * (Fintype.card R.cardCharZero : ℝ)) := by
    rw [hβ]; show R.β * (R.Z ^ 2)⁻¹ + R.β * (R.Z ^ 2)⁻¹ ≤ _; linarith
  rw [key]
  linarith

end ArtinLSeries.IPosFlatTheory

end
