module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ValueEqZero
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.SuppRpowNonnegTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityBound_4 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ v : R.supp → Fin subalgebraInProof.I → LocalResolutionData.PrimesResLargeErrData L, (∀ p b, (R.L' p).SubringLocalResolutionDataCondition subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.bMembership p.1) (v p b)) →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      ∀ p ∈ R.suppInProof_2, subalgebraInProof.spanInsert_2 * R.cardSubalgebra - subalgebraInProof.spanInsert_2 * subalgebraInProof.x ^ (-8 : ℝ) ≤
        (R.valuationSubringSubalgebra p.1).b (R.subalgebraInProof_13 X Xb) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun gamPrimitiveElementConstant_8 _ gam_2 primitiveElementConstantImpl c B => ⟨1, fun subalgebraInProof R hx v _ X Xb hU p _ => ?_⟩⟩
  haveI := subalgebraInProof.neZeroInProof
  have hZ0 : (0 : ℝ) < R.Z := by linarith [R.hZBound]
  have hh : 0 < subalgebraInProof.h := lt_of_lt_of_le (by positivity) R.hGamLeSubalgebra
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have ht : 0 ≤ subalgebraInProof.spanInsert_2 := by unfold QuantitativeNeZeroStartScData.spanInsert_2 QuantitativeNeZeroStartScData.a₀; positivity
  let e : (R.cardCharZero → expIdentity subalgebraInProof.w.D subalgebraInProof.q) × (Fin subalgebraInProof.I → expIdentity subalgebraInProof.w.D R.q') ≃
      (R.cardCharZero → expIdentity subalgebraInProof.w.D subalgebraInProof.q) × (Fin subalgebraInProof.I → expIdentity subalgebraInProof.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) subalgebraInProof.q (-lieLeNorm (subalgebraInProof.w.linearIndependentMemSubmodule 1) (z.2 (R.subalgebraInProof_18 k))), z.2)
      invFun := fun z => (fun k => z.1 k - expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) subalgebraInProof.q (-lieLeNorm (subalgebraInProof.w.linearIndependentMemSubmodule 1) (z.2 (R.subalgebraInProof_18 k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have hU' : IsUniformLocal fun o => ((fun k => X k o), fun b => Xb b o) := hU
  have hUe : IsUniformLocal (pairVariables (fun o k => R.submoduleExpIdentity_16 X Xb k o) (fun o b => Xb b o)) := submoduleIndep hU' e
  have hSuppLogBound : IsUniformLocal (fun o k => R.submoduleExpIdentity_16 X Xb k o) := submoduleSubmoduleHA hUe
  have hL2 : Loc (fun o => ((fun b => expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) (Q ^ R.r') (subalgebraInProof.w.submoduleInProof_5 1 (Xb b) o)),
      fun k => R.submoduleExpIdentity_16 X Xb k o)) := by
    obtain ⟨I, hI⟩ := hU'.1
    refine ⟨I, fun ω ω' hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hI hω)
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have eqnsInProof_3 : ∀ b, Xb b ω = Xb b ω' := fun b => congrFun h2 b
    simp only [SubalgebraGamPrimitiveElementData.submoduleExpIdentity_16, ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleSubfieldZMod, ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, hX, eqnsInProof_3]
  have hSubalgebraEqMatrixCondition : (R.subalgebraInProof_13 X Xb).firstMoment = 0 := (matrixCondition hSuppLogBound.1).eNNRealLeBall
  have hSubalgebraIdentity_38 : (subalgebraInProof.spanInsert_2.toNNReal • R.NumberFieldLamCondition X Xb).firstMoment = 0 := by
    rw [L2Filtration.mulIdentity_2]
    unfold SubalgebraGamPrimitiveElementData.NumberFieldLamCondition
    rw [(matrixCondition hL2).eNNRealLeBall, mul_zero]
  have hb := ((R.valuationSubringSubalgebra p.1).surjectiveIffValuation.matrixEqDist (R.subalgebraInProof_13 X Xb) (subalgebraInProof.spanInsert_2.toNNReal • R.NumberFieldLamCondition X Xb)).1
  have hip : conePairing (R.subalgebraInProof_13 X Xb) (R.NumberFieldLamCondition X Xb) = R.cardSubalgebra := by
    rw [matrixIdentity]
    unfold SubalgebraGamPrimitiveElementData.NumberFieldLamCondition SubalgebraGamPrimitiveElementData.subalgebraInProof_13
    rw [conePairing_eq_entropy_of_isDeterminedBy hL2 (submoduleInjective_2 (fun o b => expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) (Q ^ R.r') (subalgebraInProof.w.submoduleInProof_5 1 (Xb b) o))
      (fun o k => R.submoduleExpIdentity_16 X Xb k o)), logIdentity_4 hSuppLogBound]
    unfold SubalgebraGamPrimitiveElementData.cardSubalgebra
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  rw [ZeroFreeHalfPlane.xIdentity_3 hSubalgebraEqMatrixCondition, ZeroFreeHalfPlane.xIdentity_3 hSubalgebraIdentity_38, matrixIdentity_2, hip, Real.coe_toNNReal _ ht] at hb
  have hSubalgebraEqPowNonneg : 0 ≤ subalgebraInProof.spanInsert_2 * subalgebraInProof.x ^ (-8 : ℝ) := mul_nonneg ht (Real.rpow_nonneg hx0.le _)
  show subalgebraInProof.spanInsert_2 * R.cardSubalgebra - subalgebraInProof.spanInsert_2 * subalgebraInProof.x ^ (-8 : ℝ) ≤
    (R.valuationSubringSubalgebra p.1).surjectiveIffValuation.b (R.subalgebraInProof_13 X Xb) ((R.valuationSubringSubalgebra p.1).surjectiveIffValuation.isUnitIffEval (subalgebraInProof.spanInsert_2.toNNReal • R.NumberFieldLamCondition X Xb))
  linarith

end ArtinLSeries.SuppRpowNonnegTheory
