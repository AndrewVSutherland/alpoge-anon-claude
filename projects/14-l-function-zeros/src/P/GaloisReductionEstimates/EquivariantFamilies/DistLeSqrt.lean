module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0

variable (A : ArithmeticGaussianGeometry) {Γ Θ G : Type} [Fintype Γ] [Fintype Θ] [Fintype G] [AddCommGroup G]

theorem distLeSqrt_3 {B' : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Θ} {D : MixedSampleSpace → G}
    (hU : IsUniformLocal fun ω => (B' ω, Z ω, D ω)) (ι : Γ → G) {a a₂ : A.M.F} (ha : a.firstMoment = 0)
    (hfaImpl : IsFixedByStabilizer (pairVariables B' Z) a) (ha₂ : a₂.firstMoment = 0)
    (hSubmoduleMatrixGtAdd : IsFixedByStabilizer (pairVariables (fun ω => D ω + ι (B' ω)) Z) a₂) {e o : ℝ}
    (hd : dist (a ⊞₂ entropyFiltration A.toGaussianGeometry D) (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D) ≤ e)
    (hip : conePairing a (entropyFiltration A.toGaussianGeometry B') ≤ o) :
    dist (a ⊞₂ entropyFiltration A.toGaussianGeometry B')
        (projFixedByStabilizer Z (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (fun ω => D ω + ι (B' ω))) ⊞₂ entropyFiltration A.toGaussianGeometry B') ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (projFixedByStabilizer Z (a ⊞₂ entropyFiltration A.toGaussianGeometry B'))
        (projFixedByStabilizer Z (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (fun ω => D ω + ι (B' ω)))) ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (a ⊞₂ entropyFiltration A.toGaussianGeometry B') (projFixedByStabilizer Z (a ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry B') ≤
        2 * (e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B'))) := by
  classical
  set B2Impl : MixedSampleSpace → G := fun ω => D ω + ι (B' ω) with hB2
  have extInProof : IsUniformLocal (pairVariables (pairVariables B' Z) D) := submoduleIndep hU (Equiv.prodAssoc Γ Θ G).symm
  let e2 : Γ × Θ × G ≃ Γ × G × Θ :=
    { toFun := fun q => (q.1, q.2.2 + ι q.1, q.2.1)
      invFun := fun q => (q.1, q.2.2, q.2.1 - ι q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hU2Impl : IsUniformLocal (pairVariables B' (pairVariables B2Impl Z)) := submoduleIndep hU e2
  have hI1 : Indep (pairVariables B' Z) D := (indepIff.1 extInProof).2.2
  have hI2 : Indep B' (pairVariables B2Impl Z) := (indepIff.1 hU2Impl).2.2
  have hIndepEqMono_36 : Indep B' Z := hI2.mono (submoduleInjectiveSubmodule _) (submoduleInjective_2 _ _)
  have hIndepEqMono_26 : Indep B' B2Impl := hI2.mono (submoduleInjectiveSubmodule _) (submoduleInjective _ _)
  have hIndepEqMono_30 : Indep B' D := hI1.mono (submoduleInjective _ _) (submoduleInjectiveSubmodule _)
  have hlowerEq : Loc B' := hIndepEqMono_36.1
  have hderivLift : Loc D := hIndepEqMono_30.2.1
  have hLocIdentity_52 : Loc B2Impl := hIndepEqMono_26.2.1
  have hSqrt_10 : IsUniformLocal (pairVariables B' D) :=
    indepIff.2 ⟨submoduleSubmoduleHA (indepIff.1 extInProof).1, (indepIff.1 extInProof).2.1, hIndepEqMono_30⟩
  have hLocIdentity_54 : Loc (pairVariables B' D) := hSqrt_10.1
  have hf1 : IsDeterminedBy (pairVariables B' D) (pairVariables B2Impl B') := by
    intro ω ω' h
    simp only [hB2, pairVariables, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact ⟨h2, add_right_cancel h1⟩
  have hf2 : IsDeterminedBy (pairVariables B2Impl B') (pairVariables B' D) := by
    intro ω ω' h
    simp only [hB2, pairVariables, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [h1, h2], h1⟩
  have powBoundInProof_14 : IsPolarToInvariants (entropyFiltration A.toGaussianGeometry B') := matrixCondition hlowerEq
  have boundRange : IsPolarToInvariants (entropyFiltration A.toGaussianGeometry D) := matrixCondition hderivLift
  have n2Impl : IsPolarToInvariants (entropyFiltration A.toGaussianGeometry B2Impl) := matrixCondition hLocIdentity_52
  have specInProof_3 : IsFixedByStabilizer B' (entropyFiltration A.toGaussianGeometry B') := submoduleMatrix_3 hlowerEq
  have mvPolynomialLam : IsFixedByStabilizer D (entropyFiltration A.toGaussianGeometry D) := submoduleMatrix_3 hderivLift
  have f2 : IsFixedByStabilizer B2Impl (entropyFiltration A.toGaussianGeometry B2Impl) := submoduleMatrix_3 hLocIdentity_52
  have hSubmoduleMatrixEqSpec : IsFixedByStabilizer (pairVariables B' Z) (entropyFiltration A.toGaussianGeometry B') := specInProof_3.mono (submoduleInjective _ _)
  have hSubmoduleMatrixEqMono_13 : IsFixedByStabilizer (pairVariables B2Impl Z) (entropyFiltration A.toGaussianGeometry B2Impl) := f2.mono (submoduleInjective _ _)
  have sumLeMul : IsPolarToInvariants a := matrixCondition_2 ha
  have hMatrixConditionIdentity_49 : IsPolarToInvariants a₂ := matrixCondition_2 ha₂
  have casesZero : IsPolarToInvariants (a ⊞₂ entropyFiltration A.toGaussianGeometry B') := matrixCondition_2 (by rw [L2Filtration.addIdentity, ha, powBoundInProof_14.eNNRealLeBall, add_zero])
  have hMatrixConditionIdentity_34 : IsPolarToInvariants (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl) := matrixCondition_2 (by rw [L2Filtration.addIdentity, ha₂, n2Impl.eNNRealLeBall, add_zero])
  have fx : IsFixedByStabilizer (pairVariables B' Z) (a ⊞₂ entropyFiltration A.toGaussianGeometry B') := ENNRealIsDenseTheory.submoduleMatrixGt hfaImpl hSubmoduleMatrixEqSpec
  have hSubmoduleMatrixIdentity_52 : IsFixedByStabilizer (pairVariables B2Impl Z) (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl) := ENNRealIsDenseTheory.submoduleMatrixGt hSubmoduleMatrixGtAdd hSubmoduleMatrixEqMono_13
  have hu1 : (a ⊞₂ entropyFiltration A.toGaussianGeometry D) ⊞₂ entropyFiltration A.toGaussianGeometry B' =
      (a ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry D := by
    have := (distIdentity_2 hI1 sumLeMul powBoundInProof_14 casesZero hfaImpl hSubmoduleMatrixEqSpec mvPolynomialLam (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 D)).2.2
    simpa only [boxEqTop] using this
  obtain ⟨hFNotMemP, hMatrixIdentity_255⟩ := entropyFiltration_pair_and_orthogonal_of_indep (W := A.toGaussianGeometry) hIndepEqMono_30
  have hSqrt_35 : entropyFiltration A.toGaussianGeometry (pairVariables B' D) = entropyFiltration A.toGaussianGeometry B2Impl ⊞₂ entropyFiltration A.toGaussianGeometry B' := by
    rw [leAntisymmSetoidBoundEq hf1 hf2]; exact (entropyFiltration_pair_and_orthogonal_of_indep hIndepEqMono_26.symm).1
  have hv2Impl : a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D) =
      (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl) ⊞₂ entropyFiltration A.toGaussianGeometry B' := by
    have := (distIdentity_2 hI2.symm hMatrixConditionIdentity_49 n2Impl hMatrixConditionIdentity_34 hSubmoduleMatrixGtAdd hSubmoduleMatrixEqMono_13 (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 B') specInProof_3).2.2
    rw [hSqrt_35]; simpa only [boxEqTop, xIdentity] using this
  have hMatrixEqBy : conePairing (a ⊞₂ entropyFiltration A.toGaussianGeometry D) (entropyFiltration A.toGaussianGeometry B') = conePairing a (entropyFiltration A.toGaussianGeometry B') := by
    rw [boxMidIdentityEq]; exact IndepIsDenseTheory.matrixIdentity_51 hI1.symm boundRange mvPolynomialLam hfaImpl hSubmoduleMatrixEqSpec
  have hMatrixIdentity_6 : conePairing (entropyFiltration A.toGaussianGeometry B') a₂ = 0 := by
    have := IndepIsDenseTheory.matrixIdentity_51 hI2 powBoundInProof_14 specInProof_3 (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 (pairVariables B2Impl Z)) hSubmoduleMatrixGtAdd
    simpa only [boxEqTop, matrixEqZero_2] using this
  have hConstantZeroEqMulLeMulLeft : 0 ≤ radius (entropyFiltration A.toGaussianGeometry B') := dist_nonneg
  have hnB : radius (entropyFiltration A.toGaussianGeometry B') = Real.sqrt (H B') := by
    rw [← radius_sq_entropyFiltration_eq_entropy (W := A.toGaussianGeometry) hlowerEq, Real.sqrt_sq hConstantZeroEqMulLeMulLeft]
  have hnp : radius (entropyFiltration A.toGaussianGeometry (pairVariables B' D)) ^ 2 = H B' + H D := by
    rw [hFNotMemP, powEqMatrix, radius_sq_entropyFiltration_eq_entropy hlowerEq, radius_sq_entropyFiltration_eq_entropy hderivLift, hMatrixIdentity_255]; ring
  have hMatrixIdentity_95 : conePairing (entropyFiltration A.toGaussianGeometry D) (entropyFiltration A.toGaussianGeometry (pairVariables B' D)) = H D := by
    rw [matrixIdentity]; exact conePairing_eq_entropy_of_isDeterminedBy hLocIdentity_54 (submoduleInjective_2 _ _)
  have hMatrixIdentity_185 : conePairing (entropyFiltration A.toGaussianGeometry B') (entropyFiltration A.toGaussianGeometry (pairVariables B' D)) = H B' := by
    rw [matrixIdentity]; exact conePairing_eq_entropy_of_isDeterminedBy hLocIdentity_54 (submoduleInjective _ _)
  have hd' : dist (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D) (a ⊞₂ entropyFiltration A.toGaussianGeometry D) ≤ e := by rw [dist_comm]; exact hd
  have hlip : conePairing (entropyFiltration A.toGaussianGeometry B') (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D) ≤
      conePairing (entropyFiltration A.toGaussianGeometry B') (a ⊞₂ entropyFiltration A.toGaussianGeometry D) + Real.sqrt (H B') * e := by
    have h3 := (abs_le.1 (matrixLeDist_2 (entropyFiltration A.toGaussianGeometry B') (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D)
      (a ⊞₂ entropyFiltration A.toGaussianGeometry D))).2
    have h4 := mul_le_mul_of_nonneg_left hd' hConstantZeroEqMulLeMulLeft
    rw [hnB] at h3 h4
    linarith
  have hk : dist ((a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D) ⊞₂ entropyFiltration A.toGaussianGeometry B')
      (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D)) ^ 2 ≤ 2 * o + 2 * e * Real.sqrt (H B') := by
    have e1 := integrableOnEqIoi ((a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D) ⊞₂ entropyFiltration A.toGaussianGeometry B')
      (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D))
    have e2 := powEqMatrix (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D) (entropyFiltration A.toGaussianGeometry B')
    have e3Impl := powEqMatrix a₂ (entropyFiltration A.toGaussianGeometry D)
    have e4 := powEqMatrix a₂ (entropyFiltration A.toGaussianGeometry (pairVariables B' D))
    have e6 := radius_sq_entropyFiltration_eq_entropy (W := A.toGaussianGeometry) hderivLift
    have e7Impl := radius_sq_entropyFiltration_eq_entropy (W := A.toGaussianGeometry) hlowerEq
    have i1Impl := matrixBound (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D)) (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D) (entropyFiltration A.toGaussianGeometry B')
    have i2Impl := matrixBound (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D)) a₂ (entropyFiltration A.toGaussianGeometry D)
    have i3Impl := matrixBound (entropyFiltration A.toGaussianGeometry D) a₂ (entropyFiltration A.toGaussianGeometry (pairVariables B' D))
    have i4Impl := matrixBound (entropyFiltration A.toGaussianGeometry B') a₂ (entropyFiltration A.toGaussianGeometry (pairVariables B' D))
    have powBoundInProof_12 := ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.matrixIdentity_31 a₂ (entropyFiltration A.toGaussianGeometry (pairVariables B' D))
    have c1 := matrixIdentity ((a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D) ⊞₂ entropyFiltration A.toGaussianGeometry B') (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D))
    have c2 := matrixIdentity (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D)) a₂
    have c3Impl := matrixIdentity (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D)) (entropyFiltration A.toGaussianGeometry D)
    have ofNatCond := matrixIdentity (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D)) (entropyFiltration A.toGaussianGeometry B')
    have ofNatCond_2 := matrixIdentity (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D) (entropyFiltration A.toGaussianGeometry B')
    have dvdRflAlg := matrixIdentity (a ⊞₂ entropyFiltration A.toGaussianGeometry D) (entropyFiltration A.toGaussianGeometry B')
    have dvdRflMk := matrixIdentity a₂ (entropyFiltration A.toGaussianGeometry D)
    nlinarith
  have hd2Impl : dist ((a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D) ⊞₂ entropyFiltration A.toGaussianGeometry B')
      (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D)) ≤ Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hk)
  have hd1Impl : dist ((a ⊞₂ entropyFiltration A.toGaussianGeometry D) ⊞₂ entropyFiltration A.toGaussianGeometry B')
      ((a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D) ⊞₂ entropyFiltration A.toGaussianGeometry B') ≤ e := by
    have := distBound (a ⊞₂ entropyFiltration A.toGaussianGeometry D) (entropyFiltration A.toGaussianGeometry B') (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry D)
      (entropyFiltration A.toGaussianGeometry B')
    rw [dist_self, add_zero] at this
    exact this.trans hd
  have huv : dist ((a ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry D)
      (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D)) ≤ e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [← hu1]; exact (dist_triangle _ _ _).trans (add_le_add hd1Impl hd2Impl)
  have hP1 : projFixedByStabilizer (pairVariables B' Z) ((a ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry D) =
      a ⊞₂ entropyFiltration A.toGaussianGeometry B' := by
    rw [boxMidIdentityEq, projectionToBaseCongrMatrixEq hI1.symm (submoduleInjectiveSubmodule _) boundRange mvPolynomialLam fx, ENNRealIsDenseTheory.uIdentity_4 fx]
  have hP2 : projFixedByStabilizer (pairVariables B' Z) (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D)) =
      entropyFiltration A.toGaussianGeometry B' ⊞₂ projFixedByStabilizer Z (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl) := by
    rw [hv2Impl, boxMidIdentityEq, distBoundUIdentityEq hI2 (submoduleInjective_2 _ _) powBoundInProof_14 specInProof_3 hSubmoduleMatrixIdentity_52]
  have g1 : dist (a ⊞₂ entropyFiltration A.toGaussianGeometry B')
      (entropyFiltration A.toGaussianGeometry B' ⊞₂ projFixedByStabilizer Z (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := ENNRealIsDenseTheory.distBound_12 (pairVariables B' Z) ((a ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry D)
      (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry (pairVariables B' D))
    rw [hP1, hP2] at this
    exact this.trans huv
  have homogeneousInProof_4 : projFixedByStabilizer Z (entropyFiltration A.toGaussianGeometry B' ⊞₂ projFixedByStabilizer Z (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl)) =
      projFixedByStabilizer Z (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl) := by
    rw [projectionToBaseCongrMatrixEq hIndepEqMono_36 (submoduleInjectiveSubmodule Z) powBoundInProof_14 specInProof_3 (ENNRealIsDenseTheory.submoduleMatrix_11 Z _),
      ENNRealIsDenseTheory.uIdentity_4 (ENNRealIsDenseTheory.submoduleMatrix_11 Z _)]
  have g2 : dist (projFixedByStabilizer Z (a ⊞₂ entropyFiltration A.toGaussianGeometry B')) (projFixedByStabilizer Z (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := ENNRealIsDenseTheory.distBound_12 Z (a ⊞₂ entropyFiltration A.toGaussianGeometry B')
      (entropyFiltration A.toGaussianGeometry B' ⊞₂ projFixedByStabilizer Z (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl))
    rw [homogeneousInProof_4] at this
    exact this.trans g1
  rw [boxMidIdentityEq (projFixedByStabilizer Z (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl)) (entropyFiltration A.toGaussianGeometry B')]
  refine ⟨g1, g2, ?_⟩
  have h5 : dist (entropyFiltration A.toGaussianGeometry B' ⊞₂ projFixedByStabilizer Z (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl))
      (projFixedByStabilizer Z (a ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry B') ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [boxMidIdentityEq (entropyFiltration A.toGaussianGeometry B')]
    have := distBound (projFixedByStabilizer Z (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl)) (entropyFiltration A.toGaussianGeometry B')
      (projFixedByStabilizer Z (a ⊞₂ entropyFiltration A.toGaussianGeometry B')) (entropyFiltration A.toGaussianGeometry B')
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact g2)
  have h6Impl := dist_triangle (a ⊞₂ entropyFiltration A.toGaussianGeometry B')
    (entropyFiltration A.toGaussianGeometry B' ⊞₂ projFixedByStabilizer Z (a₂ ⊞₂ entropyFiltration A.toGaussianGeometry B2Impl))
    (projFixedByStabilizer Z (a ⊞₂ entropyFiltration A.toGaussianGeometry B') ⊞₂ entropyFiltration A.toGaussianGeometry B')
  linarith

end ArtinLSeries.MatrixDimDimData
