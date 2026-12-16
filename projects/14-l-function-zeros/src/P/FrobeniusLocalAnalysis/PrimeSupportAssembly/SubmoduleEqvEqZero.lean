module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.SubalgebraGamPrimitiveElementData

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
  (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)

theorem locGt_16 {X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q} {Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'}
    (h : R.HaveISubalgebraCondition X Xb) : Loc fun o => ((fun k => X k o), fun b => Xb b o) := h.1

theorem locGt_12 {X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q} {Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'}
    (h : R.HaveISubalgebraCondition X Xb) : Loc fun o => fun k => R.submoduleExpIdentity_16 X Xb k o :=
  (R.locGt_16 h).comp fun v k => expIdentity_3 (subalgebraInProof.w.linearIndependentMemSubmodule 1) (v.1 k) (-lieLeNorm (subalgebraInProof.w.linearIndependentMemSubmodule 1) (v.2 (R.subalgebraInProof_18 k)))

theorem locGtExpIdentity_2 {X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q} {Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'}
    (h : R.HaveISubalgebraCondition X Xb) :
    Loc fun o => ((fun b => expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) (Q ^ R.r') (subalgebraInProof.w.submoduleInProof_5 1 (Xb b) o)), fun k => R.submoduleExpIdentity_16 X Xb k o) :=
  (R.locGt_16 h).comp fun v => ((fun b => expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) (Q ^ R.r') (lieLeNorm (subalgebraInProof.w.linearIndependentMemSubmodule 1) (v.2 b))),
    fun k => expIdentity_3 (subalgebraInProof.w.linearIndependentMemSubmodule 1) (v.1 k) (-lieLeNorm (subalgebraInProof.w.linearIndependentMemSubmodule 1) (v.2 (R.subalgebraInProof_18 k))))

theorem subalgebraEqZero_5 {X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q} {Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'}
    (h : R.HaveISubalgebraCondition X Xb) : (R.subalgebraInProof_13 X Xb).firstMoment = 0 :=
  IsPolarToInvariants.eNNRealLeBall (matrixCondition (R.locGt_12 h))

theorem valueEqZero_713 {X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q} {Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'}
    (h : R.HaveISubalgebraCondition X Xb) : (R.NumberFieldLamCondition X Xb).firstMoment = 0 :=
  IsPolarToInvariants.eNNRealLeBall (matrixCondition (R.locGtExpIdentity_2 h))

end ArtinLSeries.SubalgebraGamPrimitiveElementData

namespace ArtinLSeries.SubalgebraGamPrimitiveElementData

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
  (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)

theorem matrixConditionSpan_4 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {ι : Type} (s : Finset ι) (y : ι → w.W.M.F)
    (hy : ∀ i ∈ s, IsPolarToInvariants (y i)) : IsPolarToInvariants (boxSum s y) := by
  show IsPolarToInvariants ((s.toList.map y).foldr (· ⊞₂ ·) 0)
  have key : ∀ l : List ι, (∀ i ∈ l, IsPolarToInvariants (y i)) → IsPolarToInvariants ((l.map y).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      have := w.isDense
      exact ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.matrixCondition_3
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons]
      exact (Ext.isClosedMatrixCondition w.toSubmoduleMaskElimMaskData.toExt).2.1 _ _ (hl i List.mem_cons_self)
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

theorem artinLSeries_28 {X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q} {Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'}
    [NeZero subalgebraInProof.q] (h : R.HaveISubalgebraCondition X Xb) (k : R.cardCharZero) : IsUniformLocal (X k) := by
  have h1 : IsUniformLocal (pairVariables (fun o k => X k o) (fun o b => Xb b o)) := h
  exact (iffCardSubmoduleIndep.1 (ExportDependsOnTheory.submoduleSubmoduleHA h1)).1 k

theorem submoduleZModEqZero {X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q} {Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'}
    (h : R.HaveISubalgebraCondition X Xb) (hT : ∀ k, lamInProof subalgebraInProof.w R.sc' R.matrixInProof_11 R.B' subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k)))
    (hA : IntegralIdentityLogCondition subalgebraInProof.w R.sc' subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q) : (R.submoduleZMod_17 X).firstMoment = 0 := by
  have := subalgebraInProof.neZeroInProof
  apply IsPolarToInvariants.eNNRealLeBall
  exact matrixConditionSpan_4 subalgebraInProof.w _ _ fun k _ => R.ℛ.topInProof_2 (X k) (hT k) hA (R.artinLSeries_28 h k)

end ArtinLSeries.SubalgebraGamPrimitiveElementData

namespace ArtinLSeries.SubalgebraGamPrimitiveElementData

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
  (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)

theorem artinLSeries_64 {X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q} {Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'}
    [NeZero subalgebraInProof.q] (h : R.HaveISubalgebraCondition X Xb) (b : Fin subalgebraInProof.I) : IsUniformLocal (Xb b) := by
  have h1 : IsUniformLocal (pairVariables (fun o k => X k o) (fun o b => Xb b o)) := h
  exact (iffCardSubmoduleIndep.1 (ExportDependsOnTheory.submoduleHASubmodule h1)).1 b

theorem submoduleEqvEqZero {X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q} {Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'}
    (h : R.HaveISubalgebraCondition X Xb) (h1 : 1 ≤ subalgebraInProof.mvPolynomialInProof_5) (h2 : subalgebraInProof.mvPolynomialInProof_5 ≤ R.sc'.n) (hA : IntegralIdentityLogCondition subalgebraInProof.w R.sc' subalgebraInProof.mvPolynomialInProof_5 R.q')
    (p : R.supp) (v : Fin subalgebraInProof.I → LocalResolutionData.PrimesResLargeErrData L)
    (hvImpl : ∀ b, (R.L' p).SubringLocalResolutionDataCondition subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.bMembership p.1) (v b)) : (R.submoduleEqv p.1 p.2 v X Xb).firstMoment = 0 := by
  have := subalgebraInProof.neZeroInProof
  apply IsPolarToInvariants.eNNRealLeBall
  refine (Ext.isClosedMatrixCondition subalgebraInProof.w.toSubmoduleMaskElimMaskData.toExt).2.1 _ _ ?_ ((matrixCondition (R.locGt_12 h)).smul _)
  refine matrixConditionSpan_4 subalgebraInProof.w _ _ fun b _ => ?_
  have hT : lamInProof subalgebraInProof.w R.sc' R.matrixInProof_11 R.B' subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).coneAckMembershipNe (v b)) :=
    ⟨h1, h2, (R.L' p).g, (R.L' p).logBound, (R.L' p).hMulLeB, (hvImpl b).2.2.2.1⟩
  exact (R.ℛ.topInProof_2 (Xb b) hT hA (R.artinLSeries_64 h b)).smul _

end ArtinLSeries.SubalgebraGamPrimitiveElementData
