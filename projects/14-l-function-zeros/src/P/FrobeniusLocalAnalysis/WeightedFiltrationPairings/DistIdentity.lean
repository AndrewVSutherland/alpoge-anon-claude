module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
import P.GaloisReductionEstimates.EquivariantFamilies.SpanIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L}

theorem spanIdentity_46 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, IsPolarToInvariants (y i)) (hf : ∀ i, IsFixedByStabilizer (X i) (y i))
    {ν' : Type} [Fintype ν'] (e : ν' ≃ ν) : boxSum Finset.univ (y ∘ e) = boxSum Finset.univ y := by
  have hI : MutuallyIndependent X := (iffCardSubmoduleIndep.mp hX).2
  haveI := w.toExt.isDense
  obtain ⟨K, hK, hIsIntegralIdentity, -⟩ := matrixConditionMembership (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hm := hK.spanIdentity_7 e.toEmbedding (t := Finset.univ) (u := y) (fun i _ => hIsIntegralIdentity (e i))
  rw [Finset.map_univ_equiv] at hm
  exact hm.symm


theorem matrixIdentity_40 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, IsPolarToInvariants (y i)) (hy' : ∀ i, IsPolarToInvariants (y' i))
    (hf : ∀ i, IsFixedByStabilizer (X i) (y i)) (hf' : ∀ i, IsFixedByStabilizer (X i) (y' i)) :
    conePairing (boxSum Finset.univ y) (boxSum Finset.univ y') = ∑ i, conePairing (y i) (y' i) := by
  have hI : MutuallyIndependent X := (iffCardSubmoduleIndep.mp hX).2
  haveI := w.toExt.isDense
  obtain ⟨-, -, hip, -⟩ := matrixConditionEqDist (W := w.W) (Z' := fun _ : MixedSampleSpace => ()) hI
    (AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules hI.1)) (fun i => ZeroFreeHalfPlane.Field.QuantitativeImpl.ToExtLocTheory.submoduleMatrixMatrixCondition w.toSubmoduleMaskElimMaskData (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y') (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)
    (y := 0) (y' := 0) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _)
  simpa [conePairing] using hip


theorem distIdentity_92 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, IsPolarToInvariants (y i)) (hy' : ∀ i, IsPolarToInvariants (y' i))
    (hf : ∀ i, IsFixedByStabilizer (X i) (y i)) (hf' : ∀ i, IsFixedByStabilizer (X i) (y' i)) :
    dist (boxSum Finset.univ y) (boxSum Finset.univ y') ^ 2 = ∑ i, dist (y i) (y' i) ^ 2 :=
  ZeroFreeHalfPlane.Field.QuantitativeImpl.distIdentity_25 w.toSubmoduleMaskElimMaskData (iffCardSubmoduleIndep.mp hX).2 y y' (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)


end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
