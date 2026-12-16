module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
import P.GaloisReductionEstimates.EquivariantFamilies.SpanIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OrderDualCondition
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L}

theorem spanIdentity_4 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, IsPolarToInvariants (y i)) (hf : ∀ i, IsFixedByStabilizer (X i) (y i))
    {s : Finset ν} {i : ν} (hi : i ∉ s) : boxSum (insert i s) y = y i ⊞₂ boxSum s y := by
  have hI : MutuallyIndependent X := (iffCardSubmoduleIndep.mp hX).2
  haveI := w.toExt.isDense
  obtain ⟨K, hK, hIsIntegralIdentity, -⟩ := matrixConditionMembership (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  unfold boxSum
  rw [ILeSqrtOfSqLeTheory.foldrIdentity hK (List.Perm.map y (Finset.toList_insert hi))
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact hIsIntegralIdentity j)]
  rfl

theorem spanIdentity_26 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : Option ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o)) (y : Option ν → w.W.M.F) (hy : ∀ i, IsPolarToInvariants (y i))
    (hf : ∀ i, IsFixedByStabilizer (X i) (y i)) :
    boxSum Finset.univ y = y none ⊞₂ boxSum Finset.univ fun i => y (some i) := by
  have hI : MutuallyIndependent X := (iffCardSubmoduleIndep.mp hX).2
  haveI := w.toExt.isDense
  obtain ⟨K, hK, hIsIntegralIdentity, -⟩ := matrixConditionMembership (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hu : (Finset.univ : Finset (Option ν)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  rw [hu, spanIdentity_4 hX y hy hf (by simp), IndepIsDenseTheory.spanIdentity_7 hK Function.Embedding.some
    (fun i _ => hIsIntegralIdentity _)]
  rfl

theorem spanIdentity_75 {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν']
    {Γ : ν ⊕ ν' → Type} [∀ i, Fintype (Γ i)] {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o))
    (y : ν ⊕ ν' → w.W.M.F) (hy : ∀ i, IsPolarToInvariants (y i)) (hf : ∀ i, IsFixedByStabilizer (X i) (y i)) :
    boxSum Finset.univ y = (boxSum Finset.univ fun i => y (Sum.inl i)) ⊞₂ boxSum Finset.univ fun i => y (Sum.inr i) := by
  have hI : MutuallyIndependent X := (iffCardSubmoduleIndep.mp hX).2
  haveI := w.toExt.isDense
  obtain ⟨K, hK, hIsIntegralIdentity, -⟩ := matrixConditionMembership (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hmem : ∀ l : List (ν ⊕ ν'), (l.map y).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => exact hK.zero
    | cons a l ih => exact hK.box _ (hIsIntegralIdentity a) _ ih
  have hFilterIdentity_2 : ∀ (l : List (ν ⊕ ν')) (B : w.W.M.F), B ∈ K →
      (l.map y).foldr (· ⊞₂ ·) B = (l.map y).foldr (· ⊞₂ ·) 0 ⊞₂ B := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, ih]
      exact (RadialMetricAction.SmulBoxMatrixInfixlData.elimInProof hK (hIsIntegralIdentity a) (hmem l) hB).symm
  have permInProof_11 : (Finset.univ : Finset (ν ⊕ ν')).toList.Perm
      ((Finset.univ : Finset ν).toList.map Sum.inl ++ (Finset.univ : Finset ν').toList.map Sum.inr) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr ?_
    · refine List.Nodup.append ((Finset.nodup_toList _).map Sum.inl_injective)
        ((Finset.nodup_toList _).map Sum.inr_injective) ?_
      simp [List.Disjoint]
    · intro i; cases i <;> simp
  unfold boxSum
  rw [ILeSqrtOfSqLeTheory.foldrIdentity hK (List.Perm.map y permInProof_11)
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact hIsIntegralIdentity j)]
  rw [List.map_append, List.foldr_append, hFilterIdentity_2 _ _ (hmem _)]
  simp [List.map_map, Function.comp_def]

theorem matrixConditionSpan {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, IsPolarToInvariants (y i)) (hf : ∀ i, IsFixedByStabilizer (X i) (y i)) :
    IsPolarToInvariants (boxSum Finset.univ y) := by
  have hI : MutuallyIndependent X := (iffCardSubmoduleIndep.mp hX).2
  haveI := w.toExt.isDense
  obtain ⟨hN, -, -, -⟩ := matrixConditionEqDist (W := w.W) (Z' := fun _ : MixedSampleSpace => ()) hI
    (AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules hI.1)) (fun i => ZeroFreeHalfPlane.Field.QuantitativeImpl.ToExtLocTheory.submoduleMatrixMatrixCondition w.toSubmoduleMaskElimMaskData (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y) (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf i, hy i⟩)
    (y := 0) (y' := 0) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _)
  exact hN

theorem submoduleMatrixGtSpan {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, IsPolarToInvariants (y i)) (hf : ∀ i, IsFixedByStabilizer (X i) (y i)) :
    IsFixedByStabilizer (fun o i => X i o) (boxSum Finset.univ y) := by
  intro g hg
  rw [spanIdentity_2]
  refine spanIdentity fun i _ => ?_
  have key : moveVar g (X i) = X i :=
    congrArg (fun W : MixedSampleSpace → (∀ j, Γ j) => (fun v : (∀ j, Γ j) => v i) ∘ W) hg
  exact hf i g key

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
