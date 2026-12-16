module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L)

namespace ToFinsetConsBiUnionInsertTheory

def aevalIffEvalIff_2 (ξ : ℝ≥0) (x : PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex := if ξ = 0 then PartitionPath.zero else x.dilate (ξ : ℝ)

variable {K : Type} [Field K] (M : GaussianGeometry K)

theorem unfoldScaleEq (ξ : ℝ≥0) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) : M.F (aevalIffEvalIff_2 ξ x) = ξ • M.F x := by
  unfold aevalIffEvalIff_2
  split_ifs with hξ
  · subst hξ
    rw [M.valueEqZero_25, RadialMetricAction.valueEqZero_3]
  · exact M.scale ξ x hξ hx

theorem unfoldAevalIff (ξ : ℝ≥0) {x : PartitionPath MixedAlphabetIndex} {J : Finset MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hJImpl : x.IsFiltrationOn J) :
    (aevalIffEvalIff_2 ξ x).IsFinitelySupportedFiltration ∧ (aevalIffEvalIff_2 ξ x).IsFiltrationOn J := by
  unfold aevalIffEvalIff_2
  split_ifs with hξ
  · exact ⟨aevalIffImpMap.zero, PartitionPath.aevalIff_6⟩
  · have h0 : (0 : ℝ) < (ξ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hξ)
    exact ⟨aevalIffImpMap.scale hx h0, hJImpl.evalIff h0⟩

theorem foldrIdentity_4 {ι : Type} (g : renamingGroup MixedAlphabetIndex) (l : List ι) (v : ι → M.M.F) :
    (l.map fun i => g • v i).foldr (· ⊞₂ ·) 0 = g • (l.map v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.foldr_nil, GaussianGeometry.arithmeticActionLeftMulMatrix, M.existsFilter]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    simp only [GaussianGeometry.arithmeticActionLeftMulMatrix]
    rw [M.subgroupEquivNatAbsEq_2]

theorem toFinsetIdentity_3 {ι : Type} [DecidableEq ι] (I : ι → Finset MixedAlphabetIndex) (l : List ι) (x : ι → PartitionPath MixedAlphabetIndex) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).IsFinitelySupportedFiltration ∧ (x i).IsFiltrationOn (I i)) :
    (PartitionPath.listSum (l.map x)).IsFinitelySupportedFiltration ∧ (PartitionPath.listSum (l.map x)).IsFiltrationOn (l.toFinset.biUnion I) ∧
      (l.map fun i => M.F (x i)).foldr (· ⊞₂ ·) 0 = M.F (PartitionPath.listSum (l.map x)) := by
  induction l with
  | nil => exact ⟨aevalIffImpMap.zero, PartitionPath.aevalIff_6, M.valueEqZero_25.symm⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij)
      (fun i hi => hx i (List.mem_cons_of_mem a hi))
    have hxa := hx a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => hnd.1 (he ▸ hj'))
    have e : PartitionPath.listSum ((a :: l).map x) = (x a).add (PartitionPath.listSum (l.map x)) := rfl
    rw [e, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨aevalIffImpMap.add hxa.1 ih'.1 hxa.2 ih'.2.1 hd, hxa.2.add ih'.2.1 hd, ?_⟩
    simp only [List.map_cons, List.foldr_cons]
    rw [ih'.2.2, M.add _ _ _ _ hxa.2 ih'.2.1 hd]

theorem valueEqZero_422 {ι : Type} [DecidableEq ι] (I : ι → Finset MixedAlphabetIndex) (l : List ι) (x y : ι → PartitionPath MixedAlphabetIndex) (hnd : l.Nodup)
    (hdis : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j)) (hx : ∀ i ∈ l, (x i).IsFinitelySupportedFiltration ∧ (x i).IsFiltrationOn (I i))
    (hy : ∀ i ∈ l, (y i).IsFinitelySupportedFiltration ∧ (y i).IsFiltrationOn (I i)) (hxy : ∀ i ∈ l, M.F (x i) ⊞₂ M.F (y i) = 0) :
    M.F (PartitionPath.listSum (l.map x)) ⊞₂ M.F (PartitionPath.listSum (l.map y)) = 0 := by
  induction l with
  | nil => rw [show PartitionPath.listSum (([] : List ι).map x) = PartitionPath.zero from rfl,
      show PartitionPath.listSum (([] : List ι).map y) = PartitionPath.zero from rfl, M.valueEqZero_25, boxEqTop]
  | cons a l ih =>
    have hToListEqSublist := List.nodup_cons.mp hnd
    have hDisjointIdentity_5 : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (I i) (I j) :=
      fun i hi j hj hij => hdis i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij
    have hx' : ∀ i ∈ l, (x i).IsFinitelySupportedFiltration ∧ (x i).IsFiltrationOn (I i) := fun i hi => hx i (List.mem_cons_of_mem a hi)
    have hy' : ∀ i ∈ l, (y i).IsFinitelySupportedFiltration ∧ (y i).IsFiltrationOn (I i) := fun i hi => hy i (List.mem_cons_of_mem a hi)
    have ih' := ih hToListEqSublist.2 hDisjointIdentity_5 hx' hy' (fun i hi => hxy i (List.mem_cons_of_mem a hi))
    have mvPolynomialBound_2 := toFinsetIdentity_3 M I l x hToListEqSublist.2 hDisjointIdentity_5 hx'
    have subIsSymm := toFinsetIdentity_3 M I l y hToListEqSublist.2 hDisjointIdentity_5 hy'
    have hxa := hx a List.mem_cons_self
    have hya := hy a List.mem_cons_self
    have hd : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hj' := List.mem_toFinset.mp hj
      exact hdis a List.mem_cons_self j (List.mem_cons_of_mem a hj') (fun he => hToListEqSublist.1 (he ▸ hj'))
    rw [show PartitionPath.listSum ((a :: l).map x) = (x a).add (PartitionPath.listSum (l.map x)) from rfl,
      show PartitionPath.listSum ((a :: l).map y) = (y a).add (PartitionPath.listSum (l.map y)) from rfl,
      M.add _ _ _ _ hxa.2 mvPolynomialBound_2.2.1 hd, M.add _ _ _ _ hya.2 subIsSymm.2.1 hd, boxMidIdentityEq (M.F (x a)), boxMidIdentityEq (M.F (y a))]
    have p1 : RadialMetricAction.IdealIndRenameBindData (M.F (x a)) (M.F (y a)) (M.F (PartitionPath.listSum (l.map x))) := by
      unfold RadialMetricAction.IdealIndRenameBindData
      rw [M.matrixEqZero_14 mvPolynomialBound_2.2.1 hxa.2 hd.symm, M.matrixEqZero_14 mvPolynomialBound_2.2.1 hya.2 hd.symm, add_zero]
    have p2 : RadialMetricAction.IdealIndRenameBindData (M.F (x a)) (M.F (y a)) (M.F (PartitionPath.listSum (l.map y))) := by
      unfold RadialMetricAction.IdealIndRenameBindData
      rw [M.matrixEqZero_14 subIsSymm.2.1 hxa.2 hd.symm, M.matrixEqZero_14 subIsSymm.2.1 hya.2 hd.symm, add_zero]
    exact (matrixIdentityHnEq (hxy a List.mem_cons_self) ih' p1 p2).1

theorem topEqValuationBound (c : ℝ≥0) (g : mixedRenamingGroup) (J : Finset MixedAlphabetIndex) :
    c • (FamElimInrDepNilData.mk g J).top M = g • M.F (aevalIffEvalIff_2 c (PartitionPath.F (coordinatePartition J))) := by
  have hp : (PartitionPath.F (coordinatePartition J)).IsFinitelySupportedFiltration := by
    have := setoidKer (ExportDependsOnTheory.locSubmoduleSize J)
    rwa [setoidIdentity] at this
  rw [FamElimInrDepNilData.topEqSubmoduleSize, unfoldScaleEq M c hp]
  show c • (g • M.F (PartitionPath.F (Setoid.ker (submoduleSize J)))) = _
  rw [setoidIdentity]
  exact (sMulCommClassGe M g c _).symm

theorem submoduleConditionIdentity (c : ℝ≥0) (g : mixedRenamingGroup) (J : Finset MixedAlphabetIndex) :
    c • (FamElimInrDepNilData.mk g J).existsCharZeroIsAlgClosed M = g • M.F (aevalIffEvalIff_2 c (PartitionPath.negativeStep ⊤ J)) := by
  rw [unfoldScaleEq M c (submoduleCondition J)]
  exact (sMulCommClassGe M g c _).symm

theorem valuationBoundEqZero_2 (c : ℝ≥0) (J : Finset MixedAlphabetIndex) :
    M.F (aevalIffEvalIff_2 c (PartitionPath.F (coordinatePartition J))) ⊞₂ M.F (aevalIffEvalIff_2 c (PartitionPath.negativeStep ⊤ J)) = 0 := by
  rw [unfoldScaleEq M c (setoidKer (ExportDependsOnTheory.locSubmoduleSize J) |> fun h => by rwa [setoidIdentity] at h), unfoldScaleEq M c (submoduleCondition J)]
  exact L2Filtration.IsOpposite.smul (M.valuationBound_30 J) c

end ToFinsetConsBiUnionInsertTheory

theorem resGtTop {ι : Type} (s : Finset ι) (g : mixedRenamingGroup) (I : ι → Finset MixedAlphabetIndex)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    L2Filtration.IsOpposite (h.resInProof p (boxSum s fun i => c i • (FamElimInrDepNilData.mk g (I i)).top h.W))
      (h.resInProof p (boxSum s fun i => c i • (FamElimInrDepNilData.mk g (I i)).existsCharZeroIsAlgClosed h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have hpF : ∀ J : Finset MixedAlphabetIndex, (PartitionPath.F (coordinatePartition J)).IsFinitelySupportedFiltration := fun J => by
    have := setoidKer (ExportDependsOnTheory.locSubmoduleSize J)
    rwa [setoidIdentity] at this
  have hT : ∀ i ∈ s.toList, (ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (c i) (PartitionPath.F (coordinatePartition (I i)))).IsFinitelySupportedFiltration ∧
      (ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (c i) (PartitionPath.F (coordinatePartition (I i)))).IsFiltrationOn (I i) := fun i _ =>
    ToFinsetConsBiUnionInsertTheory.unfoldAevalIff (c i) (hpF (I i)) (PartitionPath.zeroLeOneMove le_rfl)
  have hN : ∀ i ∈ s.toList, (ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (c i) (PartitionPath.negativeStep ⊤ (I i))).IsFinitelySupportedFiltration ∧
      (ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (c i) (PartitionPath.negativeStep ⊤ (I i))).IsFiltrationOn (I i) := fun i _ =>
    ToFinsetConsBiUnionInsertTheory.unfoldAevalIff (c i) (submoduleCondition (I i)) (PartitionPath.submoduleCondition_2 le_top)
  have hTMembership := ToFinsetConsBiUnionInsertTheory.toFinsetIdentity_3 h.W I s.toList _ hnd hdis hT
  have spanToList := ToFinsetConsBiUnionInsertTheory.toFinsetIdentity_3 h.W I s.toList _ hnd hdis hN
  have eT : (boxSum s fun i => c i • (FamElimInrDepNilData.mk g (I i)).top h.W) =
      g • h.W.F (PartitionPath.listSum (s.toList.map fun i => ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (c i) (PartitionPath.F (coordinatePartition (I i))))) := by
    unfold boxSum
    rw [show (fun i => c i • (FamElimInrDepNilData.mk g (I i)).top h.W) =
        fun i => g • h.W.F (ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (c i) (PartitionPath.F (coordinatePartition (I i)))) from
        funext fun i => ToFinsetConsBiUnionInsertTheory.topEqValuationBound h.W (c i) g (I i), ToFinsetConsBiUnionInsertTheory.foldrIdentity_4, hTMembership.2.2]
  have matrixInProof_52 : (boxSum s fun i => c i • (FamElimInrDepNilData.mk g (I i)).existsCharZeroIsAlgClosed h.W) =
      g • h.W.F (PartitionPath.listSum (s.toList.map fun i => ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (c i) (PartitionPath.negativeStep ⊤ (I i)))) := by
    unfold boxSum
    rw [show (fun i => c i • (FamElimInrDepNilData.mk g (I i)).existsCharZeroIsAlgClosed h.W) =
        fun i => g • h.W.F (ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (c i) (PartitionPath.negativeStep ⊤ (I i))) from
        funext fun i => ToFinsetConsBiUnionInsertTheory.submoduleConditionIdentity h.W (c i) g (I i), ToFinsetConsBiUnionInsertTheory.foldrIdentity_4, spanToList.2.2]
  rw [eT, matrixInProof_52]
  unfold L2Filtration.IsOpposite
  simp only [GaussianGeometry.arithmeticActionLeftMulMatrix]
  rw [h.resIdentity_5 p, h.resIdentity_5 p, h.resIdentity_8 p _ hTMembership.1, h.resIdentity_8 p _ spanToList.1, ← GaussianGeometry.subgroupEquivNatAbsEq_2,
    ToFinsetConsBiUnionInsertTheory.valueEqZero_422 (h.A.res p.1.P) I s.toList _ _ hnd hdis hT hN
      (fun i _ => ToFinsetConsBiUnionInsertTheory.valuationBoundEqZero_2 (h.A.res p.1.P) (c i) (I i)), GaussianGeometry.existsFilter]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory
