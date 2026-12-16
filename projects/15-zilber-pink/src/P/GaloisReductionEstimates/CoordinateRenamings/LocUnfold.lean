module
public import P.GaloisReductionEstimates.CoordinateRenamings.LocUnfold2
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.GaloisReductionEstimates.CoordinateRenamings.HaveIIsDenseLe

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section

variable {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem haveIToExtGt {h : SubmoduleMaskElimMaskData L} {Δ : ι → Type} (Z : ∀ j, MixedSampleSpace → Γ j) (Z' : ∀ j, MixedSampleSpace → Δ j)
    (hP : MutuallyIndependent fun j => pairVariables (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    normLeBoundedContinuousFunction h.W (fun j => pairVariables (Z j) (Z' j)) t = normLeBoundedContinuousFunction h.W Z t ⊞₂ normLeBoundedContinuousFunction h.W Z' t := by
  classical
  haveI := h.toExt.isDense
  have hc := Ext.isClosedMatrixCondition h.toExt
  let x : ∀ y : ι ⊕ ι, h.W.M.F := fun y => Sum.rec (motive := fun _ => h.W.M.F)
    (fun j => t j • entropyFiltration h.W (Z j)) (fun j => t j • entropyFiltration h.W (Z' j)) y
  have hx : ∀ y, IsPolarToInvariants (x y) ∧ IsFixedByStabilizer (Sum.rec (motive := fun x => MixedSampleSpace → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      exact ⟨hc.2.2 _ _ (matrixCondition_6 (setoidKer (hi j).1)), (submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 (hi j).1)⟩
    | inr j =>
      exact ⟨hc.2.2 _ _ (matrixCondition_6 (setoidKer (hi j).2.1)), (submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 (hi j).2.1)⟩
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (recGt_3 hP hi) hx
  unfold normLeBoundedContinuousFunction
  have hb := spanInProof_19.spanIdentity_5 (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine spanIdentity fun j _ => ?_
  show t j • entropyFiltration h.W (pairVariables (Z j) (Z' j)) = t j • entropyFiltration h.W (Z j) ⊞₂ t j • entropyFiltration h.W (Z' j)
  rw [(entropyFiltration_pair_and_orthogonal_of_indep (hi j)).1, boxIdentity]

theorem locUnfold {h : SubmoduleMaskElimMaskData L} (Z : ∀ j, MixedSampleSpace → Γ j) (hZImpl : MutuallyIndependent Z) (t : ι → ℝ≥0) :
    QuantitativeCondition h (normLeBoundedContinuousFunction h.W Z t) := by
  classical
  obtain ⟨g, I, hI, hDepPos_3⟩ := hZImpl.pairwiseGtDisjoint
  have homogeneousComponentMemMove : g • normLeBoundedContinuousFunction h.W Z t = normLeBoundedContinuousFunction h.W (fun j => moveVar g (Z j)) t := by
    unfold normLeBoundedContinuousFunction
    rw [spanIdentity_2]
    refine spanIdentity fun j _ => ?_
    rw [sMulCommClassGe, locIdentity g (hZImpl.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : PartitionPath MixedAlphabetIndex) (J : Finset MixedAlphabetIndex), p.IsFiltrationOn J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      h.W.F p = (l.map fun j => t j • entropyFiltration h.W (moveVar g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨PartitionPath.zero, ∅, PartitionPath.aevalIff_6, fun _ _ => Finset.disjoint_empty_left _, h.W.valueEqZero_25⟩
    | cons a l ih =>
      intro hnd
      obtain ⟨p, J, hp, hJImpl, hpF⟩ := ih (List.nodup_cons.1 hnd).2
      have ha : a ∉ l := (List.nodup_cons.1 hnd).1
      have hJ' : ∀ j, j ∉ a :: l → Disjoint J (I j) := fun j hj => hJImpl j fun h => hj (List.mem_cons_of_mem _ h)
      by_cases h0 : t a = 0
      · refine ⟨p, J, hp, hJ', ?_⟩
        rw [List.map_cons, List.foldr_cons, h0, RadialMetricAction.valueEqZero_3, xIdentity, hpF]
      · have hon : (PartitionPath.F (Setoid.ker (moveVar g (Z a)))).IsFiltrationOn (I a) :=
          PartitionPath.zeroLeOneMove ((dependsOnIffElimInr).1 (hDepPos_3 a))
        have htposImpl : (0 : ℝ) < t a := lt_of_le_of_ne (t a).2 (fun h => h0 (NNReal.coe_eq_zero.1 h.symm))
        have hscImpl := hon.evalIff htposImpl
        have hd : Disjoint (I a) J := (hJImpl a ha).symm
        refine ⟨((PartitionPath.F (Setoid.ker (moveVar g (Z a)))).dilate (t a)).add p, I a ∪ J, hscImpl.add hp hd, ?_, ?_⟩
        · intro j hj
          have hjaImpl : a ≠ j := fun h => hj (h ▸ List.mem_cons_self)
          exact Finset.disjoint_union_left.2 ⟨hI hjaImpl, hJ' j hj⟩
        · rw [h.W.add _ _ _ _ hscImpl hp hd, h.W.scale _ _ h0 ⟨I a, hon⟩, hpF,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, hpF⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have hplImpl : p.IsFinitelySupportedFiltration := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, hplImpl.move (g⁻¹).2, ?_⟩
  rw [← moveIdentity_2 (W := h.W) g⁻¹ hplImpl, hpF]
  have : normLeBoundedContinuousFunction h.W (fun j => moveVar g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • entropyFiltration h.W (moveVar g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← homogeneousComponentMemMove, inv_smul_smul]

end

variable {h : SubmoduleMaskElimMaskData L}

end ZeroFreeHalfPlane.Field.QuantitativeImpl
