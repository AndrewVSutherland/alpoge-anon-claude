module

public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound4
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.UniformModularVariables.RecGt
public import P.GaloisReductionEstimates.CoordinateRenamings.HaveIIsDenseLe2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.DisjointEmptyLeftDisjointUnionLeftTheory
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

section

variable {K : Type} [Field K] (W : GaussianGeometry K) {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem mulIdentityMulZeroEq : SmulBoxSpanDisjointUnionRightData {x : W.M.F | x.firstMoment = 0} where
  zero := L2Filtration.valueEqZero_6
  smul c x hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [L2Filtration.mulIdentity_2, hx, mul_zero]
  box x hx y hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [L2Filtration.addIdentity, hx, hy, add_zero]

theorem distLeCard_8 {Δ : ι → Type} (Z : ∀ j, MixedSampleSpace → Γ j) (Z' : ∀ j, MixedSampleSpace → Δ j) {φ : ℝ}
    (hφ : ∀ j, dist (entropyFiltration W (Z j)) (entropyFiltration W (Z' j)) ≤ φ) (t : ι → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ j, t j ≤ s₀) :
    dist (normLeBoundedContinuousFunction W Z t) (normLeBoundedContinuousFunction W Z' t) ≤ Fintype.card ι * s₀ * φ := by
  unfold normLeBoundedContinuousFunction
  refine (distBound_7 Finset.univ _ _).trans ?_
  have htermImpl : ∀ j, dist (t j • entropyFiltration W (Z j)) (t j • entropyFiltration W (Z' j)) ≤ s₀ * φ := by
    intro j
    rw [RadialMetricAction.distIdentity]
    have hd0Impl : 0 ≤ dist (entropyFiltration W (Z j)) (entropyFiltration W (Z' j)) := dist_nonneg
    have htsImpl : (t j : ℝ) ≤ s₀ := by exact_mod_cast hs j
    have ht0Impl : (0 : ℝ) ≤ t j := (t j).2
    nlinarith [hφ j]
  calc ∑ j ∈ Finset.univ, dist (t j • entropyFiltration W (Z j)) (t j • entropyFiltration W (Z' j))
      ≤ ∑ j ∈ Finset.univ, ((s₀ : ℝ) * φ) := Finset.sum_le_sum fun j _ => htermImpl j
    _ = Fintype.card ι * s₀ * φ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem haveIToExtGt {A : ArithmeticGaussianGeometry} {Δ : ι → Type} (Z : ∀ j, MixedSampleSpace → Γ j) (Z' : ∀ j, MixedSampleSpace → Δ j)
    (hP : MutuallyIndependent fun j => pairVariables (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    normLeBoundedContinuousFunction A.toGaussianGeometry (fun j => pairVariables (Z j) (Z' j)) t = normLeBoundedContinuousFunction A.toGaussianGeometry Z t ⊞₂ normLeBoundedContinuousFunction A.toGaussianGeometry Z' t := by
  classical
  let x : ∀ y : ι ⊕ ι, A.M.F := fun y => Sum.rec (motive := fun _ => A.M.F)
    (fun j => t j • entropyFiltration A.toGaussianGeometry (Z j)) (fun j => t j • entropyFiltration A.toGaussianGeometry (Z' j)) y
  have hx : ∀ y, IsPolarToInvariants (x y) ∧ IsFixedByStabilizer (Sum.rec (motive := fun x => MixedSampleSpace → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      refine ⟨matrixCondition_2 ?_, (submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 (hi j).1)⟩
      rw [L2Filtration.mulIdentity_2, show L2Filtration.firstMoment (entropyFiltration A.toGaussianGeometry (Z j)) = 0 from
        (A.toGaussianGeometry.normIdentity (setoidKer (hi j).1)).1, mul_zero]
    | inr j =>
      refine ⟨matrixCondition_2 ?_, (submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 (hi j).2.1)⟩
      rw [L2Filtration.mulIdentity_2, show L2Filtration.firstMoment (entropyFiltration A.toGaussianGeometry (Z' j)) = 0 from
        (A.toGaussianGeometry.normIdentity (setoidKer (hi j).2.1)).1, mul_zero]
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (recGt_3 hP hi) hx
  unfold normLeBoundedContinuousFunction
  have hb := spanInProof_19.spanIdentity_5 (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine spanIdentity fun j _ => ?_
  show t j • entropyFiltration A.toGaussianGeometry (pairVariables (Z j) (Z' j)) =
    t j • entropyFiltration A.toGaussianGeometry (Z j) ⊞₂ t j • entropyFiltration A.toGaussianGeometry (Z' j)
  rw [(entropyFiltration_pair_and_orthogonal_of_indep (hi j)).1, boxIdentity]

theorem locUnfold {A : ArithmeticGaussianGeometry} (Z : ∀ j, MixedSampleSpace → Γ j) (hZImpl : MutuallyIndependent Z) (t : ι → ℝ≥0) :
    QuantitativeCondition A (normLeBoundedContinuousFunction A.toGaussianGeometry Z t) := by
  classical
  obtain ⟨g, I, hI, hDepPos_3⟩ := hZImpl.pairwiseGtDisjoint
  have homogeneousComponentMemMove : g • normLeBoundedContinuousFunction A.toGaussianGeometry Z t = normLeBoundedContinuousFunction A.toGaussianGeometry (fun j => moveVar g (Z j)) t := by
    unfold normLeBoundedContinuousFunction
    rw [spanIdentity_2]
    refine spanIdentity fun j _ => ?_
    rw [sMulCommClassGe, locIdentity g (hZImpl.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : PartitionPath MixedAlphabetIndex) (J : Finset MixedAlphabetIndex), p.IsFiltrationOn J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      A.F p = (l.map fun j => t j • entropyFiltration A.toGaussianGeometry (moveVar g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨PartitionPath.zero, ∅, PartitionPath.aevalIff_6, fun _ _ => Finset.disjoint_empty_left _, A.toGaussianGeometry.valueEqZero_25⟩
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
        · rw [A.toGaussianGeometry.add _ _ _ _ hscImpl hp hd, A.toGaussianGeometry.scale _ _ h0 ⟨I a, hon⟩, hpF,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, hpF⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have hplImpl : p.IsFinitelySupportedFiltration := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, hplImpl.move (g⁻¹).2, ?_⟩
  rw [← moveIdentity_2 (W := A.toGaussianGeometry) g⁻¹ hplImpl, hpF]
  have : normLeBoundedContinuousFunction A.toGaussianGeometry (fun j => moveVar g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • entropyFiltration A.toGaussianGeometry (moveVar g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← homogeneousComponentMemMove, inv_smul_smul]

end

variable {A : ArithmeticGaussianGeometry}

end ZeroFreeHalfPlane.DisjointEmptyLeftDisjointUnionLeftTheory
