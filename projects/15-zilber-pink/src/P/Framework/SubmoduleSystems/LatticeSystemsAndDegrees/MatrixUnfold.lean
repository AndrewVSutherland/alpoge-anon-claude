module

public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
public import P.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SupCommLeSupOfLeLeftTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub

section PP
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem scalarColumnImageBound_2 (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).columnImage (fun j => v j i) ≤ isUnitGtElim v U := by
  exact Finset.le_sup (f := fun i => (U i).columnImage fun j => v j i) (Finset.mem_univ i)
theorem atomBound {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).columnImage (fun j => v j i) ≤ B) : isUnitGtElim v U ≤ B := by
  exact Finset.sup_le fun i _ => h i
theorem iSupMonoLe (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) :
    isUnitGtElim v U ≤ isUnitGtElim v V := by
  exact atomBound fun i => (scalarColumnImageInclusion _ (h i)).trans (scalarColumnImageBound_2 v V i)
theorem matrixEqInl (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') U = isUnitGtElim v (fun i => U (.inl i)) ⊔ isUnitGtElim v' fun i => U (.inr i) := by
  refine le_antisymm (atomBound ?_)
    (sup_le (atomBound fun i => scalarColumnImageBound_2 (Matrix.fromCols v v') U (.inl i))
      (atomBound fun i => scalarColumnImageBound_2 (Matrix.fromCols v v') U (.inr i)))
  rintro (i | i)
  · simp only [Matrix.fromCols_apply_inl]
    exact le_sup_of_le_left (scalarColumnImageBound_2 v (fun i => U (.inl i)) i)
  · simp only [Matrix.fromCols_apply_inr]
    exact le_sup_of_le_right (scalarColumnImageBound_2 v' (fun i => U (.inr i)) i)
theorem scalarColumnImageBound (v : ρ → R) (U : M.Sub Unit) : U.columnImage v ≤ U.pow ρ := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := SubmoduleSystem.Sub.scalarColumnImageIff.1 hx
  exact SubmoduleSystem.Sub.aevalMemSubmodule_3.2 fun i => U.1.smul_mem (v i) hw
theorem vMemSubmodule_6 [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (isUnitGtElim (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [SubmoduleSystem.Sub.subIdentity_17]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    convert SubmoduleSystem.Sub.submoduleSystemIff.1 hy j using 1
    funext ⟨⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
  · intro h
    refine ⟨fun p => x p.2, SubmoduleSystem.Sub.submoduleSystemIff.2 fun j => h j, funext fun j => ?_⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
theorem matrixIdentity_334 [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    isUnitGtElim (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = isUnitGtElim 1 fun j => V ⊓ U j := by
  apply Subtype.ext
  ext x
  simp only [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, vMemSubmodule_6, SubmoduleSystem.Sub.aevalMemSubmodule_3]
  exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩
omit [Fintype ρ] in
theorem matrixMulApply_3 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : GaussianRealCondition v) : ValuationSubringFintyCondition v := by
  classical
  choose f hf using h
  refine ⟨Matrix.of fun i j => if i = f j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hf] <;> split_ifs <;> rfl
end PP

section Rel
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem relBound_12 (A A' B : M.toSubmoduleSystem.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  calc M.rel (A ⊔ A') B ≤ M.rel (A ⊔ A') (B ⊔ A') + M.rel (B ⊔ A') B := M.relBound_2 _ _ _
    _ ≤ M.rel A B + M.rel A' B :=
      add_le_add (M.relLeENNReal A B A') (by simpa [sup_comm] using M.relLeENNReal A' B B)
theorem relBound_22 (v : Matrix ρ κ R) (U : κ → M.toSubmoduleSystem.Sub Unit) (B : M.toSubmoduleSystem.Sub ρ) :
    M.rel (isUnitGtElim v U) B ≤ ∑ i, M.rel ((U i).columnImage fun j => v j i) B := by
  classical
  suffices H : ∀ s : Finset κ, M.rel (s.sup fun i => (U i).columnImage fun j => v j i) B ≤
      ∑ i ∈ s, M.rel ((U i).columnImage fun j => v j i) B from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (M.rel_eq_zero_of_le (bot_le : ⊥ ≤ B)).le
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (relBound_12 M _ _ B).trans (add_le_add le_rfl ih)
theorem rangeEqRel {A : ℕ → M.toSubmoduleSystem.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.rel_eq_zero_of_le le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, M.rel_add (h (Nat.zero_le n)) (h (Nat.le_succ n)), add_comm]
end Rel

section FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ρ : Type} [Fintype ρ]

theorem supportMonomialEqMatrix_2 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    BinaryForms.piSubspace U = isUnitGtElim (1 : Matrix ρ ρ K) U := by
  refine le_antisymm (fun x hx => vMemSubmodule_6.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · have hj := SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 ((iInf_le _ j : BinaryForms.piSubspace U ≤ _) hx)
    convert hj using 1
    funext ⟨⟩
    show _ = ∑ i : ρ, _
    simp
  · refine SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2 ?_
    convert (vMemSubmodule_6.1 hx) j using 1
    funext ⟨⟩
    show (∑ i : ρ, _) = _
    simp
theorem subBound_21 {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    FiniteMassSubmoduleSystem.rank (B ⊔ C) - FiniteMassSubmoduleSystem.rank B ≤ FiniteMassSubmoduleSystem.rank (A ⊔ C) - FiniteMassSubmoduleSystem.rank A := by
  have h1 := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf B C
  have h2 := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf A C
  have h3 := FiniteMassSubmoduleSystem.strictMono_rank.monotone (inf_le_inf_right C h)
  linarith
theorem scalarColumnImageLeSub (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U')
    {B : M.Sub ρ} (hB : U.columnImage v ≤ B) :
    FiniteMassSubmoduleSystem.rank (B ⊔ U'.columnImage v) - FiniteMassSubmoduleSystem.rank B ≤ FiniteMassSubmoduleSystem.rank U' - FiniteMassSubmoduleSystem.rank U := by
  have h1 := subBound_21 hB (U'.columnImage v)
  rw [sup_eq_right.2 (scalarColumnImageInclusion v h)] at h1
  have h2 : FiniteMassSubmoduleSystem.rank U = FiniteMassSubmoduleSystem.rank (U.columnImage v) +
      FiniteMassSubmoduleSystem.rank (U ⊓ SubmoduleSystem.Sub.comap (Matrix.of fun i (_ : Unit) => v i) ⊥) := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker _ U
  have h3 : FiniteMassSubmoduleSystem.rank U' = FiniteMassSubmoduleSystem.rank (U'.columnImage v) +
      FiniteMassSubmoduleSystem.rank (U' ⊓ SubmoduleSystem.Sub.comap (Matrix.of fun i (_ : Unit) => v i) ⊥) := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker _ U'
  have h4 := FiniteMassSubmoduleSystem.strictMono_rank.monotone
    (inf_le_inf_right (SubmoduleSystem.Sub.comap (Matrix.of fun i (_ : Unit) => v i) (⊥ : M.Sub ρ)) h)
  linarith
theorem matrixUnfold [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim (1 : Matrix ρ ρ K) U) = ∑ j, FiniteMassSubmoduleSystem.rank (U j) := by
  have e : isUnitGtElim (1 : Matrix ρ ρ K) U =
      (SubmoduleSystem.Sub.pi U).map (fun j (p : Unit × ρ) => (1 : Matrix ρ ρ K) j p.2) :=
    SubmoduleSystem.Sub.subIdentity_17 1 U
  have hp : (isUnitGtElim (1 : Matrix ρ ρ K) U).map
      (Matrix.of fun (p : Unit × ρ) j => (1 : Matrix ρ ρ K) p.2 j) = SubmoduleSystem.Sub.pi U := by
    rw [e]
    refine (SubmoduleSystem.Sub.hIdentity _ _ _).trans ?_
    convert SubmoduleSystem.Sub.matrixEqS (SubmoduleSystem.Sub.pi U) using 2
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    show (∑ k : ρ, _) = _
    simp [Matrix.one_apply]
  rw [← FiniteMassSubmoduleSystem.submoduleSystemEqSum U]
  refine le_antisymm ?_ ?_
  · rw [e]
    exact FiniteMassSubmoduleSystem.subBound_3 _ _
  · rw [← hp]
    exact FiniteMassSubmoduleSystem.subBound_3 _ _
end FiniteMassSubmoduleSystem

end SupCommLeSupOfLeLeftTheory
end ArithmeticProofFramework
