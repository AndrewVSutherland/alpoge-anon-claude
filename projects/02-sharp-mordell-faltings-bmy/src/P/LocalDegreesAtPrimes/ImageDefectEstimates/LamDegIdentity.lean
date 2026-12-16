import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubDegCondition

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms SubmoduleSystem.Sub

namespace DegLamCondition
variable (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem degIdentity_8 (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toGaussianGeometry.IsStepGenerated S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, arithmeticAction A.M.W (reindexMatrix A.F e) x = fun k => x (e.symm k) :=
    arithmeticActionIdentity_10 e.symm _ (fun k => by simp [reindexMatrix]) fun k i hi => by
      simp only [reindexMatrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (aEqB fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem degEqZero_3 [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => aEqB fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toGaussianGeometry.IsStepGenerated S := eq S ▸ SubmoduleSystem.GeneratedBy.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (SubmoduleSystem.GeneratedBy.directSumSubmodules hS hS)
  rw [eq (SubmoduleSystem.Sub.map _ _), ← eq S, A.dg.directSumSubmodules S S hS hS] at h
  linarith

theorem subEqDeg (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toGaussianGeometry.IsStepGenerated (S j)) →
    A.dg.deg (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toGaussianGeometry.IsStepGenerated (S j)) → A.dg.deg (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine degIdentity_8 A ((Equiv.refl ι).prodCongr e) (SubmoduleSystem.GeneratedBy.productSubmodules fun j => hS (e j)) fun x => ?_
    rw [submoduleSystemIff, submoduleSystemIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degEqZero_3 A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toGaussianGeometry.IsStepGenerated (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.directSumSubmodules _ _ (hS none) (SubmoduleSystem.GeneratedBy.productSubmodules hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine degIdentity_8 A e (SubmoduleSystem.GeneratedBy.directSumSubmodules (hS none) (SubmoduleSystem.GeneratedBy.productSubmodules hS')) fun x => ?_
    rw [submoduleSystemIff, directSumSubmodulesIffInl, submoduleSystemIff, Option.forall]
    rfl

theorem degIdentity_3 {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toGaussianGeometry.IsStepGenerated (U j)) :
    A.dg.deg (BinaryForms.piSubspace U) = ∑ j, A.dg.deg (U j) := by
  rw [← subEqDeg A ι U h]
  refine degIdentity_8 A (Equiv.uniqueProd ι Unit) (SubmoduleSystem.GeneratedBy.productSubmodules h) fun x => ?_
  rw [submoduleSystemIff, BinaryForms.iffEquivIdentity]
  rfl

theorem iocIdentity_5 (y : A.M.F) {R : ℕ} (hy : IsIntegerStepWithin y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.asIdealEqP (y.step ((R : ℝ) - j)) := by
  rw [SubmoduleMaskElimMaskData.D, hy.stepEqIoc A.asIdealEqP A.degEqZero A.degEqZero_2,
    RedDisjointEmptyLeftTheory.iocEqRange R fun a => A.asIdealEqP (y.step a)]

end DegLamCondition

open DegLamCondition in
theorem lamDegIdentity : DegLamCondition := by
  intro A k E
  rw [RedDisjointEmptyLeftTheory.lam, degIdentity_3 A (U := fun i : RedDisjointEmptyLeftTheory.TruncCarrier E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [iocIdentity_5 A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
