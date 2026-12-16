module
public import P.Framework.GaussianModels.StepRankIntegrals.SMembership
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.GenDirectSumSubmodules

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace GenDirectSumSubmodulesMatrixSubCases
variable {R : Type} [CommRing R] {A : Type}

theorem subEqSubmoduleSystem_4 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → GenDirectSumSubmodulesMatrixSubCases R A Unit)
    (B : GenDirectSumSubmodulesMatrixSubCases R A ρ) : ∃ E : GenDirectSumSubmodulesMatrixSubCases R A ρ, ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit),
      E.eval U = SubmoduleSystem.Sub.isUnitGtElim v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  suffices h : ∀ s : Finset κ, ∃ E : GenDirectSumSubmodulesMatrixSubCases R A ρ, ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit),
      E.eval U = (s.sup fun i => SubmoduleSystem.Sub.columnImage (fun j => v j i) ((e i).eval U)) ⊔ B.eval U from h Finset.univ
  exact fun s => Finset.induction_on s ⟨B, fun M U => by simp⟩ fun i s _ ⟨E, hE⟩ =>
    ⟨.map (Matrix.fromCols (Matrix.of fun j (_ : Unit) => v j i) 1) (matrixFromCols _)
        (.directSumSubmodules (e i) E),
      fun M U => by
        rw [GenDirectSumSubmodulesMatrixSubCases.eval, GenDirectSumSubmodulesMatrixSubCases.eval, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS, hE, Finset.sup_insert,
          ← sup_assoc]
        rfl⟩
end GenDirectSumSubmodulesMatrixSubCases

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem SubCondition_4.isomorphicImpl {s : Set (T.Sub ι)} (h : T.SubCondition_4 s S) (h' : T.SubCondition_4 s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem relDistinct_2 (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.scale φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.relIdentity]
  exact relDistinct_6 (T.sup_scale_mem_L φ S hS) (hSTendstoMem φ (T.pow_mem ι))

theorem tendstoGt_23 {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toMeasuredSubmoduleSystem.CondSuccCondition l A fun _ => T.subInProof φ S) : Tendsto (fun t => T.normLeN (A t) φ) l (𝓝 (T.normLeN S φ)) := by
  refine (ENNReal.tendsto_toReal (relDistinct_2 hS φ)).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := T.rel S (T.scale φ (T.o.pow ι)))).add h)
    (fun t => T.relBound_3 (le t) _) fun t => (T.relBound_2 _ (T.subInProof φ S) _).trans ?_)
  rw [subInProof, T.relIdentity, add_comm]

theorem submoduleSystemGt_2 {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toMeasuredSubmoduleSystem.CondSuccCondition l (A i) fun _ => T.subInProof φ (B i)) :
    T.toMeasuredSubmoduleSystem.CondSuccCondition l (fun t => SubmoduleSystem.Sub.isUnitGtElim v fun i => A i t) fun _ => T.subInProof φ (SubmoduleSystem.Sub.isUnitGtElim v B) := by
  refine MeasuredSubmoduleSystem.CondSuccCondition.supGt (s := Finset.univ)
    (F := fun i t => SubmoduleSystem.Sub.columnImage (fun j => v j i) (A i t)) fun i _ => ?_
  refine (MeasuredSubmoduleSystem.CondSuccCondition.tendstoOfTendstoOfTendstoOfLeOfLe (A := fun t => SubmoduleSystem.Sub.columnImage (fun j => v j i) (A i t))
    (B := fun _ => SubmoduleSystem.Sub.columnImage (fun j => v j i) (T.subInProof φ (B i))) (h i) (.of_forall fun t =>
      (T.relIdentity_21 _ _ _).le.trans (T.relBound _ le_sup_left))).mono
    (.of_forall fun _ => le_rfl) (.of_forall fun _ => ?_)
  show SubmoduleSystem.Sub.columnImage (fun j => v j i) (B i ⊔ T.scale φ (T.o.pow Unit)) ≤ SubmoduleSystem.Sub.isUnitGtElim v B ⊔ T.scale φ (T.o.pow ι)
  rw [nIdentity, univIdentitySupIdentityEq φ (by simpa only [nIdentity] using (hSSIdentityMem : T.o.pow Unit ∈ T.C Unit))]
  refine (SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _).le.trans (sup_le_sup
    (Finset.le_sup (f := fun i => SubmoduleSystem.Sub.columnImage (fun j => v j i) (B i)) (Finset.mem_univ i)) ?_)
  refine SubmoduleSystem.Sub.iffIffConst.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := SubmoduleSystem.Sub.scalarColumnImageIff.1 hx
  exact SubmoduleSystem.Sub.aevalMemSubmodule_3.2 fun k => (T.scale φ T.o).1.smul_mem (v k i) hw

theorem relIdentity_49 (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.normLeN (T.o.pow ι ⊓ S) φ = (T.rel S (T.scale φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  set O := T.o.pow ι
  have hP : T.scale φ O ≤ O := T.scale_le φ hφ _ hSSIdentityMem
  have hc : S ⊓ O ⊓ (S ⊓ T.scale φ O) = S ⊓ O ⊓ T.scale φ O := by simp only [inf_assoc, inf_left_comm, inf_left_idem]
  have split : T.rel S (T.scale φ O) = T.rel S O + T.rel (O ⊓ S) (T.scale φ O) := by
    rw [← T.rel_inf S (T.scale φ O), T.rel_add (inf_le_inf_left S hP) inf_le_left, T.rel_inf,
      inf_comm O S, T.relIdentity_3 hc]
  rw [normLeN, split, ENNReal.toReal_add (relDistinct_3 hS) (relDistinct_2 ((T.C ι).inf_mem hSSIdentityMem hS) φ)]
  ring
end ClosedSubmoduleSystem

end ArithmeticProofFramework
