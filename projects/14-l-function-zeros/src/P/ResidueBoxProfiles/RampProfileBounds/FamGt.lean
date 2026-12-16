module
public import P.GaloisReductionEstimates.EquivariantFamilies.FoldrToList
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.FoldrToListTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem foldrMemSubmoduleMatrix_2 {Γ ι : Type} (Z : MixedSampleSpace → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ submoduleMatrix_14 w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ submoduleMatrix_14 w.A Z := by
  induction l with
  | nil => exact (submoduleMatrix_19 w.A Z).zero
  | cons i l ih => exact (submoduleMatrix_19 w.A Z).box _ (hu i) _ ih

theorem spanIdentity_141 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, MixedSampleSpace → Γ k} (hZImpl : MutuallyIndependent Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ submoduleMatrix_14 w.A (Z k)) :
    boxSum Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => boxSum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, RadialMetricAction.boxEqTop]
  | cons i l ih =>
    show boxSum Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      boxSum Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => boxSum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((distIdentity_18 w.A hZImpl (fun k => hu k i)
      fun k => foldrMemSubmoduleMatrix_2 (Z k) l (u k) fun j => hu k j).2).symm

theorem foldrEqZero_6 {ι : Type} (l : List ι) (f : ι → w.A.M.F) (h : ∀ c ∈ l, f c = 0) :
    (l.map f).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = 0
    rw [h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd), RadialMetricAction.boxEqTop]

theorem foldrIdentity_15 {ι : Type} (l : List ι) (hl : l.Nodup) (f : ι → w.A.M.F) {b : ι} (hb : b ∈ l)
    (h0 : ∀ c ∈ l, c ≠ b → f c = 0) : (l.map f).foldr (· ⊞₂ ·) 0 = f b := by
  induction l with
  | nil => exact absurd hb List.not_mem_nil
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = f b
    obtain ⟨hclImpl, hl'⟩ := List.nodup_cons.1 hl
    by_cases hcb : c = b
    · subst hcb
      rw [foldrEqZero_6 l f fun d hd => h0 d (List.mem_cons_of_mem _ hd) fun e => hclImpl (e ▸ hd), RadialMetricAction.boxEqTop]
    · have hbl : b ∈ l := by
        rcases List.mem_cons.1 hb with e | e
        · exact absurd e.symm hcb
        · exact e
      rw [h0 c List.mem_cons_self hcb, ih hl' hbl fun d hd => h0 d (List.mem_cons_of_mem _ hd), boxMidIdentityEq,
        RadialMetricAction.boxEqTop]

theorem famGt_3 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (F : ∀ α : Φ × Fin (r + 1), FamImpl w (ZMod (q α))) :
    CondSuccCondition (FamImpl.productSubmodules F) (comapSubmodule (ShiftedCoefficientFamilies.boxInProof_5 q) (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 q))
      (FamImpl.productSubmodules fun φ => FamImpl.productSubmodules fun β : Unit × Fin (r + 1) => F (φ, β.2))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨hHyx_2, hI⟩ := (iffCardSubmoduleIndep (E := fun α o => X o α)).1 hX
  have hmem : ∀ α, (F α).Y (fun o => X o α) ∈ submoduleMatrix_14 w.A (fun o => X o α) := fun α =>
    ⟨(F α).fix _ (hHyx_2 α), (F α).mean _ (hHyx_2 α)⟩
  have h0 : ∀ α, (0 : w.A.M.F) ∈ submoduleMatrix_14 w.A (fun o => X o α) := fun α =>
    (submoduleMatrix_19 w.A _).zero
  set x : ∀ α : Φ × Fin (r + 1), w.A.M.F := fun α => (F α).Y fun o => X o α with hx
  have hAevalIdentity_34 : ∀ (P : Φ × Fin (r + 1) → Prop) [DecidablePred P] α,
      (if P α then x α else 0) ∈ submoduleMatrix_14 w.A (fun o => X o α) := by
    intro P _ α
    split_ifs
    · exact hmem α
    · exact h0 α
  have hA : boxSum Finset.univ x = boxSum Finset.univ fun φ : Φ =>
      boxSum Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0 := by
    have e := spanIdentity_141 hI (Finset.univ : Finset Φ).toList
      (fun α φ => if α.1 = φ then x α else 0) fun α φ => hAevalIdentity_34 (fun β => β.1 = φ) α
    refine (Eq.trans ?_ e).trans rfl
    refine spanIdentity fun α _ => ?_
    rw [foldrIdentity_15 _ (Finset.nodup_toList _) _ (Finset.mem_toList.2 (Finset.mem_univ α.1))
      fun c _ hc => if_neg fun e => hc e.symm, if_pos rfl]
  have hB : ∀ φ : Φ, (boxSum Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0) =
      boxSum Finset.univ fun β : Unit × Fin (r + 1) => x (φ, β.2) := by
    intro φ
    have e := spanIdentity_141 hI (Finset.univ : Finset (Unit × Fin (r + 1))).toList
      (fun α β => if α = (φ, β.2) then x α else 0) fun α β => hAevalIdentity_34 (fun γ => γ = (φ, β.2)) α
    refine (Eq.trans ?_ e).trans ?_
    · refine spanIdentity fun α _ => ?_
      by_cases hα : α.1 = φ
      · rw [if_pos hα, foldrIdentity_15 _ (Finset.nodup_toList _) _
          (Finset.mem_toList.2 (Finset.mem_univ ((), α.2))) fun c _ hc => if_neg fun e => hc ?_]
        · split_ifs with h
          · rfl
          · exact (h (Prod.ext_iff.2 ⟨hα, rfl⟩)).elim
        · exact Prod.ext (Subsingleton.elim _ _) (by rw [e])
      · rw [if_neg hα, foldrEqZero_6 _ _ fun c _ => if_neg fun e => hα (by rw [e])]
    · show ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0 =
        ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0
      congr 2
      funext β
      exact (foldrIdentity_15 _ (Finset.nodup_toList _) (fun k => if k = (φ, β.2) then x k else 0)
        (Finset.mem_toList.2 (Finset.mem_univ (φ, β.2))) fun c _ hc => if_neg hc).trans (if_pos rfl)
  show boxSum Finset.univ x = boxSum Finset.univ fun φ : Φ => boxSum Finset.univ fun β : Unit × Fin (r + 1) =>
    (F (φ, β.2)).Y fun o => X o (φ, β.2)
  rw [hA]
  exact spanIdentity fun φ _ => hB φ

end ArtinLSeries.FullImpl.FoldrToListTheory
