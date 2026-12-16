module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Shift2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.LatticeSystem.subsemiringDep
open SubmoduleSystem SubmoduleSystem.Sub DepCondition
universe u
variable {R : Type} [CommRing R] {N N' : LatticeSystem.{u} R} (e : N.subsemiringDep N') {ι κ : Type} [Fintype ι] [Fintype κ]

def SubInfinitePlaceBasicTagCases (A : N.toSubmoduleSystem.Sub ι) (A' : N'.toSubmoduleSystem.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem subtypeShift (φ : ℝ) : e.SubInfinitePlaceBasicTagCases (N.subInProof_45 φ ι) (N'.subInProof_45 φ ι) :=
  ⟨shiftMem φ, congrArg Subtype.val ((e.shift (-φ) ι _).trans (congrArg _ (e.o ι)))⟩

theorem subtypeInProof : e.SubInfinitePlaceBasicTagCases (N.o.pow ι) (N'.o.pow ι) := ⟨N.pow_mem ι, congrArg Subtype.val (e.o ι)⟩

namespace SubInfinitePlaceBasicTagCases
variable {e} {A B : N.toSubmoduleSystem.Sub ι} {A' B' : N'.toSubmoduleSystem.Sub ι} {C : N.toSubmoduleSystem.Sub κ} {C' : N'.toSubmoduleSystem.Sub κ}

theorem zModIff (h : e.SubInfinitePlaceBasicTagCases A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι _).2
theorem isomorphicImpl (h : e.SubInfinitePlaceBasicTagCases A A') (h' : e.SubInfinitePlaceBasicTagCases A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.SubInfinitePlaceBasicTagCases A A') (hB : e.SubInfinitePlaceBasicTagCases B B') : N'.rel A' B' = N.rel A B := by
  obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ := And.intro hA hB
  exact e.rel ι _ _
theorem integralIdentity (hA : e.SubInfinitePlaceBasicTagCases A A') : N'.logIndex A' = N.logIndex A := by
  simp only [LatticeSystem.logIndex, hA.rel (subtypeInProof e), (subtypeInProof e).rel hA]
theorem mono (hA : e.SubInfinitePlaceBasicTagCases A A') (hB : e.SubInfinitePlaceBasicTagCases B B') (h : A ≤ B) : A' ≤ B' := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact (e.e ι).monotone (show (⟨A, ha⟩ : N.L ι) ≤ ⟨B, hb⟩ from h)
theorem submoduleEqTop (hA : e.SubInfinitePlaceBasicTagCases A A') (hB : e.SubInfinitePlaceBasicTagCases B B') : e.SubInfinitePlaceBasicTagCases (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact ⟨(N.L ι).sup_mem ha hb, congrArg Subtype.val ((e.e ι).map_sup ⟨A, ha⟩ ⟨B, hb⟩)⟩
theorem comapSubmodule_2 (t : Matrix κ ι R) (hA : e.SubInfinitePlaceBasicTagCases A A') (hC : e.SubInfinitePlaceBasicTagCases C C') :
    e.SubInfinitePlaceBasicTagCases (A ⊓ C.comap t) (A' ⊓ C'.comap t) := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.comapSubmodule_2 t ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem directSumSubmodules (hA : e.SubInfinitePlaceBasicTagCases A A') (hC : e.SubInfinitePlaceBasicTagCases C C') : e.SubInfinitePlaceBasicTagCases (A.directSum C) (A'.directSum C') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.directSumSubmodules ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem map {t : Matrix κ ι R} (ht : ValuationSubringFintyCondition t) (hA : e.SubInfinitePlaceBasicTagCases A A') : e.SubInfinitePlaceBasicTagCases (A.map t) (A'.map t) := by
  classical
  obtain ⟨⟨ha, rfl⟩, ⟨s, hs⟩⟩ := And.intro hA (matrixIff_17.1 ht)
  exact ⟨_, e.map t ⟨A, ha⟩ ((N.map_mem' t s hs).1 A ha) ht⟩

theorem subDirectSumSubmodules (t : Matrix κ ι R) (hA : e.SubInfinitePlaceBasicTagCases A A') (hC : e.SubInfinitePlaceBasicTagCases C C') :
    e.SubInfinitePlaceBasicTagCases (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  have key : ∀ {M : SubmoduleSystem.{u} R} (X : M.Sub ι) (Y : M.Sub κ),
      (X.directSum Y).map (Matrix.fromCols t 1) = X.map t ⊔ Y := fun X Y => by
    rw [directSumSubmodulesEqMatrix, SubmoduleSystem.Sub.subDirectSumSubmodules, SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity, Matrix.fromCols_mul_fromRows,
      Matrix.fromCols_mul_fromRows]
    simp
  simpa only [key] using map (matrixFromCols t) (directSumSubmodules hA hC)

theorem unfoldUniv (v : Matrix ι κ R) {U : κ → N.toSubmoduleSystem.Sub Unit} {U' : κ → N'.toSubmoduleSystem.Sub Unit}
    (hU : ∀ i, e.SubInfinitePlaceBasicTagCases (U i) (U' i)) (hA : e.SubInfinitePlaceBasicTagCases A A') : e.SubInfinitePlaceBasicTagCases (isUnitGtElim v U ⊔ A) (isUnitGtElim v U' ⊔ A') := by
  classical
  have step : ∀ s : Finset κ, ∀ {B : N.toSubmoduleSystem.Sub ι} {B' : N'.toSubmoduleSystem.Sub ι}, e.SubInfinitePlaceBasicTagCases B B' →
      e.SubInfinitePlaceBasicTagCases (s.sup (fun i => columnImage (fun j => v j i) (U i)) ⊔ B)
        (s.sup (fun i => columnImage (fun j => v j i) (U' i)) ⊔ B') := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro B B' h; simpa using h
    | insert i s _ ih =>
      intro B B' h
      simp only [Finset.sup_insert, sup_assoc]
      exact subDirectSumSubmodules _ (hU i) (ih h)
  exact step Finset.univ hA

theorem shift (s : ℝ) (hA : e.SubInfinitePlaceBasicTagCases A A') :
    e.SubInfinitePlaceBasicTagCases (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.zModIff⟩).1 := by
  obtain ⟨ha, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι ⟨A, ha⟩)⟩

theorem eval {T : Type} {U : T → N.toSubmoduleSystem.Sub Unit} {U' : T → N'.toSubmoduleSystem.Sub Unit}
    (hU : ∀ a, e.SubInfinitePlaceBasicTagCases (U a) (U' a)) (x : GenDirectSumSubmodulesMatrixSubCases R T ι) : e.SubInfinitePlaceBasicTagCases (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | directSumSubmodules x x' ih ih' => exact ih.directSumSubmodules ih'
  | map t ht x ih => exact ih.map ht
  | elimFromRows t x x' ih ih' => exact ih.comapSubmodule_2 t ih'
end SubInfinitePlaceBasicTagCases

theorem gen {T : Type} {U : T → N.toSubmoduleSystem.Sub Unit} {U' : T → N'.toSubmoduleSystem.Sub Unit}
    (hU : ∀ a, e.SubInfinitePlaceBasicTagCases (U a) (U' a)) (h : N.GeneralPositionImpl U) : N'.GeneralPositionImpl U' := by
  refine ⟨fun a => (hU a).zModIff, fun ι _ S hS ε hε => ?_⟩
  let A := (e.e ι).symm ⟨S, hS⟩
  have hA : e.SubInfinitePlaceBasicTagCases A.1 S := ⟨A.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S, hS⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι A.1 A.2 ε hε
  exact ⟨x, by rwa [hA.rel (SubInfinitePlaceBasicTagCases.eval hU x), (SubInfinitePlaceBasicTagCases.eval hU x).rel hA]⟩

end ArithmeticProofFramework.LatticeSystem.subsemiringDep
