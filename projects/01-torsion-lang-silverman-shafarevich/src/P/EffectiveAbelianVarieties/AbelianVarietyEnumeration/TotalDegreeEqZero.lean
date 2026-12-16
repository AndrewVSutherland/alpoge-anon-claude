import P.EffectiveAbelianVarieties.RiemannForms.AlgebraicNumbersComputableCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.FieldExistsComputable

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory

section
variable {X : Type} (T : X → X → Bool)

def totalDegreeEqZero (l : List X) : List X := l.foldr (fun x k => bif k.any (T x) then k else x :: k) []

theorem sublistEqTrue (l : List X) : (totalDegreeEqZero T l).Sublist l ∧ ((totalDegreeEqZero T l).Pairwise fun x y => T x y = false) ∧
    ∀ x ∈ l, x ∈ totalDegreeEqZero T l ∨ ∃ y ∈ totalDegreeEqZero T l, T x y = true := by
  induction l with
  | nil => simp [totalDegreeEqZero]
  | cons a l ih =>
    have e : totalDegreeEqZero T (a :: l) = bif (totalDegreeEqZero T l).any (T a) then totalDegreeEqZero T l else a :: totalDegreeEqZero T l := rfl
    cases h : (totalDegreeEqZero T l).any (T a)
    · rw [e, h, Bool.cond_false]
      refine ⟨ih.1.cons_cons a, .cons (by simpa using h) ih.2.1, List.forall_mem_cons.2 ⟨.inl (.head _), fun x m => ?_⟩⟩
      exact (ih.2.2 x m).imp (.tail _) fun ⟨y, p, q⟩ => ⟨y, .tail _ p, q⟩
    · rw [e, h, Bool.cond_true]
      exact ⟨ih.1.cons a, ih.2.1, List.forall_mem_cons.2 ⟨.inr (by simpa using h), ih.2.2⟩⟩

private theorem computableGtAny {α : Type} [Primcodable α] [Primcodable X] {t : α → X → Bool} {l : α → List X}
    (ht : Computable fun x : α × X => t x.1 x.2) (hl : Computable l) : Computable fun a => (l a).any (t a) := by
  have c : Computable fun x : α × X × Bool => t x.1 x.2.1 :=
    ht.comp (g := fun x : α × X × Bool => (x.1, x.2.1)) (Computable.fst.pair (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt .snd))
  refine (ComputableAlgebraicNumbers.affineHeightIdeal.foldr hl (h := fun a y b => bif t a y then true else b) (s := fun _ => false)
    (ComputableAlgebraicNumbers.affineHeightIdeal.condImpl c (.const true) (ComputableAlgebraicNumbers.affineHeightIdeal.snd .snd)) (.const false)).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons y k ih => rw [List.foldr_cons, ih, List.any_cons]; cases t a y <;> rfl

theorem computableGt_70 {α : Type} [Primcodable α] [Primcodable X] {T : α → X → X → Bool} {l : α → List X}
    (hT : Computable fun x : α × X × X => T x.1 x.2.1 x.2.2) (hl : Computable l) :
    Computable fun a => totalDegreeEqZero (T a) (l a) := by
  have k : Computable fun x : α × X × List X => x.2.2 := ComputableAlgebraicNumbers.affineHeightIdeal.snd .snd
  have g : Computable fun x : (α × X × List X) × X => (x.1.1, x.1.2.1, x.2) :=
    (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt .fst).pair ((ComputableAlgebraicNumbers.affineHeightIdeal.computableGt (ComputableAlgebraicNumbers.affineHeightIdeal.snd .fst)).pair .snd)
  have d := computableGtAny (t := fun (x : α × X × List X) y => T x.1 x.2.1 y) ((hT.comp g).of_eq fun _ => rfl) k
  have c : Computable fun x : α × X × List X => x.2.1 :: x.2.2 := Computable.list_cons.comp (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt .snd) k
  exact (ComputableAlgebraicNumbers.affineHeightIdeal.foldr hl (h := fun a x k => bif k.any (T a x) then k else x :: k) (s := fun _ => [])
    (ComputableAlgebraicNumbers.affineHeightIdeal.condImpl d k c) (.const [])).of_eq fun _ => rfl

end

open private MatrixLinearIndependentCondition.comapSubmodule MatrixLinearIndependentCondition.comapSubmoduleIff_5 from P.EffectiveAbelianVarieties.RiemannForms.OriginPoints in
open CategoryTheory in
theorem XIdentityGetCondition.originPoints {K : snocLast} {x : AlgebraicNumbersCarrier} {A B : OverSpecGrpGaloisData K} (h : XIdentityGetCondition x B) (i : IsomorphicImpl A B) :
    XIdentityGetCondition x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : MatrixMvPolynomialMatrixZeroLocus A, (φ P).xIdentity_2 = P.xIdentity_2 ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, MatrixLinearIndependentCondition.comapSubmodule c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [MatrixLinearIndependentCondition.comapSubmoduleIff_5 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (MatrixLinearIndependentCondition.comapSubmoduleIff_5 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (MatrixLinearIndependentCondition.comapSubmoduleIff_5 c f _ y).2 ?_⟩
    have : P.xIdentity_2 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end ExplicitAbelianVarieties
