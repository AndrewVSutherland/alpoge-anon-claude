module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodulesEqProd

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
open mvPolynomialMatrix
variable {A B ι : Type} [Fintype ι] {c : ι → mvPolynomialMatrix A} {e : mvPolynomialMatrix (ι × A)}

theorem locInProof_47 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aevalIdentity_3 (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, e.supportLeUniv (n i y) ≤ (c i).supportLeUniv y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (fromBlocksIdentity : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, fromBlocksIdentity l i = fromBlocksIdentity l j)
    (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = fromBlocksIdentity l i) :
    e.Loc (detEqFromCols c) := by
  refine Loc.locInProof_28 n hT hw (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = fromBlocksIdentity l (x' none))
    (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun i y x => ⟨fun H => funext fun l => ?_, ?_⟩
  · rcases j with q | l
    · simp only [Sum.elim_inl, h (g q) rfl, h' (some q) (hd q).symm]
    · have eq (q) (hq : g q = l) := h' (some q) ((hd q).symm.trans (congrArg e.d hq))
      have evalIdentity := (hbl l).elim (fun h0 => congrArg (fromBlocksIdentity l) (h' none h0.symm)) fun hc => hc _ _
      simp only [Sum.elim_inr, h l rfl, evalIdentity]
      exact propext (imp_congr (forall₂_congr fun q hq => by rw [eq q hq]) Iff.rfl)
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (H (.inl ⟨i, l'⟩) (y l') (supIdentityIdentity_4 y l')).trans (hr i y l').symm
    · push_neg at hl
      exact (H (.inr l) fun ⟨j, l'⟩ hq =>
        supIdentityEqNone y (fun hj => by subst hj; exact hl l' hq) l').trans (hn i y l hl).symm
  · rintro rfl (⟨j, l⟩ | l)
    · intro v hvImpl
      by_cases hj : j = i
      · subst hj
        obtain rfl := Option.some.inj ((supIdentityIdentity_4 y l).symm.trans hvImpl)
        exact hr _ y l
      · simp [supIdentityEqNone y hj l] at hvImpl
    · exact fun H => hn i y l fun l' hl' =>
        Option.some_ne_none _ ((supIdentityIdentity_4 y l').symm.trans (H _ hl'))

theorem locInProof_27 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aevalIdentity_3 (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).supportLeUniv y ≤ e.supportLeUniv (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (detEqFromCols c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (detEqFromCols c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = supIdentity c i y) : (detEqFromCols c).Loc e := by
  refine Loc.locInProof_5 (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (aevalIdentityMemSubmonoid (detEqFromCols c).d (fun o x x' => x o = φ x' o) (fun o x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hn, supIdentityIdentity_2]) fun ω x y _ h => ?_
  · simp only [h o rfl, hφ o x₁' x₂' h']
  · obtain rfl := (aevalIdentityIffP.1 h).trans (hn _ _)
    exact (supIdentityIdentity_3 y).trans_le (hw _ y)

theorem locLab (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aevalIdentity_3 (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).supportLeUniv y ≤ e.supportLeUniv (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (detEqFromCols c).Loc (e.lab id Prod.fst e.d) := by
  classical
  let m (i) (y : ∀ l, (c i).X l) : ∀ l, (e.lab id Prod.fst e.d).X l := Sum.rec (n i y) fun _ => i
  refine locInProof_27 m (fun ω x => ?_)
    (fun i y => (hw i y).trans_eq (labEqInl _ _ _ _ (m i y)).symm)
    (fun x => Option.rec (x (.inr l₀)) fun q =>
      if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    (fun o x x' h => ?_) fun i y => (iffSupIdentity _).2
      ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans
      (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((aevalIdentityIdentity_4 _ _).symm.trans
      (congrArg aevalIdentity_3 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rcases o with _ | q
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none)
        (h (.inr (g q)) (hd q)) (h (.inl (g q)) (hd q))

theorem labGtLoc_2 (idx : (∀ l, e.X l) → ι)
    (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.lab id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.locInProof_10 (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => aevalIdentity_3 (x (.inr ()) = idx fun l => x (.inl l)))
    (ProdCoeSortCondition.zModIff (z := 0) fun x₁ x₂ _ _ h _ => by
      simp only [h (.inr ()) rfl, hi _ _ fun l => h (.inl l)])
    (fun ω x => ?_) fun _ x _ => (labEqInl _ _ _ _ x).le
  show _ * e.T ω _ = _
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · rw [h0, mul_zero, mul_zero]
  · exact congrArg (· * _) (congrArg aevalIdentity_3 (propext
      ⟨fun H => (H ()).trans (h ω _ h0).symm, fun H _ => H.trans (h ω _ h0)⟩))

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → mvPolynomialMatrix A) (a' : ι' → mvPolynomialMatrix B)

def comapSubmodule_7 : mvPolynomialMatrix ((ι × ι') × A × B) :=
  ((detEqFromCols a).mul (detEqFromCols a')).comapSubmodule fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def recInProof_8 (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) :
    ∀ l, (comapSubmodule_7 a a').X l :=
  Sum.rec (supIdentity a p.1 fun l => y (.inl l)) (supIdentity a' p.2 fun l => y (.inr l))

private def comapSubmodule_14 : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (comapSubmodule_7 a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem comapSubmoduleEqAevalIdentity (ω x) : (comapSubmodule_7 a a').T ω x =
    ∑ y, aevalIdentity_3 (x = recInProof_8 a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (supIdentityIdentity_2 ..) (supIdentityIdentity_2 ..)).trans
    ((inlEqSum (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans
      (sum_congr rfl fun y _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)))
  refine (aevalIdentityIdentity_4 _ _).symm.trans (congrArg aevalIdentity_3 (propext
    ⟨fun h => funext (Sum.rec (congrFun h.1) (congrFun h.2)), ?_⟩))
  rintro rfl
  exact ⟨rfl, rfl⟩

private theorem comapSubmoduleIdentity_88 (p y) :
    (comapSubmodule_7 a a').supportLeUniv (recInProof_8 a a' p y) = ((a p.1).mul (a' p.2)).supportLeUniv y :=
  (mvPolynomialMatrix.inlIdentity_4 (detEqFromCols a) (detEqFromCols a') _).trans ((congrArg₂ (· + ·) (supIdentityIdentity_3 _) (supIdentityIdentity_3 _)).trans
    (mvPolynomialMatrix.inlIdentity_4 _ _ y).symm)

private theorem comapSubmoduleIdentity_69 (q) :
    (comapSubmodule_7 a a').d (comapSubmodule_14 a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem comapSubmoduleGt_2 : (comapSubmodule_7 a a').Loc (detEqFromCols fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine locInProof_47 (recInProof_8 a a') (comapSubmoduleEqAevalIdentity a a') (fun p y => (comapSubmoduleIdentity_88 a a' p y).le)
    (comapSubmodule_14 a a') (comapSubmoduleIdentity_69 a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => some v | ⟨_, .inr _⟩, v => some v)
    (fun i y l => by rcases l with l | l <;> exact supIdentityIdentity_4 _ l)
    (fun l i => match l with
      | .inl none => i.1 | .inr none => i.2 | .inl (some _) => none | .inr (some _) => none)
    (fun l => match l with
      | .inl none | .inr none => .inl rfl
      | .inl (some _) | .inr (some _) => .inr fun _ _ => rfl) fun i y l h => ?_
  rcases l with (_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)
  exacts [rfl, supIdentityEqNone _ (fun hj => by subst hj; exact h (.inl l) rfl) l, rfl,
    supIdentityEqNone _ (fun hj => by subst hj; exact h (.inr l) rfl) l]

theorem locGt_5 : (detEqFromCols fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((comapSubmodule_7 a a').lab id Prod.fst (comapSubmodule_7 a a').d) := by
  refine locLab (recInProof_8 a a') (comapSubmoduleEqAevalIdentity a a') (fun p y => (comapSubmoduleIdentity_88 a a' p y).ge)
    (comapSubmodule_14 a a') (comapSubmoduleIdentity_69 a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => v | ⟨_, .inr _⟩, v => v)
    (fun i y l => by rcases l with l | l <;> exact supIdentityIdentity_4 _ l) (l₀ := .inl none) rfl

theorem comapSubmoduleGtLoc :
    ((comapSubmodule_7 a a').lab id Prod.fst fun _ : Unit => 0).Loc (comapSubmodule_7 a a') :=
  labGtLoc_2 (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ hx => Prod.ext
      (congrFun (strictMonoEqValuation (left_ne_zero_of_mul hx)).choose_spec none)
      (congrFun (strictMonoEqValuation (right_ne_zero_of_mul hx)).choose_spec none)
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → mvPolynomialMatrix A)

def productSubmodulesComapSubmodule (P : Type) [Fintype P] : mvPolynomialMatrix ((P → ι) × (P → A)) :=
  (mvPolynomialMatrix.productSubmodules fun _ : P => detEqFromCols a).comapSubmodule fun ω p => (ω.1 p, ω.2 p)

omit [DecidableEq P] in
private def supIdentity_14 (f : P → ι) (y : ∀ l, (mvPolynomialMatrix.productSubmodules fun p => a (f p)).X l) : ∀ l, (productSubmodulesComapSubmodule a P).X l :=
  fun l => supIdentity a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem aevalIdentityIdentity_75 (ω : (P → ι) × (P → A)) (x) : (productSubmodulesComapSubmodule a P).T ω x =
    ∑ y, aevalIdentity_3 (x = supIdentity_14 a ω.1 y) * (mvPolynomialMatrix.productSubmodules fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => supIdentityIdentity_2 a _ _).trans ((Fintype.prod_sum _).trans
    (Fintype.sum_equiv (Equiv.piCurry _).symm _ _ fun Y => ?_))
  refine prod_mul_distrib.trans (congrArg (· * _) ((aevalIdentityIdentity_16 _).symm.trans (congrArg aevalIdentity_3
    (propext ⟨fun H => funext fun l => congrFun (H l.1) l.2, ?_⟩))))
  rintro rfl p
  rfl

omit [DecidableEq P] in
private theorem supIdentityEqProductSubmodules (f : P → ι) (y) :
    (productSubmodulesComapSubmodule a P).supportLeUniv (supIdentity_14 a f y) = (mvPolynomialMatrix.productSubmodules fun p => a (f p)).supportLeUniv y :=
  (mvPolynomialMatrix.productSubmodulesEqSum (fun _ : P => detEqFromCols a) (supIdentity_14 a f y)).trans
    ((sum_congr rfl fun p _ => supIdentityIdentity_3 fun l => y ⟨p, l⟩).trans (mvPolynomialMatrix.productSubmodulesEqSum _ y).symm)

theorem productSubmodulesGt_3 : (productSubmodulesComapSubmodule a P).Loc (detEqFromCols fun f : P → ι => mvPolynomialMatrix.productSubmodules fun p => a (f p)) := by
  refine locInProof_47 (supIdentity_14 a) (aevalIdentityIdentity_75 a) (fun f y => (supIdentityEqProductSubmodules a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ v => some v)
    (fun _ _ l => supIdentityIdentity_4 _ l.2)
    (fun l f => match l with | ⟨p, none⟩ => f p | ⟨_, some _⟩ => none)
    (fun l => match l with | ⟨_, none⟩ => .inl rfl | ⟨_, some _⟩ => .inr fun _ _ => rfl)
    fun f y l h => ?_
  rcases l with ⟨p, _ | ⟨j, l⟩⟩
  exacts [rfl, supIdentityEqNone _ (fun (hj : j = f p) => by subst hj; exact h ⟨p, l⟩ rfl) l]
end pi

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
