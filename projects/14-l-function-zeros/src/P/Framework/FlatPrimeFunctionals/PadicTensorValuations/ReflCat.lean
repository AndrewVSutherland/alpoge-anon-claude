module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.CatIteEqLeft
public import P.Framework.GaussianModelRealization.FlatEvaluations.Local

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

abbrev SetoidCarrier_2 (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

def inlInr_44 : Option (κ × E) → MoveCarrier E
  | none => .inl true
  | some q => .inr q.2

def subfieldInProof_21 (R : SetoidCarrier_2 κ E Ω) (i : κ) : MoveCarrier E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def comapDistinct (r : ρ) (i : κ) : MoveCarrier E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def setoidCarrier (R : SetoidCarrier_2 κ E Ω) (S : Finset (MoveCarrier E)) (M : Type) : SetoidCarrier_2 κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (inlInr_44 q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem iffSetoidCarrierInlInr {R : SetoidCarrier_2 κ E Ω} {S : Finset (MoveCarrier E)} {q} {a b : Ω × M} :
    setoidCarrier R S M q a b ↔ R q a.1 b.1 ∧ (inlInr_44 q ∈ S → a.2 = b.2) := Iff.rfl

theorem iffSubfieldSetoidCarrier {R : SetoidCarrier_2 κ E Ω} {S : Finset (MoveCarrier E)} (ho : .inl false ∈ S) (i : κ)
    (p : MoveCarrier E) (a b : Ω × M) :
    subfieldInProof_21 (setoidCarrier R S M) i p a b ↔ subfieldInProof_21 R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | e
  · change (⊥ : Setoid (Ω × M)) a b ↔ (⊥ : Setoid Ω) a.1 b.1 ∧ _
    simp only [Setoid.bot_def, ho, true_implies]
    exact Prod.ext_iff
  all_goals exact Iff.rfl

structure RealDepData (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : GNonnegMonoGNonnegData (MoveCarrier E)
  v : Matrix ρ κ ℤ
  P : InjInjectiveCatData (MoveCarrier E)
  mvPolynomialInProof_57 : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace RealDepData
variable (C : RealDepData ρ κ E)

def encodeBound (R : SetoidCarrier_2 κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → MoveCarrier E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (comapDistinct r i p, {ω' | subfieldInProof_21 R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem encodeBoundIffComapDistinct (R : SetoidCarrier_2 κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : MoveCarrier E) :
    C.encodeBound R (.inl (r, i, ω)) p = C.encodeBound R (.inl (r', i', ω')) p ↔
      comapDistinct r i p = comapDistinct r' i' p ∧ subfieldInProof_21 R i p ω ω' := by
  simp only [encodeBound, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun hi => ?_
  have hs : subfieldInProof_21 R i' p = subfieldInProof_21 R i p := by rcases p with (_ | _) | _ <;> simp_all [subfieldInProof_21, comapDistinct]
  rw [hs]
  set s := subfieldInProof_21 R i p
  refine ⟨fun h => ?_, fun h => Set.ext fun x => ⟨s.trans' (s.symm' h), s.trans' h⟩⟩
  have : ω' ∈ {x | s ω' x} := s.refl' ω'
  rwa [← h] at this

theorem injectiveEncodeBound_2 (R : SetoidCarrier_2 κ E Ω) : Function.Injective (C.encodeBound R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨hi : Sum.inl i = .inl i', h0 : (⊥ : Setoid Ω) ω ω'⟩ :=
      (C.encodeBoundIffComapDistinct R r r' i i' ω ω' _).1 (congrFun h (.inl false))
    obtain ⟨hr : Sum.inr r = .inr r', -⟩ :=
      (C.encodeBoundIffComapDistinct R r r' i i' ω ω' _).1 (congrFun h (.inl true))
    rw [Setoid.bot_def] at h0
    cases hi; cases hr; rw [h0]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · exact congrArg _ (C.P.inj (funext fun p => Sum.inr_injective (congrFun h p)))

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def inlGt (R : SetoidCarrier_2 κ E Ω) : InjInjectiveCatData (MoveCarrier E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.encodeBound R
  inj := C.injectiveEncodeBound_2 R

def wt (R : SetoidCarrier_2 κ E Ω) (β : κ → ℝ) : (C.inlGt R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.mvPolynomialInProof_57

def matrixDep_2 (R : SetoidCarrier_2 κ E Ω) (β : κ → ℝ) : ℝ := (C.inlGt R).val C.φ (.inl false) (C.wt R β)

theorem inlGtNeZero_2 [Nonempty Ω] (R : SetoidCarrier_2 κ E Ω) : ∃ u, (C.inlGt R).c u ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  simp only [inlGt]
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  exacts [⟨.inl (r, i, ω), Int.cast_ne_zero.2 h⟩, ⟨.inr u, h⟩]

theorem matrixDepBound_3 [Nonempty Ω] (R : SetoidCarrier_2 κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, β i ≤ β' i + c) :
    C.matrixDep_2 R β ≤ C.matrixDep_2 R β' + c := by
  refine InjInjectiveCatData.addBound_90 _ _ (C.inlGtNeZero_2 R) ?_
  rintro (⟨r, i, ω⟩ | u)
  exacts [h i, le_add_of_nonneg_right hc]

theorem matrixDepBound_2 [Nonempty Ω'] {R' : SetoidCarrier_2 κ E Ω'} {R : SetoidCarrier_2 κ E Ω} (e : Ω' → Ω)
    (he : Function.Injective e) (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) :
    C.matrixDep_2 R' β ≤ C.matrixDep_2 R β := by
  have hs : ∀ i p a b, subfieldInProof_21 R i p (e a) (e b) → subfieldInProof_21 R' i p a b := by
    rintro i ((_ | _) | _) a b hab
    · change (⊥ : Setoid Ω) (e a) (e b) at hab
      change (⊥ : Setoid Ω') a b
      rw [Setoid.bot_def] at hab ⊢
      exact he hab
    all_goals exact h _ _ _ hab
  refine InjInjectiveCatData.valuationLeMul_2 (N := C.inlGt R) (N' := C.inlGt R') _ _
    (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id) (by rintro (_ | _) <;> rfl) ?_ ?_ (C.inlGtNeZero_2 R')
    (by rintro (_ | _) <;> exact le_rfl)
  · rintro (⟨r, i, a⟩ | u) (⟨r', i', b⟩ | u') v hvImpl
    · exact (C.encodeBoundIffComapDistinct R' r r' i i' a b v).2
        (((C.encodeBoundIffComapDistinct R r r' i i' (e a) (e b) v).1 hvImpl).imp_right (hs _ _ _ _))
    all_goals simp_all [inlGt, encodeBound]
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', a⟩ | u', hu⟩ := hu (.inl false)
      · obtain ⟨-, rfl⟩ := (C.encodeBoundIffComapDistinct R r' r i' i (e a) ω _).1 hu
        exact ⟨.inl (r, i, a), rfl⟩
      · cases hu
    · exact ⟨.inr u, rfl⟩

theorem matrixDepIdentity [Nonempty Ω'] {R' : SetoidCarrier_2 κ E Ω'} {R : SetoidCarrier_2 κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.matrixDep_2 R' β = C.matrixDep_2 R β := by
  have : Nonempty Ω := .map e ‹_›
  refine le_antisymm (C.matrixDepBound_2 e e.injective (fun q a b => (h q a b).1) β)
    (C.matrixDepBound_2 e.symm e.symm.injective (fun q a b hab => ?_) β)
  simpa using (h q _ _).2 hab

theorem matrixDepIdentity_3 [Nonempty Ω] [Fintype M] [Nonempty M] (R : SetoidCarrier_2 κ E Ω) {S : Finset (MoveCarrier E)}
    (ho : .inl false ∈ S) (β : κ → ℝ) :
    C.matrixDep_2 (setoidCarrier R S M) β = C.matrixDep_2 R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 : C.matrixDep_2 (setoidCarrier R S M) β =
      ((C.inlGt R).cat Sum.isLeft ho m₀).val C.φ _ fun a => C.wt R β a.1 :=
    InjInjectiveCatData.aevalEqC _ _ (Sum.elim (fun x => ⟨(.inl (x.1, x.2.1, x.2.2.1), x.2.2.2), .inl rfl⟩)
      fun u => ⟨(.inr u, m₀), .inr rfl⟩) ?hs (by rintro (_ | _) <;> rfl) ?hl (C.inlGtNeZero_2 _)
      (by rintro (_ | _) <;> rfl)
  have h2 := InjInjectiveCatData.catEqLog (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl)
    (C.inlGtNeZero_2 R) (C.wt R β)
  rw [h1, h2]
  unfold matrixDep_2
  refine le_antisymm ?_ ?_ <;>
    refine (InjInjectiveCatData.addBound_90 (c := 0) _ _ (C.inlGtNeZero_2 R) ?_).trans (add_zero _).le <;>
    rintro (_ | _) <;> simp [inlGt, wt, encodeBound, comapDistinct]
  case hs =>
    rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, hm⟩
    · exact ⟨.inl (r, i, ω, m), rfl⟩
    · obtain rfl : m = m₀ := hm.resolve_left (by simp [inlGt, encodeBound])
      exact ⟨.inr u, rfl⟩
  case hl =>
    rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') v
    · simp only [InjInjectiveCatData.cat, inlGt, Sum.elim_inl, Prod.mk.injEq]
      rw [encodeBoundIffComapDistinct, encodeBoundIffComapDistinct, iffSubfieldSetoidCarrier ho]
      by_cases hvImpl : v ∈ S <;> simp [hvImpl, and_assoc]
    all_goals simp [InjInjectiveCatData.cat, inlGt, encodeBound]

theorem matrixDepIdentity_2 [Nonempty Ω] (R : SetoidCarrier_2 κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (MoveCarrier E)) (ho : ∀ k, .inl false ∈ S k)
    {R' : SetoidCarrier_2 κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, inlInr_44 p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.matrixDep_2 R' β = C.matrixDep_2 R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω with
  | zero =>
    rw [C.matrixDepIdentity (R := R) (Equiv.prodUnique Ω _) fun p a b => by simp [h]]
    simp
  | succ q ih =>
    have : ∀ k, Nonempty (Fin (n k)) := fun k => ⟨⟨0, hn k⟩⟩
    let e := (Equiv.prodAssoc Ω (Fin (n 0)) (∀ k : Fin q, Fin (n k.succ))).trans
      ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.matrixDepIdentity e (R := R') (R' := fun p => (R' p).comap e) (fun _ _ _ => Iff.rfl),
      ih (setoidCarrier R (S 0) _) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        ?_,
      matrixDepIdentity_3 _ _ (ho 0)]
    · congr 1
      funext i
      rw [Fin.sum_univ_succ, Fintype.card_fin]
      ring
    · rintro p ⟨⟨ω, m⟩, f⟩ ⟨⟨ω', m'⟩, f'⟩
      simp [e, h, Setoid.comap_rel, iffSetoidCarrierInlInr, Fin.forall_fin_succ, and_assoc]

end RealDepData
end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
