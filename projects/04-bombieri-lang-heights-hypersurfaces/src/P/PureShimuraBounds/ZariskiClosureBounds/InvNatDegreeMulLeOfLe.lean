import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.primePadicAlgCl_2
open Polynomial Set
section
variable {A : Type} [CommRing A] [Inv A] {S S' : Set A} {i j k d e : ℕ} {a b : A} {f g : A[X]}
def isAlgClosedIsLocalRing : ℕ → Set A → Set A
  | 0, S => insert 0 (insert 1 S)
  | k + 1, S => isAlgClosedIsLocalRing k S ∪ image2 (· + ·) (isAlgClosedIsLocalRing k S) (isAlgClosedIsLocalRing k S) ∪ image2 (· * ·) (isAlgClosedIsLocalRing k S) (isAlgClosedIsLocalRing k S) ∪ (- ·) '' isAlgClosedIsLocalRing k S ∪ (·⁻¹) '' isAlgClosedIsLocalRing k S
theorem up (h : a ∈ isAlgClosedIsLocalRing j S) (l : j ≤ k := by omega) : a ∈ isAlgClosedIsLocalRing k S := by
  induction l with
  | refl => exact h
  | step _ h => exact .inl (.inl (.inl (.inl h)))
theorem coeffEqF : 0 ∈ isAlgClosedIsLocalRing k S := up (j := 0) (.inl rfl)
theorem coeffEqConstantCoeff : 1 ∈ isAlgClosedIsLocalRing k S := up (j := 0) (.inr (.inl rfl))
theorem algebraMapIdentity (h : a ∈ S) : a ∈ isAlgClosedIsLocalRing k S := up (j := 0) (.inr (.inr h))
theorem add (p : a ∈ isAlgClosedIsLocalRing k S) (q : b ∈ isAlgClosedIsLocalRing k S) : a + b ∈ isAlgClosedIsLocalRing (k + 1) S := .inl (.inl (.inl (.inr ⟨a, p, b, q, rfl⟩)))
theorem mul (p : a ∈ isAlgClosedIsLocalRing k S) (q : b ∈ isAlgClosedIsLocalRing k S) : a * b ∈ isAlgClosedIsLocalRing (k + 1) S := .inl (.inl (.inr ⟨a, p, b, q, rfl⟩))
theorem existsCharZeroIsAlgClosed (p : a ∈ isAlgClosedIsLocalRing k S) : -a ∈ isAlgClosedIsLocalRing (k + 1) S := .inl (.inr ⟨a, p, rfl⟩)
theorem fderivIdentity (p : a ∈ isAlgClosedIsLocalRing k S) : a⁻¹ ∈ isAlgClosedIsLocalRing (k + 1) S := .inr ⟨a, p, rfl⟩
theorem intermediateFieldGt (p : a ∈ isAlgClosedIsLocalRing k S) (q : b ∈ isAlgClosedIsLocalRing k S) : a - b ∈ isAlgClosedIsLocalRing (k + 2) S := sub_eq_add_neg a b ▸ add (up p) (existsCharZeroIsAlgClosed q)
theorem mBound_2 (h : S ⊆ isAlgClosedIsLocalRing j S') : isAlgClosedIsLocalRing k S ⊆ isAlgClosedIsLocalRing (j + k) S' := by
  induction k with
  | zero => rintro _ (rfl | rfl | a); exacts [coeffEqF, coeffEqConstantCoeff, h a]
  | succ k t =>
    rintro _ ((((a | ⟨_, p, _, q, rfl⟩) | ⟨_, p, _, q, rfl⟩) | ⟨_, p, rfl⟩) | ⟨_, p, rfl⟩)
    exacts [up (t a), add (t p) (t q), mul (t p) (t q), existsCharZeroIsAlgClosed (t p), fderivIdentity (t p)]
theorem impMonoSubset (h : S ⊆ S') : isAlgClosedIsLocalRing k S ⊆ isAlgClosedIsLocalRing k S' := fun _ a => up (mBound_2 (j := 0) (fun _ b => algebraMapIdentity (h b)) a)
theorem insertSucc (h : S.Finite) : (isAlgClosedIsLocalRing k S).Finite := by
  induction k with
  | zero => exact (h.insert _).insert _
  | succ k t => exact (((t.union (t.image2 _ t)).union (t.image2 _ t)).union (t.image _)).union (t.image _)
theorem mprInProof {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ isAlgClosedIsLocalRing k S) : ∑ i ∈ s, x i ∈ isAlgClosedIsLocalRing (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact coeffEqF
  | cons i s n t =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact add (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem inlMemInr {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ isAlgClosedIsLocalRing k S) : ∏ i ∈ s, x i ∈ isAlgClosedIsLocalRing (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact coeffEqConstantCoeff
  | cons i s n t =>
    rw [Finset.prod_cons, Finset.card_cons]
    exact mul (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem pow (h : a ∈ isAlgClosedIsLocalRing k S) (n : ℕ) : a ^ n ∈ isAlgClosedIsLocalRing (k + n) S := by simpa using inlMemInr (s := .range n) fun _ _ => h
theorem contDiffAtEqFderiv_2 (n : ℕ) : (n : A) ∈ isAlgClosedIsLocalRing n S := by simpa using mprInProof (k := 0) (S := S) (s := .range n) fun _ _ => coeffEqConstantCoeff
omit [Inv A] in
def AddSubmonoidSubmoduleCarrier (d : ℕ) (S : Set A) : Set A[X] := {f | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ S}
omit [Inv A] in
theorem AddSubmonoidSubmoduleCarrier.mono (h : f ∈ AddSubmonoidSubmoduleCarrier d S) (s : S ⊆ S') (l : d ≤ e := by omega) : f ∈ AddSubmonoidSubmoduleCarrier e S' := ⟨h.1.trans l, fun i => s (h.2 i)⟩
omit [Inv A] in
theorem AddSubmonoidSubmoduleCarrier.fin (h : S.Finite) : (AddSubmonoidSubmoduleCarrier d S).Finite := Finite.of_injOn (f := fun (f : A[X]) (i : Fin (d + 1)) => f.coeff i)
  (t := {g | ∀ i, g i ∈ S}) (fun _ a i => a.2 i.1) (fun _ a _ b e => (ext_iff_natDegree_le a.1 b.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩)
  (Finite.pi' fun _ : Fin (d + 1) => h)
namespace AddSubmonoidSubmoduleCarrier
theorem up (h : f ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing j S)) (l : d ≤ e := by omega) (l' : j ≤ k := by omega) : f ∈ AddSubmonoidSubmoduleCarrier e (isAlgClosedIsLocalRing k S) := mono h (fun _ a => primePadicAlgCl_2.up a l') l
theorem optionEquivLeftEqZero (h : a ∈ isAlgClosedIsLocalRing k S) (l : i ≤ d := by omega) : monomial i a ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing k S) :=
  ⟨(natDegree_monomial_le a).trans l, fun j => by rw [coeff_monomial]; split_ifs; exacts [h, coeffEqF]⟩
theorem C (h : a ∈ isAlgClosedIsLocalRing k S) : C a ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing k S) := optionEquivLeftEqZero h
theorem aevalIff : (0 : A[X]) ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing k S) := ⟨Nat.zero_le _, fun _ => coeffEqF⟩
theorem X (l : 1 ≤ d := by omega) : X ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing k S) := optionEquivLeftEqZero coeffEqConstantCoeff
variable (p : f ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing k S))
include p
theorem add (q : g ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing k S)) : f + g ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing (k + 1) S) :=
  ⟨natDegree_add_le_of_degree_le p.1 q.1, fun i => coeff_add f g i ▸ primePadicAlgCl_2.add (p.2 i) (q.2 i)⟩
theorem existsCharZeroIsAlgClosed : -f ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing (k + 1) S) := ⟨(natDegree_neg f).trans_le p.1, fun i => coeff_neg f i ▸ primePadicAlgCl_2.existsCharZeroIsAlgClosed (p.2 i)⟩
theorem intermediateFieldGt (q : g ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing k S)) : f - g ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing (k + 2) S) := sub_eq_add_neg f g ▸ add (up p) (existsCharZeroIsAlgClosed q)
theorem comapIffValuation_2 (h : a ∈ isAlgClosedIsLocalRing k S) : Polynomial.C a * f ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing (k + 1) S) :=
  ⟨(natDegree_C_mul_le a f).trans p.1, fun i => coeff_C_mul f ▸ primePadicAlgCl_2.mul h (p.2 i)⟩
theorem mul (q : g ∈ AddSubmonoidSubmoduleCarrier e (isAlgClosedIsLocalRing k S)) : f * g ∈ AddSubmonoidSubmoduleCarrier (d + e) (isAlgClosedIsLocalRing (k + (d + e) + 2) S) := ⟨natDegree_mul_le_of_le p.1 q.1, fun i => by
  obtain l | l := le_or_gt i (d + e)
  · rw [coeff_mul]; exact primePadicAlgCl_2.up (mprInProof fun x _ => primePadicAlgCl_2.mul (p.2 _) (q.2 _)) (by simp; omega)
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le p.1 q.1).trans_lt l)]; exact coeffEqF⟩
theorem aevalEqPolynomial : derivative f ∈ AddSubmonoidSubmoduleCarrier (d - 1) (isAlgClosedIsLocalRing (k + d + 1) S) := ⟨(natDegree_derivative_le f).trans (Nat.sub_le_sub_right p.1 1), fun i => by
  rw [coeff_derivative, ← Nat.cast_succ]
  obtain l | l := le_or_gt (i + 1) d
  · exact primePadicAlgCl_2.mul (primePadicAlgCl_2.up (p.2 _)) (primePadicAlgCl_2.up (contDiffAtEqFderiv_2 _))
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt l), zero_mul]; exact coeffEqF⟩
theorem ev (h : a ∈ isAlgClosedIsLocalRing k S) : f.eval a ∈ isAlgClosedIsLocalRing (k + 2 * d + 2) S := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
  exact primePadicAlgCl_2.up (mprInProof (k := k + d + 1) fun i m => primePadicAlgCl_2.mul (primePadicAlgCl_2.up (p.2 i)) (primePadicAlgCl_2.up (pow h i) (by simp at m; omega))) (by simp; omega)
theorem natDegreeNeEval (q : g ∈ AddSubmonoidSubmoduleCarrier 1 (isAlgClosedIsLocalRing k S)) : f.comp g ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing (k + d * (d + 3)) S) := by
  induction d generalizing f with
  | zero => rw [eq_C_of_natDegree_le_zero p.1, C_comp]; exact C (p.2 0)
  | succ d t =>
    rw [← f.divX_mul_X_add, add_comp, mul_comp, X_comp, C_comp]
    exact up (add (mul (t ⟨by rw [natDegree_divX_eq_natDegree_tsub_one]; have := p.1; omega, fun i => by rw [coeff_divX]; exact p.2 _⟩) (up q))
      (C (primePadicAlgCl_2.up (p.2 0)))) le_rfl (by ring_nf; omega)
omit p in
theorem evalLePow [Nontrivial A] (m : g.Monic) (n : ℕ) : ∀ k f, g ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing k S) → f ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing k S) → f.degree < n →
    ∃ q ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing (k + 4 * n) S), ∃ r ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing (k + 4 * n) S), f = g * q + r ∧ r.degree < g.degree := by
  induction n with
  | zero => exact fun k f _ p l => ⟨0, aevalIff, f, p, by simp, l.trans_le (zero_le_degree_iff.2 m.ne_zero)⟩
  | succ n t =>
    intro k f a p l
    obtain c | c := lt_or_ge f.degree g.degree
    · exact ⟨0, aevalIff, f, up p, by simp, c⟩
    have o : f ≠ 0 := fun o => m.ne_zero (degree_eq_bot.1 (le_bot_iff.1 (by simpa only [o, degree_zero] using c)))
    have u := div_wf_lemma ⟨c, o⟩ m
    obtain ⟨q, b, r, b', e, l'⟩ := t (k + 3) _ (up a) ⟨(natDegree_le_natDegree u.le).trans p.1, fun i => by
      rw [coeff_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
      exact primePadicAlgCl_2.intermediateFieldGt (primePadicAlgCl_2.up (p.2 i)) (primePadicAlgCl_2.mul (p.2 _) (by split_ifs; exacts [a.2 _, coeffEqF]))⟩
      (u.trans_le (Order.le_of_lt_succ (by exact_mod_cast l)))
    exact ⟨_, up (add b (optionEquivLeftEqZero (primePadicAlgCl_2.up (p.2 f.natDegree)) ((Nat.sub_le _ g.natDegree).trans p.1))), r, up b', by
      rw [← C_mul_X_pow_eq_monomial, coeff_natDegree]; linear_combination e, l'⟩
end AddSubmonoidSubmoduleCarrier
end
section
variable {K K' : Type} [Field K] [Field K'] {S S' : Set (K × K')} {k d : ℕ} {f : (K × K')[X]}
def Z (S : Set (K × K')) : Prop := ∀ u ∈ S, u.1 = 0 ↔ u.2 = 0
theorem Z.fderivIdentity (h : Z S) {u} (m : u ∈ S) (o : u ≠ 0) : u⁻¹ * u = 1 :=
  Prod.ext (inv_mul_cancel₀ fun e => o (Prod.ext e ((h u m).1 e))) (inv_mul_cancel₀ fun e => o (Prod.ext ((h u m).2 e) e))
theorem Z.orderEqLeadingCoeff (h : Z S) (p : f ∈ AddSubmonoidSubmoduleCarrier d S) (o : f ≠ 0) : (C f.leadingCoeff⁻¹ * f).Monic :=
  monic_C_mul_of_mul_leadingCoeff_eq_one (h.fderivIdentity (p.2 _) (leadingCoeff_ne_zero.2 o))
theorem aevalEqOptionEquivLeft (b : K × K') : (f.eval b).1 = (f.map (.fst K K')).eval b.1 := by
  simpa using (eval₂_hom (p := f) (.fst K K') b).symm.trans (eval_map _ _).symm
theorem optionEquivLeftEqAeval_2 (b : K × K') : (f.eval b).2 = (f.map (.snd K K')).eval b.2 := by
  simpa using (eval₂_hom (p := f) (.snd K K') b).symm.trans (eval_map _ _).symm
structure mvPolynomialInProof_96 {A : Type} [CommRing A] (G : ℕ → Set A) : Prop where
  one : 0 ∈ G 0 ∧ 1 ∈ G 0
  st : ∀ k, ∀ a ∈ G k, a ∈ G (k + 1) ∧ -a ∈ G (k + 1) ∧ ∀ b ∈ G k, a + b ∈ G (k + 1) ∧ a * b ∈ G (k + 1)
theorem mvPolynomialInProof_96.up {A : Type} [CommRing A] {G : ℕ → Set A} (g : mvPolynomialInProof_96 G) : Monotone G := monotone_nat_of_le_succ fun k a m => (g.st k a m).1
theorem mvPolynomialEqEval {G : ℕ → Set (K × K')} (g : mvPolynomialInProof_96 G) (s : S ⊆ G 0) (z : Z (G (2 * k))) :
    ∀ u ∈ isAlgClosedIsLocalRing k S, ∃ p ∈ G (2 * k), ∃ q ∈ G (2 * k), IsUnit q ∧ u * q = p := by
  induction k with
  | zero => exact fun u m => ⟨u, by rcases m with rfl | rfl | m; exacts [g.one.1, g.one.2, s m], 1, g.one.2, isUnit_one, mul_one u⟩
  | succ k t =>
    have primrecGtUnpair : G (2 * k) ⊆ G (2 * (k + 1)) := g.up (by omega)
    have m : ∀ {a b}, a ∈ G (2 * k) → b ∈ G (2 * k) → a * b ∈ G (2 * k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
    replace t := t fun u a => z u (primrecGtUnpair a)
    rintro _ ((((a | ⟨x, a, y, b, rfl⟩) | ⟨x, a, y, b, rfl⟩) | ⟨x, a, rfl⟩) | ⟨x, a, rfl⟩) <;> obtain ⟨p, a1, q, a2, a3, a4Impl⟩ := t _ a
    · exact ⟨p, primrecGtUnpair a1, q, primrecGtUnpair a2, a3, a4Impl⟩
    · obtain ⟨p', b1Impl, q', b2Impl, b3Impl, b4Impl⟩ := t _ b
      exact ⟨_, ((g.st _ _ (m a1 b2Impl)).2.2 _ (m b1Impl a2)).1, _, (g.st _ _ (m a2 b2Impl)).1, a3.mul b3Impl, by rw [← a4Impl, ← b4Impl]; ring⟩
    · obtain ⟨p', b1Impl, q', b2Impl, b3Impl, b4Impl⟩ := t _ b
      exact ⟨_, (g.st _ _ (m a1 b1Impl)).1, _, (g.st _ _ (m a2 b2Impl)).1, a3.mul b3Impl, by rw [← a4Impl, ← b4Impl]; ring⟩
    · exact ⟨_, (g.st _ _ (g.st _ _ a1).2.1).1, q, primrecGtUnpair a2, a3, by rw [← a4Impl]; ring⟩
    obtain rfl | o := eq_or_ne p 0
    · exact ⟨0, primrecGtUnpair a1, q, primrecGtUnpair a2, a3, by rw [a3.mul_left_eq_zero.1 a4Impl]; ext <;> simp⟩
    have := IsUnit.of_mul_eq_one_right _ (z.fderivIdentity (primrecGtUnpair a1) o)
    refine ⟨q, primrecGtUnpair a2, p, primrecGtUnpair a1, this, ?_⟩
    obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (isUnit_of_mul_isUnit_left (a4Impl ▸ this))
    rw [← a4Impl]; ext <;> simp [c.ne_zero, c'.ne_zero]
structure subalgebraInProof_9 (r : K → K → Prop) : Prop where
  zero : ∀ x, x = 0 ↔ r x 0 ∧ r 0 x
  sc : ∀ x y z, z ≠ 0 → (r (x * z ^ 2) (y * z ^ 2) ↔ r x y)
variable (r : K → K → Prop) (r' : K' → K' → Prop)
def SubringLamCondition (S : Set (K × K')) : Prop := ∀ u ∈ S, ∀ v ∈ S, r u.1 v.1 ↔ r' u.2 v.2
def Core : Prop := ∀ d S, S.Finite → SubringLamCondition r r' (isAlgClosedIsLocalRing (ack 4 (ack 4 d)) S) → ∀ b, ∃ b', SubringLamCondition r r' (eval (b, b') '' AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing 0 S))
variable {r r'}
omit [Field K] [Field K'] in
theorem SubringLamCondition.mono (h : SubringLamCondition r r' S') (s : S ⊆ S') : SubringLamCondition r r' S := fun u a v b => h u (s a) v (s b)
variable (ρ : subalgebraInProof_9 r) (ρ' : subalgebraInProof_9 r')
include ρ ρ'
theorem SubringLamCondition.z (h : SubringLamCondition r r' S) (o : 0 ∈ S) : Z S := fun u a => by rw [ρ.zero, ρ'.zero]; exact (h u a 0 o).and (h 0 o u a)
theorem SubringLamCondition.mvPolynomialEqEval {G : ℕ → Set (K × K')} (g : mvPolynomialInProof_96 G) (s : S ⊆ G 0) (h : SubringLamCondition r r' (G (2 * k + 2))) : SubringLamCondition r r' (isAlgClosedIsLocalRing k S) := fun u a v b => by
  have t := primePadicAlgCl_2.mvPolynomialEqEval g s ((h.mono (g.up (Nat.le_add_right _ 2))).z ρ ρ' (g.up (Nat.zero_le _) g.one.1))
  obtain ⟨⟨_, a1, q, a2, a3, rfl⟩, _, b1Impl, q', b2Impl, b3Impl, rfl⟩ := And.intro (t u a) (t v b)
  have m : ∀ {k a b}, a ∈ G k → b ∈ G k → a * b ∈ G (k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
  have := h _ (m (m a1 a2) (m b2Impl b2Impl)) _ (m (m b1Impl b2Impl) (m a2 a2))
  obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (a3.mul b3Impl)
  rw [show u * q * q * (q' * q') = u * (q * q') ^ 2 by ring, show v * q' * q' * (q * q) = v * (q * q') ^ 2 by ring] at this
  exact (ρ.sc _ _ _ c.ne_zero).symm.trans (this.trans (ρ'.sc _ _ _ c'.ne_zero))
theorem SubringLamCondition.isIntegralAdjoin {β : K × K'} (h : SubringLamCondition r r' (eval β '' AddSubmonoidSubmoduleCarrier (2 ^ (2 * k + 2)) (isAlgClosedIsLocalRing (8 ^ (2 * k + 2)) S))) : SubringLamCondition r r' (isAlgClosedIsLocalRing k (insert β S)) := by
  refine SubringLamCondition.mvPolynomialEqEval ρ ρ' (G := fun j => eval β '' AddSubmonoidSubmoduleCarrier (2 ^ j) (isAlgClosedIsLocalRing (8 ^ j) S)) ⟨⟨⟨_, AddSubmonoidSubmoduleCarrier.C coeffEqF, eval_C⟩, _, AddSubmonoidSubmoduleCarrier.C coeffEqConstantCoeff, eval_C⟩, ?_⟩ ?_ h
  · rintro j _ ⟨f, p, rfl⟩
    have := Nat.pow_le_pow_left (show 2 ≤ 8 by omega) j
    have := Nat.two_pow_pos j
    exact ⟨⟨f, AddSubmonoidSubmoduleCarrier.up p, rfl⟩, ⟨_, AddSubmonoidSubmoduleCarrier.up (AddSubmonoidSubmoduleCarrier.existsCharZeroIsAlgClosed p), eval_neg _ _⟩, by
      rintro _ ⟨g, q, rfl⟩; exact ⟨⟨_, AddSubmonoidSubmoduleCarrier.up (AddSubmonoidSubmoduleCarrier.add p q), eval_add⟩, _, AddSubmonoidSubmoduleCarrier.up (AddSubmonoidSubmoduleCarrier.mul p q), eval_mul⟩⟩
  · rintro _ (rfl | a); exacts [⟨_, AddSubmonoidSubmoduleCarrier.X, eval_X⟩, ⟨_, AddSubmonoidSubmoduleCarrier.C (algebraMapIdentity a), eval_C⟩]
end
end PureShimuraBounds.primePadicAlgCl_2
