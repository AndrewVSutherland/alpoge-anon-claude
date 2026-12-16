module

public import P.Framework.DyadicCycleBound.SumProductFormulas.Val
import P.Framework.DyadicCycleBound.SumProductFormulas.ExistsLift

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [V₀ : Val]
lemma submoduleEqMul (p q : Prop) : (adjoinEqTop (p ∧ q) : submoduleInProof_3) = adjoinEqTop p * adjoinEqTop q := (mulIdentity_11 p q).symm
lemma submoduleEqProd {J : Type} [Fintype J] (p : J → Prop) : (adjoinEqTop (∀ j, p j) : submoduleInProof_3) = ∏ j, adjoinEqTop (p j) :=
  (prodIdentity p).symm
lemma submoduleSubmoduleGt_5.sumEqCountP {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (adjoinEqTop (p b) : submoduleInProof_3) = adjoinEqTop q := by
  simp only [h, ← mulIdentity_11]
  simp [indepInProof_5]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → submoduleInProof_3}

namespace submoduleInProof_14
lemma mono (h : submoduleInProof_14 s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : submoduleInProof_14 s' Ψ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).symm.trans (h3 x)⟩
lemma comp (h : submoduleInProof_14 s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, CompCondition fun x => g x i) :
    submoduleInProof_14 s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ hφ using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).intermediateFieldGt fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => ?_⟩
  refine (h3 (g x)).trans (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  rw [MatrixOverCondition.evalIdentity_16]
  congr 1
  funext t
  dsimp only
  rcases arg c t with i | b
  exacts [hφ i x, rfl]
lemma val {f g k : (ι → F) → F} (hf : CompCondition f) (hg : CompCondition g) (hk : CompCondition k) (p : F → F → F → submoduleInProof_3)
    (hp : ∀ a b c, SignTypeExactsCondition (p a b c) := by submoduleInProof_697) : submoduleInProof_14 1 fun x => p (f x) (g x) (k x) := by
  obtain ⟨i, φ, hf⟩ := hf
  obtain ⟨j, ψ, hg⟩ := hg
  obtain ⟨l, χ, hk⟩ := hk
  choose q hq using hp
  exact ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim (fun t => .inl (![i, j, l] t))
    fun _ => .inl i, fun _ => .inl fun v => q (φ (v 0)) (ψ (v 1)) (χ (v 2)), by simp, by simp,
    fun x => by
      rw [Fintype.sum_unique, Fintype.prod_unique]; simp only [hf, hg, hk]; exact hq _ _ _⟩
lemma matrixEqAeval [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.SrcCompatAevalIffTgtData i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, CompCondition (g · k)) : submoduleInProof_14 1 fun x => DyadicCycleBound.mono i (ψ (g x)) := by
  obtain ⟨t, e, ht, hψ⟩ := h
  choose r φ hr using hg
  refine ⟨Empty, Unit, inferInstance, inferInstance,
      fun _ => Sum.elim (fun _ => .inl (Classical.arbitrary ι))
      fun j => .inl (Function.extend e r (fun _ => Classical.arbitrary ι) j),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  have hx : g x = fun k => φ k (x (r k)) := funext fun k => hr k x
  simp [MatrixOverCondition.ev, ht, hψ, e.injective.extend_apply, hx]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @submoduleInProof_14 V _ s Φ) : @submoduleInProof_14 V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hf using fun c => MatrixOverCondition.exists_liftImpl h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => (hf c _).symm)⟩
lemma lift (H : SubmoduleValCondition s Φ) : submoduleInProof_14 s Φ := lift' (Val.valInProof_4 _) H
lemma ackMembership {f g k : (ι → F) → F} (hf : CompCondition f) (hg : CompCondition g) (hk : CompCondition k) (p : F → F → F → Prop) :
    submoduleInProof_14 1 fun x => adjoinEqTop (p (f x) (g x) (k x)) := val hf hg hk fun a b c => adjoinEqTop (p a b c)
lemma prodMemCard {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → submoduleInProof_3} (h : ∀ j, submoduleInProof_14 (s j) (Φ j)) :
    submoduleInProof_14 (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C iA iC arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id fun a => ⟨c.1, a⟩,
    fun c => rel c.1 c.2, by simpa using Finset.sum_le_sum fun j _ => h1 j,
    by simpa using Finset.sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  refine ((Finset.prod_congr rfl fun j _ => h3 j x).trans (prodEqSum_2 _).symm).trans
    (Finset.sum_congr rfl fun u _ => ?_)
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
  congr 1
  funext t
  dsimp only
  rcases arg j c t with i | a <;> rfl
lemma mul (h : submoduleInProof_14 s Φ) (h' : submoduleInProof_14 s' Ψ) : submoduleInProof_14 (s + s') fun x => Φ x * Ψ x :=
  (prodMemCard (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by
    cases b
    exacts [h', h]).mono (by simp [Fintype.sum_bool]) fun x => by simp [Fintype.prod_bool]
lemma depGt {p q : (ι → F) → Prop} (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) (h' : submoduleInProof_14 s' fun x => adjoinEqTop (q x)) :
    submoduleInProof_14 (s + s') fun x => adjoinEqTop (p x ∧ q x) := (h.mul h').mono le_rfl fun x => mulIdentity_11 _ _
lemma mprInProof {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) :
    submoduleInProof_14 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, inferInstance, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simp; omega, by omega, fun x => ?_⟩
  refine Eq.trans ?_ (inlEqSum _).symm
  refine Finset.sum_congr rfl fun b _ => (h3 _).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  congr 1
  funext t
  dsimp only
  rcases arg c t with (i | b') | a' <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    submoduleInProof_14 (Fintype.card B + s) fun x => adjoinEqTop (q x) :=
  h.mprInProof.mono le_rfl fun x => submoduleSubmoduleGt_5.sumEqCountP (p := fun b => p (Sum.elim x b)) (f x) (e x)
end submoduleInProof_14

private lemma aIdentity_77 (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma addIff_22 (a b c E C o : F) (A B : ℕ) :
    (((E = a + b ∧ (E = 0 → C = c)) ∧ (E = 1 → C = b)) ∧ (o = 1 ↔ A < B ∨ A = B ∧ C = 1)) ↔
      (E = a + b ∧ C = if a = b then c else b) ∧
        (o = 1 ↔ a.val + 2 * A < b.val + 2 * B ∨ a.val + 2 * A = b.val + 2 * B ∧ c = 1) := by
  refine (and_congr_left' ?_).trans (and_congr_right fun hE => iff_congr Iff.rfl ?_)
  · revert a b c E C
    decide
  · obtain ⟨-, rfl⟩ := hE
    rcases aIdentity_77 a with rfl | rfl <;> rcases aIdentity_77 b with rfl | rfl <;> rcases aIdentity_77 c with rfl | rfl <;>
      simp +decide [ZMod.val_one] <;> first | omega | (constructor <;> intro <;> omega)

lemma submoduleSubmoduleGt_5.submoduleGt_7 (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F},
    (∀ i, CompCondition fun x => a x i) →
    (∀ i, CompCondition fun x => b x i) → CompCondition ci → CompCondition co →
    submoduleInProof_14 (5 * n + 1) fun x =>
      adjoinEqTop (co x = 1 ↔ normedFieldEqNorm (a x) < normedFieldEqNorm (b x) ∨ normedFieldEqNorm (a x) = normedFieldEqNorm (b x) ∧ ci x = 1) := by
  induction n with
  | zero =>
    intro ι a b ci co ha hb hci hcoImpl
    exact submoduleInProof_14.mono (submoduleInProof_14.ackMembership hcoImpl hci hci fun o c _ => (o = 1 ↔ c = 1)) le_rfl fun x => by simp [sumIdentity]
  | succ n ih =>
    intro ι a b ci co ha hb hci hcoImpl
    have E := CompCondition.existsArithmeticAbelianHeights (ι := ι ⊕ Bool) (.inr false)
    have C := CompCondition.existsArithmeticAbelianHeights (ι := ι ⊕ Bool) (.inr true)
    have hn : ∀ v : Fin (n + 1) → F, normedFieldEqNorm v = (v 0).val + 2 * normedFieldEqNorm fun i => v i.succ := fun v => by
      simp only [sumIdentity, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    refine submoduleInProof_14.mono (submoduleInProof_14.elim (submoduleInProof_14.depGt (submoduleInProof_14.depGt (submoduleInProof_14.depGt
      (submoduleInProof_14.ackMembership E ((ha 0).supportEqAlgebraMap Sum.inl) ((hb 0).supportEqAlgebraMap Sum.inl) fun e u v => e = u + v)
      (submoduleInProof_14.ackMembership E C (hci.supportEqAlgebraMap Sum.inl) fun e c d => e = 0 → c = d))
      (submoduleInProof_14.ackMembership E C ((hb 0).supportEqAlgebraMap Sum.inl) fun e c v => e = 1 → c = v))
      (ih (fun i => (ha i.succ).supportEqAlgebraMap Sum.inl) (fun i => (hb i.succ).supportEqAlgebraMap Sum.inl) C
        (hcoImpl.supportEqAlgebraMap Sum.inl)))
      (fun x t => if t then (if a x 0 = b x 0 then ci x else b x 0) else a x 0 + b x 0)
      fun x t => ?_) (by simp only [Fintype.card_bool]; omega) fun _ => rfl
    rw [hn (a x), hn (b x), funext_iff, Bool.forall_bool]
    exact addIff_22 ..

private lemma compIff (t : Unit → F) (A B A' B' N : ℕ) (hA : A' < N) (hB : B' < N) :
    ((t () = 1 ↔ A' < B' ∨ A' = B' ∧ (0 : F) = 1) ∧ ((1 : F) = 1 ↔ A < B ∨ A = B ∧ t () = 1)) ↔
      t = (fun _ => Comp.adjoinEqTop (A' < B')) ∧ A * N + A' < B * N + B' := by
  rw [show t = (fun _ => Comp.adjoinEqTop (A' < B')) ↔ t () = Comp.adjoinEqTop (A' < B') from
    ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩]
  generalize t () = u
  have key : A < B ∨ A = B ∧ A' < B' ↔ A * N + A' < B * N + B' := by
    rcases lt_trichotomy A B with h1 | rfl | h1
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
    · omega
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
  rcases aIdentity_77 u with rfl | rfl <;> by_cases hx : A' < B' <;> simp +decide [hx, Comp.adjoinEqTop, ← key]

lemma submoduleInProof_14.xLeExp_2 [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, CompCondition fun x => a x i) (hb : ∀ i, CompCondition fun x => b x i) (ha' : ∀ i, CompCondition fun x => a' x i)
    (hb' : ∀ i, CompCondition fun x => b' x i) : submoduleInProof_14 (5 * (n + n') + 3) fun x =>
      adjoinEqTop (normedFieldEqNorm (a x) * 2 ^ n' + normedFieldEqNorm (a' x) < normedFieldEqNorm (b x) * 2 ^ n' + normedFieldEqNorm (b' x)) := by
  have u := CompCondition.existsArithmeticAbelianHeights (ι := ι ⊕ Unit) (.inr ())
  exact submoduleInProof_14.mono (submoduleInProof_14.elim (submoduleInProof_14.depGt (submoduleSubmoduleGt_5.submoduleGt_7 n' (fun i => (ha' i).supportEqAlgebraMap Sum.inl)
    (fun i => (hb' i).supportEqAlgebraMap Sum.inl) (CompCondition.const 0) u)
    (submoduleSubmoduleGt_5.submoduleGt_7 n (fun i => (ha i).supportEqAlgebraMap Sum.inl) (fun i => (hb i).supportEqAlgebraMap Sum.inl) u (CompCondition.const 1)))
    (fun x _ => Comp.adjoinEqTop (normedFieldEqNorm (a' x) < normedFieldEqNorm (b' x))) fun x t =>
      compIff t (normedFieldEqNorm (a x)) (normedFieldEqNorm (b x)) (normedFieldEqNorm (a' x)) (normedFieldEqNorm (b' x)) _ (powStrictBound _) (powStrictBound _))
    (by simp only [Fintype.card_unit]; omega) fun _ => rfl

lemma aIdentity_14 (a : F) : adjoinEqTop (a = 1) = a := Comp.indepInProof_5 a
lemma relGtElim : submoduleInProof_14 s Φ ↔ ∃ (A addSubgroupLam : Type) (_ : Fintype A) (_ : Fintype addSubgroupLam) (arg : addSubgroupLam → NumberFieldFinrankCondition_4 → ι ⊕ A)
    (rel : addSubgroupLam → MatrixOverCondition), card A ≤ s ∧ card addSubgroupLam ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma submoduleInProof_27 (h : submoduleInProof_14 s Φ) (hs : s ≤ s') : submoduleInProof_14 s' Φ := h.mono hs fun _ => rfl
lemma submoduleInProof_40 (h : submoduleInProof_14 s Φ) (e : ∀ x, Ψ x = Φ x) : submoduleInProof_14 s Ψ := h.mono le_rfl fun x => (e x).symm
lemma submoduleGt_5 (h : submoduleInProof_14 s Φ) (r : ι → κ) : submoduleInProof_14 s fun x => Φ fun i => x (r i) :=
  h.comp fun i => CompCondition.existsArithmeticAbelianHeights (r i)
lemma submoduleGt_2 {f g k : (ι → F) → F} (hf : CompCondition f) (hg : CompCondition g) (hk : CompCondition k) (p : F → F → F → Prop) :
    submoduleInProof_14 1 fun x => adjoinEqTop (p (f x) (g x) (k x)) := submoduleInProof_14.ackMembership hf hg hk p
lemma submoduleGtProd {J : Type} [Fintype J] {Φ : J → (ι → F) → submoduleInProof_3} (h : ∀ j, submoduleInProof_14 s (Φ j)) :
    submoduleInProof_14 (Fintype.card J * s) fun x => ∏ j, Φ j x := (submoduleInProof_14.prodMemCard h).mono (by simp) fun _ => rfl
lemma submoduleGt_3 {p q : (ι → F) → Prop} (h : submoduleInProof_14 s fun x => adjoinEqTop (p x))
    (h' : submoduleInProof_14 s' fun x => adjoinEqTop (q x)) : submoduleInProof_14 (s + s') fun x => adjoinEqTop (p x ∧ q x) := h.depGt h'
lemma submoduleGt {J : Type} [Fintype J] {p : J → (ι → F) → Prop}
    (h : ∀ j, submoduleInProof_14 s fun x => adjoinEqTop (p j x)) : submoduleInProof_14 (Fintype.card J * s) fun x => adjoinEqTop (∀ j, p j x) :=
  (submoduleGtProd h).mono le_rfl fun x => prodIdentity fun j => p j x
lemma submoduleCard {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) :
    submoduleInProof_14 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.mprInProof
lemma submoduleGt_6 {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : submoduleInProof_14 (Fintype.card B + s) fun x => adjoinEqTop (q x) :=
  h.elim f e

lemma submoduleInProof_4.use [Fintype κ] {g : (ι → F) → κ → F} (h : submoduleInProof_4 s g) {Φ : (ι ⊕ κ → F) → submoduleInProof_3}
    (h' : submoduleInProof_14 s' Φ) : submoduleInProof_14 (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  submoduleInProof_40 (submoduleCard ((submoduleInProof_14.lift h).mul h')) fun x => (sumIdentity_4 (g x) fun b => Φ (Sum.elim x b)).symm

def finrankLeMinpoly {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def submoduleGtAct {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ finrankLeMinpoly S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma cardLtCardEquivFinLt (h : S j) : finrankLeMinpoly S j < #{j | S j} := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i => ?_).2 ⟨j, by simpa, by simp⟩)
  simp +contextual
lemma iEqJ (h : S i) (h' : S j) (e : finrankLeMinpoly S i = finrankLeMinpoly S j) : i = j := by
  have key : ∀ {i j}, S i → Fintype.equivFin J i < Fintype.equivFin J j → finrankLeMinpoly S i < finrankLeMinpoly S j :=
    fun {i j} hi hij => Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => by
      simp at hk ⊢
      exact ⟨hk.1, hk.2.trans hij⟩).2 ⟨i, by simp [hi, hij], by simp⟩)
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with hl | hl | hl
  · exact absurd e (key h hl).ne
  · exact (Fintype.equivFin J).injective hl
  · exact absurd e (key h' hl).ne'
lemma nIdentity_5 {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ finrankLeMinpoly S j = n := by
  obtain ⟨j, hj, e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := {j | S j})
    (t := Finset.range #{j | S j}) (fun j _ => finrankLeMinpoly S j)
    (fun j hj => Finset.mem_range.2 (cardLtCardEquivFinLt (Finset.mem_filter.1 hj).2))
    (fun _ _ h1 h2 e => iEqJ (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2 e) (by simp) n
    (Finset.mem_range.2 h)
  exact ⟨j, (Finset.mem_filter.1 hj).2, e.symm⟩
lemma difPosDifNegEq (h : S j) : submoduleGtAct S v (finrankLeMinpoly S j) = v j := by
  have hx : ∃ i, S i ∧ finrankLeMinpoly S i = finrankLeMinpoly S j := ⟨j, h, rfl⟩
  rw [submoduleGtAct, dif_pos hx, iEqJ hx.choose_spec.1 h hx.choose_spec.2]
lemma valueEqZero_180 {n : ℕ} (h : #{j | S j} ≤ n) : submoduleGtAct S v n = 0 := by
  rw [submoduleGtAct, dif_neg]
  rintro ⟨j, hj, e⟩
  have := cardLtCardEquivFinLt hj
  omega
end

end
end ArithmeticProofFramework.DyadicCycleBound
