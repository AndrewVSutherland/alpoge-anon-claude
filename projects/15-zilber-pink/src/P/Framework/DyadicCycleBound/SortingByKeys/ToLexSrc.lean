module

public import P.Framework.DyadicCycleBound.SortingByKeys.MvPolynomialIdentity
public import P.Framework.DyadicCycleBound.SortingByKeys.CondSuccCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma toLexIff_2 {α β : Type} [LT α] [LT β] (a a' : α) (b b' : β) :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := by
  exact Prod.Lex.toLex_lt_toLex

private lemma uEqToLex {α : Type} (u : Lex α) : ∃ s, u = toLex s := ⟨_, (toLex_ofLex u).symm⟩

lemma toLexIdentity_3 {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : mvPolynomialInProof_2 f σ) (b i)
    (c : Fin n) (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j))
    (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  by_contra hNeInProof
  have hl := (H (toLex (b, i)) (toLex (b, .last β)) ((toLexIff_2 _ _ _ _).2
    (.inr ⟨rfl, (Fin.le_last i).lt_of_ne fun e => hNeInProof (e ▸ rfl)⟩))).resolve_right (hNeInProof ·.1)
  have key : ∀ j, ∃ u : Fin (β + 1), u ≠ .last β ∧ σ (toLex (b, u)) = toLex (c, j) := by
    intro j
    obtain ⟨⟨p, u⟩, hp⟩ := uEqToLex (σ.symm (toLex (c, j)))
    rw [Equiv.symm_apply_eq, eq_comm] at hp
    have e := hp ▸ h2 j
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, i)) with l | l | l
    · rcases H _ _ l with d | d
      · omega
      · exact absurd (hp ▸ d.2) (h1 j).not_gt
    · exact absurd (hp ▸ l ▸ h1 j) (lt_irrefl _)
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, .last β)) with m | m | m
    · rw [toLexIff_2] at l m
      obtain rfl : p = b := by grind
      exact ⟨u, by grind, hp⟩
    · rw [m] at e; omega
    · have := H _ _ m; omega
  choose u hu hσ using key
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (f := u) (fun j j' e =>
    congrArg Prod.snd (toLex.injective ((hσ j).symm.trans (e ▸ hσ j')))) (.last β)
  exact hu j hj

variable {G B β L h : ℕ} {Kv : Type}

abbrev valuationSubringInProof_8 (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev valuationSubringInProof (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev Bd (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev toLexInProof (G B β : ℕ) := Bd G B ×ₗ Fin (β + 1)

def signType (r : Fin L) (v : valuationSubringInProof_8 L h Kv → F) : ℕ := normedFieldEqNorm fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → valuationSubringInProof_8 L h Kv → F} {Y : I' → valuationSubringInProof_8 L h Kv → F} {src : I' → I}

lemma iffSrc_2 (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) :
    InrInlCondition Y ↔ InrInlCondition X := by
  constructor
  · intro c p q hp hq ht
    obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    simp only [e, e'] at hp hq ht ⊢
    exact c p' q' hp hq ht
  · intro c p q hp hq ht
    have e := h1 p hp
    have e' := h1 q hq
    simp only [e, e'] at hp hq ht ⊢
    exact c _ _ hp hq ht

lemma signTypeLeRflLe [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      signType r (Y p) ≤ signType r (Y q) ∧ (signType r (Y p) = signType r (Y q) → src p < src q))
    (c : InrInlCondition_2 (r.1 + 1 ≤ ·.1.1) X) : InrInlCondition_2 (r.1 ≤ ·.1.1) Y := by
  intro p q u natDegreeEqEval aLePow hp hq hu e ⟨t, b⟩ ht
  have hSignTypeIdentity : signType r (Y p) = signType r (Y u) := congrArg normedFieldEqNorm (funext fun b => e _ le_rfl)
  obtain ⟨d1, s1⟩ := h2 p q natDegreeEqEval hp hq
  obtain ⟨d2, s2⟩ := h2 q u aLePow hq hu
  have dpq : signType r (Y p) = signType r (Y q) := by omega
  rcases Nat.eq_or_lt_of_le ht with h | h
  · obtain rfl : t = r := Fin.ext h.symm
    exact congrFun (injectiveInProof dpq) b
  · have a1 := s1 dpq
    have a2 := s2 (by omega)
    simp only [h1 p hp, h1 q hq, h1 u hu] at hp hq hu e ⊢
    exact c _ _ _ a1 a2 hp hq hu (fun t ht => e t (Nat.le_of_succ_le ht)) (t, b) h
end

lemma addLePow_96 : B + 1 ≤ 2 ^ h + B + 1 :=
  Nat.succ_le_succ (Nat.le_add_left _ _)

def ext (x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F) (g : Fin (G + 1)) (y : valuationSubringInProof (2 ^ h + B) β × valuationSubringInProof_8 L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => valuationLeOne h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma constInProof_8 (g : Fin (G + 1)) (y : valuationSubringInProof (2 ^ h + B) β × valuationSubringInProof_8 L h Kv) : CompCondition (ext · g y) := by
  unfold ext; exact CompCondition.diteTrueDiteFalseGt (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.const _

lemma toLexIdentity_2 (x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE addLePow_96 b, i), t) = x (toLex (toLex (g, b), i), t) := by
  simp [ext, b.isLt]

lemma toLexEqElim (x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => valuationLeOne h (b.1 - (B + 1)) t.2) 0 := by
  simp [ext, show ¬ (b : ℕ) < B + 1 by omega]

private lemma signTypeEqAdd (r : Fin L) (x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F) (g) (b : Fin (2 ^ h + B + 1))
    (j) (o : B < b.1) (hb : b.1 - (B + 1) < 2 ^ h) :
    signType r ((ext x g).curry (toLex (b, j))) = b.1 - (B + 1) := by
  unfold signType
  simp only [Function.curry, toLexEqElim x g b j _ o, Sum.elim_inl]
  exact kIdentity hb

structure ValuationSubringEquivPermToLexData (r : Fin L) (x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F)
    (σ : Fin (G + 1) → Equiv.Perm (valuationSubringInProof (2 ^ h + B) β))
    (a : Bd G (2 ^ h + B) → Fin (β + 1) → valuationSubringInProof_8 L h Kv → F) (ρ : Equiv.Perm (Bd G (2 ^ h + B))) :
    Prop where
  hσ : ∀ g, mvPolynomialInProof_2 (fun p => signType r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : mvPolynomialInProof_2 (fun u => signType r (a u (.last β))) ρ

namespace ValuationSubringEquivPermToLexData
variable {r : Fin L} {x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F}
  {σ : Fin (G + 1) → Equiv.Perm (valuationSubringInProof (2 ^ h + B) β)}
  {a : Bd G (2 ^ h + B) → Fin (β + 1) → valuationSubringInProof_8 L h Kv → F} {ρ : Equiv.Perm (Bd G (2 ^ h + B))}
  (P : ValuationSubringEquivPermToLexData r x σ a ρ)
include P

lemma toLexIdentity {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE addLePow_96 c, j) := by
  rw [P.ha] at o
  obtain ⟨⟨b', j⟩, hs⟩ : ∃ q, σ g (toLex (b, i)) = toLex q := ⟨_, (toLex_ofLex _).symm⟩
  by_cases hb : b'.1 < B + 1
  · exact ⟨⟨b'.1, hb⟩, j, hs⟩
  · simp [Function.curry, hs, toLexEqElim x g b' j _ (show B < b'.1 by omega)] at o

lemma signTypeIdentity_6 {u i} (o : a u i (.inr none) = 1) : signType r (a u i) = signType r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := uEqToLex u
  obtain ⟨c, j, hc⟩ := P.toLexIdentity o
  have hd : signType r (a (toLex (g, b)) i) < 2 ^ h := powStrictBound _
  rw [P.ha, P.ha]
  rw [P.ha] at hd
  refine toLexIdentity_3 (P.hσ g) b i ⟨B + 1 + signType r ((ext x g).curry (σ g (toLex (b, i)))), by omega⟩
    (fun j' => ?_) fun j' => ?_
  · have := c.2
    refine lt_of_eq_of_lt hc ((toLexIff_2 _ _ _ _).2 (.inl ?_))
    simp only [Fin.lt_iff_val_lt_val, Fin.coe_castLE]
    omega
  · refine (signTypeEqAdd r x g _ j' (Nat.lt_add_right _ (Nat.lt_succ_self B))
      (by simpa using hd)).trans ?_
    simp

lemma order {p q : toLexInProof G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : signType r (a (ρ p.1) p.2) < signType r (a (ρ q.1) q.2) ∨
      signType r (a (ρ p.1) p.2) = signType r (a (ρ q.1) q.2) ∧
        toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  obtain ⟨⟨u, i⟩, rfl⟩ := uEqToLex p
  obtain ⟨⟨v, j⟩, rfl⟩ := uEqToLex q
  rw [P.signTypeIdentity_6 a1, P.signTypeIdentity_6 a2]
  rcases (toLexIff_2 u v i j).1 l with l | ⟨rfl, m⟩
  · rcases P.hρ u v l with h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr ⟨h, (toLexIff_2 _ _ _ _).2 (.inl h')⟩
  · exact .inr ⟨rfl, (toLexIff_2 _ _ _ _).2 (.inr ⟨rfl, m⟩)⟩

lemma srcStrictBound : ∃ src : Bd G (2 ^ h + B) → Fin (β + 1) → toLexInProof G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → signType r (a u i) = signType r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! c k hcj using fun g b i (o : a (toLex (g, b)) i (.inr none) = 1) => P.toLexIdentity o
  refine ⟨fun u i => toLex (toLex ((ofLex u).1, c (ofLex u).1 (ofLex u).2 i),
      k (ofLex u).1 (ofLex u).2 i),
    fun u i o => ?_, fun u i v j ou pMemIdeal hd l => ?_⟩
  · obtain ⟨⟨g, b⟩, rfl⟩ := uEqToLex u
    funext t
    simp only [P.ha, Function.curry, hcj g b i o, toLexIdentity_2]
    rfl
  obtain ⟨⟨g, b⟩, rfl⟩ := uEqToLex u
  obtain ⟨⟨g', b'⟩, rfl⟩ := uEqToLex v
  show toLex (toLex (g, c g b i), k g b i) < toLex (toLex (g', c g' b' j), k g' b' j)
  simp only [toLexIff_2, toLex_inj, Prod.mk.injEq] at l ⊢
  rcases l with (m | ⟨rfl, m⟩) | ⟨⟨rfl, m0⟩, m⟩
  · exact .inl (.inl m)
  all_goals
    have hs := P.hσ g (toLex (b, i)) (toLex (b', j))
      ((toLexIff_2 _ _ _ _).2 (by first | exact .inl m | exact .inr ⟨m0, m⟩))
    rw [P.ha, P.ha, hcj _ _ _ ou, hcj _ _ _ pMemIdeal] at hd
    rw [hcj _ _ _ ou, hcj _ _ _ pMemIdeal] at hs
    beta_reduce at hs
    rcases hs with hs | ⟨-, hs⟩
    · omega
    rcases (toLexIff_2 _ _ _ _).1 hs with hs | ⟨hs, hs'⟩
    · exact .inl (.inr ⟨rfl, hs⟩)
    · exact .inr ⟨⟨rfl, Fin.ext (by simpa using congrArg Fin.val hs)⟩, hs'⟩

lemma gEqInl (p : toLexInProof G B β) : ∃ u : toLexInProof G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨⟨q, i⟩, rfl⟩ := uEqToLex p
  obtain ⟨⟨g, b⟩, rfl⟩ := uEqToLex q
  obtain ⟨⟨b', i'⟩, e⟩ := uEqToLex ((σ g).symm (toLex (Fin.castLE addLePow_96 b, i)))
  rw [Equiv.symm_apply_eq, eq_comm] at e
  refine ⟨toLex (ρ.symm (toLex (g, b')), i'), funext fun t => ?_⟩
  show _ = a (ρ (ρ.symm (toLex (g, b')))) i' t
  simp only [Equiv.apply_symm_apply, P.ha, Function.curry, e, toLexIdentity_2]

theorem spec : (InrInlCondition (fun p : toLexInProof G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ InrInlCondition x.curry) ∧
    (InrInlCondition_2 (r.1 + 1 ≤ ·.1.1) x.curry →
      InrInlCondition_2 (r.1 ≤ ·.1.1) fun p : toLexInProof G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, h1, h2⟩ := P.srcStrictBound
  refine ⟨iffSrc_2 (fun p o => h1 _ _ o) P.gEqInl,
    signTypeLeRflLe r (fun p o => h1 _ _ o) fun p q l oneMemPow powBoundInProof => ?_⟩
  rcases P.order l oneMemPow powBoundInProof with d | ⟨d, d'⟩
  · exact ⟨d.le, fun e => absurd e d.ne⟩
  · exact ⟨d.le, fun _ => h2 _ _ _ _ oneMemPow powBoundInProof d d'⟩
end ValuationSubringEquivPermToLexData

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
