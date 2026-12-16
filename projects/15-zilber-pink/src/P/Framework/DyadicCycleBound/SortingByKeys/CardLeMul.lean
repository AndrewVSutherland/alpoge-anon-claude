module

public import P.Framework.DyadicCycleBound.SortingByKeys.ToLexSrc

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
attribute [local instance] Val.aevalEqZero_2

def LinearOrderCardCondition_7 (N v h s a : ℕ) {X : Type} (P : (X → F) → submoduleInProof_3) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    (grpOverEqSpan : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, mvPolynomialInProof_2 (fun p => normedFieldEqNorm fun b => x (p, grpOverEqSpan b)) (σ x)) ∧ InrInlCondition_7 s a (cardLeFactorial σ) P

lemma toLexInProof_3 {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    LinearOrderCardCondition_7 N v h (N * (5 * (h + τ) + 3)) (N * τ)
      (PrImpl (J := Fin (2 * N)) (submoduleSubmonoidEnd := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ grpOverEqSpan hI hvImpl => equivGtAdd grpOverEqSpan hI hN hvImpl

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → submoduleInProof_3}
  {P₂ : (X₂ → F) → submoduleInProof_3}

def toLexInProof_5 (σ : (valuationSubringInProof (2 ^ h + B) β × valuationSubringInProof_8 L h Kv → F) → Equiv.Perm (valuationSubringInProof (2 ^ h + B) β))
    (x : toLexInProof G B β × valuationSubringInProof_8 L h Kv → F) (y : toLexInProof G (2 ^ h + B) β × valuationSubringInProof_8 L h Kv) : F :=
  cardLeFactorial σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def toLexInProof_2 {W : Type} (a : toLexInProof G B β × W → F) (z : Bd G B × Fin (β + 1) × W) : F :=
  a (toLex (z.1, z.2.1), z.2.2)

def toLexInProof_4 {W : Type} (π : (Bd G B × Fin (β + 1) × W → F) → Equiv.Perm (Bd G B))
    (a : toLexInProof G B β × W → F)
    (y : toLexInProof G B β × W) : F := cardLeFactorial π (toLexInProof_2 a) (y.1.1, y.1.2, y.2)

lemma toLexInProof_6 {σ : (valuationSubringInProof (2 ^ h + B) β × valuationSubringInProof_8 L h Kv → F) → Equiv.Perm (valuationSubringInProof (2 ^ h + B) β)}
    (H : InrInlCondition_7 s₁ a₁ (cardLeFactorial σ) P₁) :
    InrInlCondition_7 ((G + 1) * s₁) ((G + 1) * a₁) (toLexInProof_5 (G := G) σ) (existsCardValuationCondition (Fin (G + 1)) P₁) := by
  refine ((H.inlMemInr (Fin (G + 1))).comp (fun x q => q.2.elim (ext (fun i => x (.inl i)) q.1)
    fun p => x (.inr (toLex (toLex (q.1, p.1.1), p.1.2), p.2))) ?_).congr (fun x => ?_)
    |>.mono (by simp) (by simp)
  · rintro ⟨g, y | p⟩
    exacts [(constInProof_8 g y).supportEqAlgebraMap _, .existsArithmeticAbelianHeights _]
  simp only [existsCardValuationCondition, prodIdentity]
  exact propextExactsEq ⟨fun h g => funext fun k => congrFun h _,
    fun h => funext fun y => congrFun (h y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma toLexInProof_8 {W : Type} {π : (Bd G B × Fin (β + 1) × W → F) → Equiv.Perm (Bd G B)}
    (H : InrInlCondition_7 s₂ a₂ (cardLeFactorial π) P₂) : InrInlCondition_7 s₂ a₂ (toLexInProof_4 π) P₂ :=
  (H.comp (fun x => x ∘ Sum.map (fun z => (toLex (z.1, z.2.1), z.2.2))
    fun z => (toLex (z.1, z.2.1), z.2.2)) fun _ => .existsArithmeticAbelianHeights _).congr fun x =>
    propextExactsEq ⟨fun h => funext fun k => congrFun h _,
      fun h => funext fun y => congrFun h (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma cardLeAdd_11 (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (toLexInProof G B β × valuationSubringInProof_8 L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_option]
  gcongr <;> omega

lemma zMod_140 (H₁ : LinearOrderCardCondition_7 (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : LinearOrderCardCondition_7 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (toLexInProof G B β × valuationSubringInProof_8 L h Kv → F) → submoduleInProof_3,
      SubmoduleCardCondition_10 (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (existsCardValuationCondition (Fin r) (evalEqZero (existsCardValuationCondition (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, InrInlCondition_2 (r ≤ ·.1.1) x.curry → Φ x = adjoinEqTop (InrInlCondition x.curry) := by
  induction r with
  | zero =>
    intro _ B hB
    obtain ⟨Φ, p, sg, e⟩ := curryIdentity (I := toLexInProof G B β) (submoduleSubmonoidEnd := Fin L × Fin h) (Kv := Kv)
    refine ⟨Φ, (SubmoduleCardCondition_10.subringLinearMap p sg fun _ => Fin.prod_univ_zero _).mono ?_ (Nat.zero_le _),
      fun x hx => e x (by simpa using hx)⟩
    have := cardLeAdd_11 (G := G) (β := β) hb (by omega : B + 1 ≤ n)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option] at this ⊢
    linarith
  | succ r ih =>
    intro hr B hB
    have hB' : 2 ^ h + B + 1 + r * 2 ^ h ≤ n := by linarith
    obtain ⟨Φ, hL, hΦ⟩ := ih (by omega) _ hB'
    obtain ⟨σ, hs, hσ⟩ := H₁ (valuationSubringInProof (2 ^ h + B) β) (valuationSubringInProof_8 L h Kv) (fun c => .inl (⟨r, hr⟩, c))
      (by simp; first | omega | (gcongr <;> omega)) (by simp; omega)
    obtain ⟨π, hp, hπ⟩ := H₂ (Bd G (2 ^ h + B)) (Fin (β + 1) × valuationSubringInProof_8 L h Kv)
      (fun c => (.last β, .inl (⟨r, hr⟩, c))) (by simp; first | omega | (gcongr <;> omega))
      (by simp; first | omega | (gcongr <;> omega))
    refine ⟨_, ((toLexInProof_6 (G := G) hσ).use ((toLexInProof_8 hπ).use hL)).elimInProof.logGtRec.mono
      (by linarith)
      (by linarith [cardLeAdd_11 (G := G) (B := 2 ^ h + B) (β := β) (n := n) hb (by omega)]),
      fun x hx => ?_⟩
    have P : ValuationSubringEquivPermToLexData ⟨r, hr⟩ x (fun g => σ (ext x g))
      (fun u i => (toLexInProof_5 σ x).curry (toLex (u, i))) (π (toLexInProof_2 (toLexInProof_5 σ x))) :=
      ⟨fun g => hs (ext x g), fun _ _ _ => rfl, hp (toLexInProof_2 (toLexInProof_5 σ x))⟩
    exact (hΦ (toLexInProof_4 π (toLexInProof_5 σ x)) (P.spec.2 hx)).trans (propextExactsEq P.spec.1)

variable {J submoduleSubmonoidEnd : Type} [Fintype J] [Fintype submoduleSubmonoidEnd]

def cardLeMul_2 (f : toLexInProof G B β → Option J) (f' : Fin L × Fin h → Option submoduleSubmonoidEnd)
    (x : J × (submoduleSubmonoidEnd ⊕ Kv) ⊕ Unit → F)
    (y : toLexInProof G B β × valuationSubringInProof_8 L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma unfoldDsimp_2 (f : toLexInProof G B β → Option J) (f' : Fin L × Fin h → Option submoduleSubmonoidEnd)
    (y : toLexInProof G B β × valuationSubringInProof_8 L h Kv) :
    CompCondition (cardLeMul_2 f f' · y) := by
  obtain ⟨p, t | _ | k⟩ := y <;> simp only [cardLeMul_2, Sum.elim_inl, Sum.elim_inr] <;> cases f p <;>
    try cases f' t
  all_goals first | exact .const 0 | exact .const 1 | exact .existsArithmeticAbelianHeights _

lemma elimEqDeduction {f : toLexInProof G B β → Option J} {f' : Fin L × Fin h → Option submoduleSubmonoidEnd}
    (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (submoduleSubmonoidEnd ⊕ Kv) → F) :
    adjoinEqTop (InrInlCondition (cardLeMul_2 f f' (Sum.elim x 0)).curry) = DeductionImpl x := by
  refine propextExactsEq ⟨fun H i j e k => ?_, fun H p q hp hq e k => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    simpa [cardLeMul_2, hp, hq] using H p q (by simp [cardLeMul_2, hp]) (by simp [cardLeMul_2, hq])
      (fun t => by simp [cardLeMul_2, hp, hq, e]) (some k)
  rcases hi : f p with _ | i <;> rcases hj : f q with _ | j <;> simp [cardLeMul_2, hi, hj] at hp hq ⊢
  rcases k with _ | k
  · rfl
  refine H i j (fun t => ?_) k
  obtain ⟨u, hu⟩ := hf' (some t)
  simpa [cardLeMul_2, hi, hj, hu] using e u

lemma deductionInProof (H₁ : LinearOrderCardCondition_7 (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : LinearOrderCardCondition_7 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hJImpl : card J ≤ (G + 1) * (B + 1) * (β + 1)) (hvImpl : card submoduleSubmonoidEnd + 1 ≤ L * h)
    (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    SubmoduleCardCondition_10 (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂)))
      (DeductionImpl (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (existsCardValuationCondition (Fin L) (evalEqZero (existsCardValuationCondition (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, hL, hΦ⟩ := zMod_140 H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := toLexInProof G B β)
    (by simpa using hJImpl)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option submoduleSubmonoidEnd) (β := Fin L × Fin h)
    (by simpa using hvImpl)
  exact (hL.mvPolynomialEqAlgebraMap_3 (cardLeMul_2 (Function.partialInv e) (Function.invFun e'))
    (unfoldDsimp_2 _ _)).congr fun x => ((hΦ _ fun _ _ _ _ _ _ _ _ _ t ht =>
      (Nat.not_le.2 t.1.2 ht).elim).trans (elimEqDeduction (fun j => ⟨e j, Function.partialInv_left
        e.injective j⟩) (Function.invFun_surjective e'.injective) x)).symm

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
