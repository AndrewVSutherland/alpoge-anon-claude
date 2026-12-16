module

public import P.Framework.DyadicCycleBound.SumProductFormulas.ContDiffAtEqFderiv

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
variable [Val]

lemma submoduleGtAdd (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, CompCondition (a · i)) → (∀ i, CompCondition (b · i)) → (∀ i, CompCondition (c · i)) → CompCondition ci →
    submoduleInProof_14 (6 * n + 1) fun x => adjoinEqTop (normedFieldEqNorm (c x) = normedFieldEqNorm (a x) + normedFieldEqNorm (b x) + (ci x).val) := by
  induction n with
  | zero =>
    exact fun _ _ _ hi => (submoduleGt_2 hi hi hi fun i _ _ => 0 = i.val).mono le_rfl fun x => by
      simp [sumIdentity]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : ∀ t, CompCondition fun x : ι ⊕ Bool → F => x (Sum.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
    refine (((((submoduleGt_2 (v false) ((ha 0).supportEqAlgebraMap Sum.inl) ((hb 0).supportEqAlgebraMap Sum.inl)
      fun y p q => y = p + q).depGt
      (submoduleGt_2 (v false) (v true) ((ha 0).supportEqAlgebraMap Sum.inl) fun y z p => y = 0 → z = p)).depGt
      ((submoduleGt_2 (v false) (v true) (hi.supportEqAlgebraMap Sum.inl) fun y z i => y = 1 → z = i).depGt
      (submoduleGt_2 ((hc 0).supportEqAlgebraMap Sum.inl) (v false) (hi.supportEqAlgebraMap Sum.inl) fun r y i => r = y + i))).depGt
      (ih (fun i => (ha i.succ).supportEqAlgebraMap Sum.inl) (fun i => (hb i.succ).supportEqAlgebraMap Sum.inl)
        (fun i => (hc i.succ).supportEqAlgebraMap Sum.inl) (v true))).elim
      (fun x t => cond t (if a x 0 = b x 0 then a x 0 else ci x) (a x 0 + b x 0))
      fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ d : Fin (n + 1) → F, normedFieldEqNorm d = (d 0).val + 2 * normedFieldEqNorm fun i => d i.succ := fun d => by
      rw [sumIdentity, sumIdentity, Fin.sum_univ_succ, mul_sum]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), e (c x), funext_iff, Bool.forall_bool,
      cond]
    generalize (normedFieldEqNorm fun i => a x i.succ) = A, (normedFieldEqNorm fun i => b x i.succ) = B,
      (normedFieldEqNorm fun i => c x i.succ) = C, a x 0 = p, b x 0 = q, c x 0 = r, ci x = i, u false = y,
      u true = z
    have k : ∀ p q i y z r : F, ((y = p + q ∧ (y = 0 → z = p)) ∧ (y = 1 → z = i) ∧ r = y + i) ↔
      (y = p + q ∧ z = if p = q then p else i) ∧ r = p + q + i := by decide
    have k2Impl : ∀ p q i : F,
        (if p = q then p else i).val * 2 + (p + q + i).val = p.val + q.val + i.val := by decide
    rw [k, and_assoc]
    refine and_congr_right fun h => ?_
    rw [h.2, ← (ZMod.val_injective _).eq_iff]
    have := k2Impl p q i; have := ZMod.val_lt r; have := ZMod.val_lt (p + q + i)
    omega

def addBound_2 {J : Type} [Fintype J] (S : J → Prop) (t : ℕ) : ℕ :=
  #{j | S j ∧ (Fintype.equivFin J j : ℕ) < t}
lemma addBoundIdentity {J : Type} [Fintype J] (S : J → Prop) : addBound_2 S (card J) = #{j | S j} := by
  simp [addBound_2]

private lemma addBoundIdentity_7 {J : Type} [Fintype J] (S : J → Prop) (t : Fin (card J)) :
    addBound_2 S (t + 1) = addBound_2 S t + if S ((Fintype.equivFin J).symm t) then 1 else 0 := by
  simp only [addBound_2, card_filter]
  rw [← Fintype.sum_ite_eq' ((Fintype.equivFin J).symm t) fun j => if S j then 1 else 0,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Equiv.eq_symm_apply, Fin.ext_iff]
  by_cases hS : S j <;> simp only [hS, true_and, false_and, ite_false] <;> split_ifs <;> omega

lemma submoduleGtAddBound {ι J : Type} [Fintype J] [Nonempty ι] {w : ℕ} {act : (ι → F) → J → F}
    {r : (ι → F) → Fin (card J + 1) → Fin w → F} (ha : ∀ j, CompCondition (act · j))
    (hr : ∀ t k, CompCondition (r · t k)) :
    submoduleInProof_14 ((card J + 1) * (6 * w + 1)) fun x =>
      adjoinEqTop (∀ t, normedFieldEqNorm (r x t) = addBound_2 (act x · = 1) t) := by
  refine submoduleInProof_27 (submoduleInProof_40 (submoduleGt_3 (submoduleGtAdd w (fun _ => CompCondition.const 0) (fun _ => CompCondition.const 0) (hr 0)
    (CompCondition.const 0)) (submoduleGt fun t : Fin (card J) => submoduleGtAdd w (hr t.castSucc) (fun _ => CompCondition.const 0)
      (hr t.succ) (ha ((Fintype.equivFin J).symm t)))) fun x => propextExactsEq ?_)
    (by simp only [Fintype.card_fin]; nlinarith)
  have n0 : ∀ m, normedFieldEqNorm (fun _ : Fin m => (0 : F)) = 0 := fun m => by simp [sumIdentity]
  have hvImpl : ∀ a : F, a.val = if a = 1 then 1 else 0 := by decide
  simp only [n0, ZMod.val_zero, add_zero]
  have c0 : addBound_2 (act x · = 1) 0 = 0 := by simp [addBound_2]
  constructor
  · exact fun h => ⟨(h 0).trans c0, fun t => by
      rw [h, h, Fin.val_succ, addBoundIdentity_7, Fin.val_castSucc, hvImpl]; split_ifs <;> rfl⟩
  · rintro ⟨h0, h⟩ t
    induction t using Fin.induction with
    | zero => rw [h0]; exact c0.symm
    | succ t ih => rw [h t, ih, Fin.val_succ, addBoundIdentity_7, hvImpl, Fin.val_castSucc]; split_ifs <;> rfl

lemma argInlEqDeduction {J ι A V : Type} [Fintype J] [Fintype A] [Fintype V] (nm : J → ι ⊕ A)
    (h : ∀ a, ∃ j, nm j = .inr a) (x : ι → V) (G : (J → V) → submoduleInProof_3) :
    ∑ u : J → V, adjoinEqTop ((∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i) *
      G u =
      ∑ a : A → V, G fun j => Sum.elim x a (nm j) := by
  choose n hn using h
  symm
  refine Fintype.sum_of_injective (fun a j => Sum.elim x a (nm j))
    (fun a b e => funext fun a' => ?_)
    _ _ (fun u hu => ?_) fun a => ?_
  · simpa [hn] using congrFun e (n a')
  · rw [valueEqZero_9, zero_mul]
    rintro ⟨h1, h2⟩
    refine hu ⟨fun a => u (n a), funext fun j => ?_⟩
    rcases hj : nm j with i | a
    · simp [hj, h2 j i hj]
    · simp [hj, h1 _ _ ((hn a).trans hj.symm)]
  · rw [oneIdentity_2, one_mul]
    exact ⟨fun j j' e => by simp [e], fun j i e => by simp [e]⟩

private lemma relGtElim_2 {ι : Type} {s : ℕ} {Φ : (ι → F) → submoduleInProof_3} (h : SubmoduleValCondition s Φ) :
    ∃ (A C : Type) (_ : Fintype A) (_ : Fintype C) (arg : C → Fin 3 → ι ⊕ A)
      (rel : C → (Fin 3 → F) → SignType),
      card A ≤ s ∧ card C ≤ s ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (arg c t) : SignType) : submoduleInProof_3) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t => arg c (Sum.inl t),
    fun c => (rel c).elim id fun p => Empty.elim p.1,
    h1, h2, fun x => (h3 x).trans (sum_congr rfl fun a _ => prod_congr rfl fun c _ => ?_)⟩
  dsimp only
  rcases rel c with r | ⟨t, _⟩
  · rfl
  · exact Empty.elim t

private lemma relGtElim_3 {ι S : Type} [Fintype S] {s : ℕ} {Φ : (ι → F) → submoduleInProof_3} (h : SubmoduleValCondition s Φ)
    (hS : s + 1 ≤ card S) :
    ∃ (A : Type) (_ : Fintype A) (nm : S × Option (Fin 3) → ι ⊕ A)
      (rel : S → (Fin 3 → F) → SignType),
      card A ≤ s + 1 ∧ (∀ a, ∃ j, nm j = .inr a) ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (nm (c, t)) : SignType) : submoduleInProof_3) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := relGtElim_2 h
  obtain ⟨e⟩ : Nonempty (A ⊕ Unit ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f⟩ : Nonempty (Option C ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hf : ∀ o, Function.invFun f (f o) = o := Function.leftInverse_invFun f.injective
  refine ⟨A ⊕ Unit, inferInstance, fun p => p.2.elim (Sum.inr (Function.invFun e p.1)) fun t =>
      (Function.invFun f p.1).elim (Sum.inr (Sum.inr ())) fun c => (arg c t).map id Sum.inl,
    fun c => if c ∈ Set.range f then
      (Function.invFun f c).elim (fun v => if v 0 = 0 then 1 else 0) rel
      else fun _ => 1, by simp; omega,
    fun a => ⟨(e a, none), by simp [Function.leftInverse_invFun e.injective a]⟩, fun x => ?_⟩
  rw [h3, inlEqSum]
  refine sum_congr rfl fun a _ =>
    Eq.trans ?_ (Fintype.sum_eq_single (fun _ => 0) fun b hb => ?_).symm
  · rw [← prod_subset (subset_univ (univ.map f)) fun c _ hc => ?_, prod_map, Fintype.prod_option]
    · simp [hf, Sum.elim_map]
    · have : c ∉ Set.range f := by simpa using hc
      simp [this]
  · have : b () ≠ 0 := fun h => hb (funext fun _ => h)
    exact prod_eq_zero (mem_univ (f none)) (by simp [hf, this])

private lemma iffCodeElim {G Q P A K : Type} (code : (G × P) ⊕ A ↪ (K → F)) (nm : G × Q → (G × P) ⊕ A)
    (u : G × Q → F) (x : G × P → F) :
    (∀ g j g' j', code (Sum.elim (fun q => nm (g, q)) (fun p => .inl (g, p)) j) =
        code (Sum.elim (fun q => nm (g', q)) (fun p => .inl (g', p)) j') →
      (fun _ : Unit => Sum.elim (fun q => u (g, q)) (fun p => x (g, p)) j) =
        fun _ => Sum.elim (fun q => u (g', q)) (fun p => x (g', p)) j') ↔
    (∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i := by
  simp only [code.injective.eq_iff, funext_iff, forall_const]
  refine ⟨fun h => ⟨fun j j' e => h j.1 (Sum.inl j.2) j'.1 (Sum.inl j'.2) e,
    fun j i e => h j.1 (Sum.inl j.2) i.1 (Sum.inr i.2) e⟩, ?_⟩
  rintro ⟨h1, h2⟩ g (q | p) g' (q' | p') e
  · exact h1 _ _ e
  · exact h2 _ _ e
  · exact (h2 _ _ e.symm).symm
  · exact congrArg x (Sum.inl_injective e)

private lemma detLogEqUniv (ρ : (Fin 3 → F) → SignType) (y : Fin 3 → F) :
    ∏ sumLeIsNonarchimedean : (Fin 3 → F) × SignType, (if (adjoinEqTop (ρ sumLeIsNonarchimedean.1 = sumLeIsNonarchimedean.2) : F) = 1 then
      ((if y = sumLeIsNonarchimedean.1 then sumLeIsNonarchimedean.2 else 1 : SignType) : submoduleInProof_3) else 1) = (ρ y : submoduleInProof_3) := by
  rw [Fintype.prod_prod_type, Fintype.prod_eq_single y fun v hvImpl =>
      prod_eq_one fun sg _ => by simp [Ne.symm hvImpl],
    Fintype.prod_eq_single (ρ y) fun sg hsg => by simp [adjoinEqTop, Ne.symm hsg]]
  simp [adjoinEqTop]

theorem actOutMatrix : SubmoduleTagCondition := argRel
theorem consMvPolynomial : TagCardCondition := tagNofun
theorem actOutMatrix_2 : HeightOneSpectrumAsIdealCondition := fun ι J Kv _ _ σ n act val out hJImpl ha hvImpl ho => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact submoduleInProof_40 oneGt fun x => by simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set e := Fintype.equivFin J
  have starIdentity_2 : ∀ {α β γ : Type} {f f' : α → γ} {g g' : β → γ},
      Sum.elim f g = Sum.elim f' g' ↔ f = f' ∧ g = g' :=
    ⟨fun h => ⟨funext fun a => congrFun h (Sum.inl a), funext fun b => congrFun h (Sum.inr b)⟩,
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have h2 := Nat.one_le_two_pow (n := σ)
  have hN : card J < 2 ^ (σ + 1) := by rw [pow_succ]; omega
  have hinImpl : ∀ i : Fin n, (i : ℕ) < 2 ^ (σ + 1) := fun i => by have := i.isLt; rw [pow_succ]; omega
  have hl : ∀ j, (e j : ℕ) + 1 < 2 ^ (σ + 1) := fun j => by have := (e j).isLt; omega
  have hTransLeIdentity_5 : ∀ {m}, m < 2 ^ (σ + 1) → normedFieldEqNorm (valuationLeOne (σ + 1) m) = m := kIdentity
  have subMemSubmodule_2 : ∀ {m m'}, m < 2 ^ (σ + 1) → m' < 2 ^ (σ + 1) → valuationLeOne (σ + 1) m = valuationLeOne (σ + 1) m' →
      m = m' := fun h h' e => (hTransLeIdentity_5 h).symm.trans ((congrArg normedFieldEqNorm e).trans (hTransLeIdentity_5 h'))
  have valueNeZero_50 : ∀ j, valuationLeOne (σ + 1) (e j + 1) ≠ 0 := fun j h => by
    have := congrArg normedFieldEqNorm h; rw [hTransLeIdentity_5 (hl j)] at this; simp [sumIdentity] at this
  have colIdentityMemValuationSubring := submoduleGtAddBound (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (w := σ + 1)
    (fun j => (ha j).supportEqAlgebraMap Sum.inl) fun t k => CompCondition.existsArithmeticAbelianHeights (Sum.inr (Sum.inl (t, k)))
  have BinaryPolynomialImpl := submoduleGt fun i : Fin n => submoduleSubmoduleGt_5.submoduleGt_7 (σ + 1)
    (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (fun k => CompCondition.const (valuationLeOne (σ + 1) i k))
    (fun k => CompCondition.existsArithmeticAbelianHeights (Sum.inr (Sum.inl (Fin.last _, k)))) (CompCondition.const 0)
    (CompCondition.existsArithmeticAbelianHeights (Sum.inr (Sum.inr i)))
  have subIff := submoduleGt fun p : Fin n × Kv =>
    submoduleGt_2 (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n))
    (CompCondition.existsArithmeticAbelianHeights (Sum.inr (Sum.inr p.1))) ((ho p.1 p.2).supportEqAlgebraMap Sum.inl) (CompCondition.existsArithmeticAbelianHeights (Sum.inr (Sum.inr p.1)))
    fun f o _ => f ≠ 1 → o = 0
  refine submoduleInProof_27 ((((colIdentityMemValuationSubring.depGt BinaryPolynomialImpl).depGt subIff).depGt
    (tagNofun _ (J ⊕ Fin n) (Fin (σ + 1) ⊕ Fin (σ + 1)) Kv σ
      (fun y => Sum.elim (fun j => Sum.elim (fun k => y (Sum.inr (Sum.inl ((e j).castSucc, k))))
        (if act (fun i => y (Sum.inl i)) j = 1 then 0 else valuationLeOne (σ + 1) (e j + 1)))
        fun i : Fin n => Sum.elim (valuationLeOne (σ + 1) i) 0)
      (fun y => Sum.elim (val fun i => y (Sum.inl i)) (out fun i => y (Sum.inl i)))
      (by simpa using hJImpl) (by
        rintro (j | i) (k | k)
        exacts [CompCondition.existsArithmeticAbelianHeights _, ((ha j).supportEqAlgebraMap Sum.inl).map fun a =>
          (if a = 1 then 0 else valuationLeOne (σ + 1) (e j + 1)) k, CompCondition.const _, CompCondition.const _])
      (by rintro (j | i) k; exacts [(hvImpl j k).supportEqAlgebraMap _, (ho i k).supportEqAlgebraMap _]))).elim
    (fun x => Sum.elim (fun p => valuationLeOne (σ + 1) (addBound_2 (act x · = 1) p.1) p.2) fun i : Fin n =>
      adjoinEqTop ((i : ℕ) < addBound_2 (act x · = 1) (card J))) fun x b => ?_) ?_
  · obtain ⟨r, fl, rfl⟩ : ∃ r fl, b = Sum.elim r fl := ⟨_, _, (Sum.elim_comp_inl_inr b).symm⟩
    simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, Prod.forall, starIdentity_2]
    have cl : ∀ t, addBound_2 (act x · = 1) t < 2 ^ (σ + 1) := fun t => (card_le_univ _).trans_lt hN
    have hActEqAddBound : ∀ j, finrankLeMinpoly (act x · = 1) j = addBound_2 (act x · = 1) (e j) := fun j => rfl
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hr : r = fun p => valuationLeOne (σ + 1) (addBound_2 (act x · = 1) p.1) p.2 := funext fun p =>
        congrFun (injectiveInProof ((h1 p.1).trans (hTransLeIdentity_5 (cl _)).symm)) p.2
      have hfl : fl = fun i : Fin n => adjoinEqTop ((i : ℕ) < addBound_2 (act x · = 1) (card J)) :=
        funext fun i => by rw [iffAIdentity, h2, h1, hTransLeIdentity_5 (hinImpl i), Fin.val_last]
      refine ⟨⟨hr, hfl⟩, fun i => ?_⟩
      by_cases hi : (i : ℕ) < addBound_2 (act x · = 1) (card J)
      · obtain ⟨j, hS, hj⟩ := nIdentity_5 (by rwa [addBoundIdentity] at hi)
        have := h4 (Sum.inl j) (Sum.inr i) (by simp [hS, hr, ← hj, hActEqAddBound])
        rw [← hj, difPosDifNegEq (S := (act x · = 1)) hS]; exact this.symm
      · rw [valueEqZero_180 (by rw [← addBoundIdentity]; exact not_lt.1 hi)]
        exact funext fun k => h3 i k (by simp [hfl, hi])
    · rintro ⟨⟨rfl, rfl⟩, ho⟩
      dsimp only
      refine ⟨⟨⟨fun t => hTransLeIdentity_5 (cl _), fun i => ?_⟩, fun i k h => ?_⟩, ?_⟩
      · rw [hTransLeIdentity_5 (hinImpl i), hTransLeIdentity_5 (cl _), Fin.val_last]; exact iffAIdentity.1 rfl
      · rw [ho i, valueEqZero_180 (by rw [← addBoundIdentity]; exact not_lt.1 fun hi => h (by simp [hi]))]; rfl
      rintro (j | i) (j' | i') he <;> simp only [Sum.elim_inl, Sum.elim_inr, starIdentity_2] at he ⊢
      · by_cases hS : act x j = 1 <;> by_cases hS' : act x j' = 1 <;>
          simp only [hS, hS', ite_true, ite_false] at he
        · obtain rfl := iEqJ (S := (act x · = 1)) hS hS' (subMemSubmodule_2 (cl _) (cl _) he.1); rfl
        · exact absurd he.2.symm (valueNeZero_50 j')
        · exact absurd he.2 (valueNeZero_50 j)
        · obtain rfl := e.injective (Fin.ext (by simpa using subMemSubmodule_2 (hl j) (hl j') he.2)); rfl
      · have hS : act x j = 1 := by by_contra hS; simp [hS] at he; exact valueNeZero_50 j he.2
        rw [ho, ← subMemSubmodule_2 (cl _) (hinImpl i') (by simpa [hS] using he.1), ← hActEqAddBound,
          difPosDifNegEq (S := (act x · = 1)) hS]
      · have hS : act x j' = 1 := by by_contra hS; simp [hS] at he; exact valueNeZero_50 j' he.2.symm
        rw [ho, subMemSubmodule_2 (hinImpl i) (cl _) (by simpa [hS] using he.1), ← hActEqAddBound,
          difPosDifNegEq (S := (act x · = 1)) hS]
      · rw [Fin.ext (subMemSubmodule_2 (hinImpl i) (hinImpl i') he.1)]
  · have hQ : 1 ≤ (σ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hs : (card J + 1) * (σ + 1) + n + (card J + 1) * (6 * (σ + 1) + 1) +
        n * (5 * (σ + 1) + 1) + n * card Kv ≤ 20 * ((card J + n) * (card Kv + σ + 1)) := by
      nlinarith [Nat.mul_le_mul_right σ hn, Nat.mul_le_mul_right (card Kv) hn]
    have hb : 1000 * (card J + n) * (2 * (σ + 1) + card Kv + 1) * (σ + 1) ^ 2 ≤
        1000 * (card J + n) * (3 * (card Kv + σ + 1)) * (σ + 1) ^ 2 := by gcongr; omega
    have hP : (card J + n) * (card Kv + σ + 1) ≤ (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ hQ
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2)]
theorem matrixInProof_403 : CardSubmoduleCondition_2 := fun P _ T s σ hσ hT => by
  have hsg : Fintype.card SignType = 3 := rfl
  obtain ⟨frameInProof_99, hc1, hc2Impl⟩ := tagIsEmptyOrNonempty (((Fin T ⊕ ((Fin (s + 1) × (Fin 3 → F) × SignType) ⊕
      (((Fin (s + 1) × Option (Fin 3)) ⊕ P) × Fin (σ + T)))) ⊕ P) ⊕ (Fin (s + 1) × Option (Fin 3)))
    _ (Fin (σ + T)) Unit (σ + 2) T (fun i => Sum.inl (Sum.inl (Sum.inl i)))
    (fun w j k => w (Sum.inl (Sum.inl (Sum.inr (Sum.inr (j, k))))))
    (fun w j _ => Sum.elim (fun q => w (Sum.inr q)) (fun p => w (Sum.inl (Sum.inr p))) j)
    (by simp [pow_add]; omega) (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) fun j _ => by cases j <;> exact CompCondition.existsArithmeticAbelianHeights _
  refine ⟨_, inferInstance, _, ?_, submoduleArgProdGt.mono (submoduleArgProdGt.sum (submoduleArgProdGt.mul hc1 (submoduleArgProdGt.loc (submoduleGtProd fun i =>
    submoduleGtProd fun sumLeIsNonarchimedean : (Fin 3 → F) × SignType => submoduleEqRel (CompCondition.existsArithmeticAbelianHeights (Sum.inl (Sum.inl (Sum.inr
      (Sum.inl (i, sumLeIsNonarchimedean)))))) (Sum.elim (fun t => Sum.inr (i, some t)) fun _ => Sum.inr (i, none))
      (Sum.inl fun y => if y = sumLeIsNonarchimedean.1 then sumLeIsNonarchimedean.2 else 1))))) ?_, fun Φ hΦ => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, hsg]
    nlinarith [Nat.mul_le_mul_left (σ + T) (show 1 ≤ s + card P + 1 by omega)]
  · have hX : 1 ≤ (σ + T + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hcoordEach : 1000 * ((s + 1) * 4 + card P) * (σ + T + 2) * (σ + T + 3) ^ 2 ≤
        72000 * ((s + card P + 1) * (σ + T + 1) ^ 3) :=
      calc _ ≤ 1000 * (4 * (s + card P + 1)) * (2 * (σ + T + 1)) * (3 * (σ + T + 1)) ^ 2 := by
            gcongr <;> omega
        _ = _ := by ring
    have NumberFieldLamCondition : s + 1 ≤ (s + card P + 1) * (σ + T + 1) ^ 3 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ hX)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, Fintype.card_unit, hsg]
    nlinarith [Nat.zero_le ((s + card P + 1) * (σ + T + 1) ^ 3)]
  obtain ⟨A, _, nm, rel, hA, hnm, hEuclideanDomainIdentity⟩ := relGtElim_3 (S := zMod T × Fin (s + 1)) hΦ (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    nlinarith [Nat.one_le_two_pow (n := T)])
  obtain ⟨code⟩ : Nonempty ((zMod T × P) ⊕ A ↪ zMod (σ + T)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        pow_add]
      nlinarith [Nat.one_le_two_pow (n := T),
        Nat.mul_le_mul_left (2 ^ T) (show card P + s + 1 ≤ 2 ^ σ by omega)])
  refine ⟨fun g => Sum.elim (fun i => g i) (Sum.elim
    (fun q => (adjoinEqTop (rel (g, q.1) q.2.1 = q.2.2) : F)) fun q =>
      code (Sum.elim (fun o => nm ((g, o.1), o.2)) (fun p => Sum.inl (g, p)) q.1) q.2),
    fun x => ?_⟩
  rw [hEuclideanDomainIdentity]
  refine Eq.trans ?_ (argInlEqDeduction
    (fun p : zMod T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2))
    (fun a => let ⟨j, hj⟩ := hnm a; ⟨(j.1.1, j.1.2, j.2), hj⟩) (fun p => x p.1 p.2) fun u =>
      ∏ c : zMod T × Fin (s + 1), ((rel c fun t => u (c.1, c.2, t) : SignType) : submoduleInProof_3))
  rw [← sumIdentity_10]
  refine sum_congr rfl fun u _ => ?_
  rw [hc2Impl _ ?_, show ∀ f : zMod T × Fin (s + 1) → submoduleInProof_3, ∏ c, f c = ∏ g, ∏ i, f (g, i) from
    fun f => Fintype.prod_prod_type f]
  · exact congrArg₂ (· * ·) (propextExactsEq (iffCodeElim code
      (fun p : zMod T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2)) u
      fun p => x p.1 p.2)) (prod_congr rfl fun g _ => prod_congr rfl fun i _ => detLogEqUniv _ _)
  · exact fun g i => rfl
theorem matrixInProof_12 : MonoSubmoduleLocArgData := submoduleArgProdGt

end
end ArithmeticProofFramework.DyadicCycleBound
