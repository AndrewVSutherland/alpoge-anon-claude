module

public import P.Framework.DyadicCycleBound.SumProductFormulas.ArgComp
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
variable [Val]
def SubmoduleTagCondition : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → submoduleInProof_3) (b : (ι → F) → F), CompCondition b → submoduleInProof_14 s Φ →
  submoduleInProof_14 (10 * s) fun x => if b x = 1 then Φ x else 1
def TagCardCondition : Prop := ∀ (ι J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → submoduleSubmonoidEnd → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, CompCondition (tag · j k)) → (∀ j k, CompCondition (val · j k)) →
  submoduleInProof_14 (1000 * card J * (card submoduleSubmonoidEnd + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    adjoinEqTop (∀ j j', tag x j = tag x j' → val x j = val x j')
def TagCardCondition_2 : Prop := ∀ (ι J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] (σ T : ℕ)
  (ad : Fin T → ι)
  (tag : (ι → F) → J → submoduleSubmonoidEnd → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, CompCondition (tag · j k)) → (∀ j k, CompCondition (val · j k)) → ∃ Θ : (zMod T → ι → F) → submoduleInProof_3,
  subalgebraInProof_7 (1000 * card J * (card submoduleSubmonoidEnd + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧
    ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = adjoinEqTop (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def HeightOneSpectrumAsIdealCondition : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, CompCondition (act · j)) → (∀ j k, CompCondition (val · j k)) → (∀ j k, CompCondition (out · j k)) →
  submoduleInProof_14 (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    adjoinEqTop (∀ i : Fin n, out x i = submoduleGtAct (act x · = 1) (val x) i)
def CardSubmoduleCondition_2 : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (zMod T → D ⊕ P → F) → submoduleInProof_3),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧
    subalgebraInProof_7 (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (zMod T × P → F) → submoduleInProof_3, SubmoduleValCondition (s * 2 ^ T) Φ → ∃ d : zMod T → D → F,
      ∀ x : zMod T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure MonoSubmoduleLocArgData : Prop where
  mono : ∀ {T ι s s'} {Θ : (zMod T → ι → F) → submoduleInProof_3}, subalgebraInProof_7 s Θ → s ≤ s' → subalgebraInProof_7 s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → submoduleInProof_3}, submoduleInProof_14 s Φ → subalgebraInProof_7 s fun x : zMod T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ carrierInProof : (zMod T → ι → F) → submoduleInProof_3}, subalgebraInProof_7 s Θ → subalgebraInProof_7 s' carrierInProof →
    subalgebraInProof_7 (s + s') fun x => Θ x * carrierInProof x
  add : ∀ {T ι s s'} {Θ carrierInProof : (zMod T → ι → F) → submoduleInProof_3}, subalgebraInProof_7 s Θ → subalgebraInProof_7 s' carrierInProof →
    subalgebraInProof_7 (10 * (s + s') + T + 1) fun x => Θ x + carrierInProof x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (zMod T → ι ⊕ B → F) → submoduleInProof_3}, subalgebraInProof_7 s Θ →
    subalgebraInProof_7 (card B + s) fun x => ∑ b : zMod T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (zMod T → ι → F) → submoduleInProof_3} {f : (κ → F) → ι → F}, subalgebraInProof_7 s Θ →
    (∀ i, CompCondition (f · i)) →
    subalgebraInProof_7 s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (zMod T → ι → F) → submoduleInProof_3}, subalgebraInProof_7 s Θ →
    submoduleInProof_14 (2 ^ T * s) fun x : zMod T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma oneGt : submoduleInProof_14 s fun _ : ι → F => 1 :=
  (submoduleInProof_14.prodMemCard (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 1) nofun).mono (by simp)
    fun _ => by simp

private lemma submoduleIdentity_78 {v o : (ι → F) → F} (hvImpl : CompCondition v) (ho : CompCondition o) {G : F → (ι → F) → submoduleInProof_3}
    {t : F → ℕ} (hG : ∀ c, submoduleInProof_14 (t c) fun y : ι ⊕ F → F =>
      if y (Sum.inr c) = 1 then G c (fun j => y (Sum.inl j)) else 1) :
    submoduleInProof_14 (4 + ∑ c, t c) fun x => if o x = 1 then G (v x) x else 1 := by
  have hr := submoduleGt fun c : F => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (Sum.inr c)) (hvImpl.supportEqAlgebraMap Sum.inl) (ho.supportEqAlgebraMap Sum.inl)
    fun u w z => u = adjoinEqTop (w = c) * z
  refine (submoduleCard (hr.mul (submoduleInProof_14.prodMemCard hG))).mono (by simp <;> omega)
    fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, sumIdentity_4]
  rw [Finset.prod_eq_single (v x) (fun c _ hc => by simp [adjoinEqTop, Ne.symm hc]) (by simp)]
  eta_reduce
  simp [adjoinEqTop]

lemma submoduleIdentity_136 (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F)
    (f : (Fin n → F) → submoduleInProof_3),
    (∀ y, SignTypeExactsCondition (f y)) → (∀ i, CompCondition (a · i)) → CompCondition o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ submoduleInProof_14 s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf ha ho
    exact ⟨1, by norm_num, (submoduleInProof_14.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => SignTypeExactsCondition.computableGt_2 (hf 0) SignTypeExactsCondition.ackMembership).mono le_rfl fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    choose t ht hn using fun c : F => ih (ι := ι ⊕ F) (fun y => Fin.tail (a fun j => y (Sum.inl j)))
      (fun y => y (Sum.inr c)) (fun z => f (Fin.cons c z)) (fun _ => hf _)
      (fun i => (ha i.succ).supportEqAlgebraMap _) (CompCondition.existsArithmeticAbelianHeights _)
    have hs := sum_le_sum fun c (_ : c ∈ univ) => ht c
    simp [sum_add_distrib] at hs
    exact ⟨_, by rw [pow_succ]; omega, (submoduleIdentity_78 (G := fun c x => f (Fin.cons c (Fin.tail (a x))))
      (ha 0) ho hn).mono le_rfl fun x => by rw [Fin.cons_self_tail]⟩

private lemma mulIdentity_980 (G : (Unit → F) → submoduleInProof_3) (c : F) :
    ∑ b : Unit → F, adjoinEqTop (b () = c) * G b = G fun _ => c := by
  rw [Fintype.sum_eq_single fun _ => c]
  · simp [adjoinEqTop]
  · intro b hb
    rw [valueEqZero_9, zero_mul]
    exact fun e => hb (funext fun _ => e)

theorem submoduleCard_4 (ι : Type) [Fintype ι] (Φ : (ι → F) → submoduleInProof_3) (hΦ : ∀ x, SignTypeExactsCondition (Φ x) := by submoduleInProof_697) :
    submoduleInProof_14 (8 * 2 ^ card ι) Φ := by
  let e := Fintype.equivFin ι
  obtain ⟨s, hs, h⟩ := submoduleIdentity_136 (card ι) (ι := ι ⊕ Unit) (fun y i => y (Sum.inl (e.symm i)))
    (fun y => y (Sum.inr ())) (fun z => Φ fun j => z (e j)) (fun _ => hΦ _) (fun _ => CompCondition.existsArithmeticAbelianHeights _)
    (CompCondition.existsArithmeticAbelianHeights _)
  refine (submoduleCard ((submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (Sum.inr ())) (CompCondition.existsArithmeticAbelianHeights (Sum.inr ())) (CompCondition.existsArithmeticAbelianHeights (Sum.inr ()))
    fun u _ _ => u = 1).mul h)).mono (by simp <;> omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, mulIdentity_980]
  simp

private lemma submoduleGtRel_2 (arg : NumberFieldFinrankCondition_4 → ι) (rel : MatrixOverCondition) : submoduleInProof_14 1 fun x => rel.ev fun t => x (arg t) :=
  ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => Sum.inl (arg t), fun _ => rel, by simp,
    by simp, fun x => by simp⟩

lemma submoduleEqRel {b : (ι → F) → F} (hb : CompCondition b) (arg : NumberFieldFinrankCondition_4 → ι) (rel : MatrixOverCondition) :
    submoduleInProof_14 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with r | ⟨tb, g, l⟩
  · refine (submoduleIdentity_78 (G := fun c x => (r ![c, x (arg (Sum.inl 1)), x (arg (Sum.inl 2))] : submoduleInProof_3))
      (CompCondition.existsArithmeticAbelianHeights (arg (Sum.inl 0))) hb fun c => submoduleInProof_14.val (CompCondition.existsArithmeticAbelianHeights (Sum.inr c))
      (CompCondition.existsArithmeticAbelianHeights (Sum.inl (arg (Sum.inl 1)))) (CompCondition.existsArithmeticAbelianHeights (Sum.inl (arg (Sum.inl 2)))) fun u v w =>
        if u = 1 then (r ![c, v, w] : submoduleInProof_3) else 1).mono (by simp) fun x => ?_
    simp only [MatrixOverCondition.ev, Sum.elim_inl]
    congr
    ext t
    fin_cases t <;> rfl
  have h := submoduleGtRel_2 (ι := ι ⊕ Unit)
    (Sum.elim (fun t => if t = 0 then Sum.inr () else Sum.inl (arg (Sum.inl t)))
    fun k => Sum.inl (arg (Sum.inr k))) (Sum.inr (tb, id, l) : MatrixOverCondition)
  refine (submoduleCard ((submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (Sum.inr ())) (hb.supportEqAlgebraMap Sum.inl)
    (CompCondition.existsArithmeticAbelianHeights (Sum.inl (arg (Sum.inl 0))))
    fun u w z => u = adjoinEqTop (w = 1) * g z).mul h)).mono (by simp) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, mulIdentity_980]
  eta_reduce
  by_cases hx : b x = 1 <;> simp [MatrixOverCondition.ev, hx, adjoinEqTop]

theorem argRel : SubmoduleTagCondition := by
  rintro ι s Φ b hb ⟨A, addSubgroupLam, _, _, arg, rel, hA, hC, hΦ⟩
  refine (submoduleCard ((submoduleGtProd fun c => submoduleEqRel (hb.supportEqAlgebraMap Sum.inl) (arg c) (rel c)).mul
    (submoduleGt fun a => submoduleGt_2 (hb.supportEqAlgebraMap Sum.inl) (CompCondition.existsArithmeticAbelianHeights (Sum.inr a)) (CompCondition.existsArithmeticAbelianHeights (Sum.inr a))
      fun u w _ => u ≠ 1 → w = 0))).mono (by omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  by_cases hx : b x = 1
  · simp [hx, hΦ]
  · simp [hx, adjoinEqTop, ← funext_iff]

lemma elimGt_4 {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → submoduleInProof_3) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  exact (((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ =>
    (Equiv.sumArrowEquivProdArrow A B F).symm)).sum_comp f).symm.trans
    (Fintype.sum_prod_type' fun (a : X → A → F) (b : X → B → F) => f fun g => Sum.elim (a g) (b g))

variable {Θ carrierInProof : (zMod T → ι → F) → submoduleInProof_3}
lemma submoduleArg (h : subalgebraInProof_7 s Θ) (hs : s ≤ s') (e : ∀ x, carrierInProof x = Θ x) : subalgebraInProof_7 s' carrierInProof := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).trans (h3 x)⟩
lemma prodGt_3 {Ψ : (zMod T × ι → F) → submoduleInProof_3} (h : submoduleInProof_14 s Ψ) :
    subalgebraInProof_7 s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t =>
    (arg c t).elim (fun p => (p.1, Sum.inl p.2)) fun a => (0, Sum.inr a),
    rel, h1, h2, fun x => ?_⟩
  simp only [h3, ← sumIdentity_8]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with p | a <;> simp [hp]
lemma elimGt_2 {B : Type} [Fintype B] {Θ : (zMod T → ι ⊕ B → F) → submoduleInProof_3} (h : subalgebraInProof_7 s Θ) :
    subalgebraInProof_7 (card B + s) fun x => ∑ b : zMod T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1,
    ((arg c t).2.elim (Sum.elim Sum.inl fun b => Sum.inr (Sum.inl b)) fun a => Sum.inr (Sum.inr a) :
      ι ⊕ (B ⊕ A))), rel,
    by simp <;> omega, by omega, fun x => ?_⟩
  rw [elimGt_4]
  simp only [h3]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => prod_congr rfl fun g _ =>
    prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, (i | i) | i⟩ <;> simp [hp]
lemma matrixIdentity_25 (h : subalgebraInProof_7 s Θ) (h' : subalgebraInProof_7 s' carrierInProof) : subalgebraInProof_7 (s + s') fun x => Θ x * carrierInProof x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', uniformBounds_27, h1Impl, h2', h3Impl⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance,
    Sum.elim (fun c t => ((arg c t).1, (arg c t).2.map id .inl))
    fun c t => ((arg' c t).1, (arg' c t).2.map id .inr), Sum.elim rel uniformBounds_27,
    by simp <;> omega, by simp <;> omega, fun x => ?_⟩
  simp only [h3, h3Impl]
  rw [elimGt_4, sum_mul_sum]
  simp [← prod_mul_distrib, Fintype.prod_sum_type, Sum.elim_map, Function.comp_def]
lemma argRelGt {f : (κ → F) → ι → F} (h : subalgebraInProof_7 s Θ) (hf : ∀ i, CompCondition (f · i)) :
    subalgebraInProof_7 s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose j φ hj using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map j id),
    fun c => (rel c).intermediateFieldGt fun t => (arg c t).2.elim φ fun _ => id, h1, h2, fun x => ?_⟩
  simp only [h3, MatrixOverCondition.evalIdentity_16]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | a⟩ <;> simp [hp, hj]
lemma submoduleInProof_246 (h : subalgebraInProof_7 s Θ) : submoduleInProof_14 (2 ^ T * s) fun x : zMod T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨zMod T × A, zMod T × C, inferInstance, inferInstance, fun p t =>
    (arg p.2 t).2.map (p.1 + (arg p.2 t).1, ·) (p.1 + (arg p.2 t).1, ·), fun p => rel p.2,
    by simp [h1], by simp [h2],
    fun x => ?_⟩
  simp only [h3]
  rw [← (Equiv.curry (zMod T) A F).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | b⟩ <;> simp [hp]
lemma existsSubmodule_19 (h : subalgebraInProof_7 s Θ) (b : ι) (v : F) : ∃ carrierInProof : (zMod T → ι → F) → submoduleInProof_3, subalgebraInProof_7 (10 * s) carrierInProof ∧
    ∀ x c, (∀ g, x g b = c) → carrierInProof x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hf : CompCondition fun y : zMod T × (ι ⊕ A) → F => (adjoinEqTop (y (0, Sum.inl b) = v) : F) :=
    (CompCondition.existsArithmeticAbelianHeights ((0 : zMod T), (Sum.inl b : ι ⊕ A))).map fun u => adjoinEqTop (u = v)
  refine ⟨_, submoduleArg (elimGt_2 (prodGt_3 ((submoduleGtProd fun c => submoduleEqRel hf (arg c) (rel c)).mul
    (submoduleGt fun a => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (0, Sum.inl b)) (CompCondition.existsArithmeticAbelianHeights (0, Sum.inr a))
      (CompCondition.existsArithmeticAbelianHeights (0, Sum.inr a))
      fun u w _ => u ≠ v → w = 0)))) (by omega) fun _ => rfl, fun x c hx => ?_⟩
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, hx]
  by_cases hc : c = v
  · subst hc
    simp [adjoinEqTop, h3]
  · simp only [ne_eq, hc, DyadicCycleBound.valueEqZero_75, zero_ne_one, ↓reduceIte, prod_const_one, one_mul,
      not_false_eq_true, true_implies,
      DyadicCycleBound.prodIdentity]
    rw [Fintype.sum_eq_single 0 fun u hu => valueEqZero_9 fun h => hu (funext fun g => funext (h g))]
    simp
lemma cNeAlgebraMap_2 {b : zMod T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have key : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [sum_insert hj, add_comm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g j) with e | e <;> simp [e, h, ih]
  simpa [Finset.univ_sum_single] using key univ
lemma addGt_13 (h : subalgebraInProof_7 s Θ) (h' : subalgebraInProof_7 s' carrierInProof) : subalgebraInProof_7 (10 * (s + s') + T + 1) fun x => Θ x + carrierInProof x := by
  obtain ⟨P, hP, ePImpl⟩ := existsSubmodule_19 (argRelGt (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h
    fun _ => CompCondition.existsArithmeticAbelianHeights _) (Sum.inr ()) 0
  obtain ⟨Q, hQ, eQImpl⟩ := existsSubmodule_19 (argRelGt (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h'
    fun _ => CompCondition.existsArithmeticAbelianHeights _) (Sum.inr ()) 1
  refine submoduleArg (elimGt_2 (matrixIdentity_25 (matrixIdentity_25 hP hQ) (prodGt_3 (submoduleGt fun i : Fin T =>
    submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (0, Sum.inr ())) (CompCondition.existsArithmeticAbelianHeights (Pi.single i 1, Sum.inr ())) (CompCondition.existsArithmeticAbelianHeights (0, Sum.inr ()))
      fun u w _ => u = w)))) (by simp <;> omega) fun x => ?_
  have hElimIdentity_11 := fun c => ePImpl (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  have hAlgebraMapIdentity_58 := fun c => eQImpl (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  rw [← Fintype.sum_of_injective (fun (c : F) (_ : zMod T) (_ : Unit) => c)
    (fun c c' e => congrFun (congrFun e 0) ()) _ _ ?_ fun _ => rfl]
  · rw [show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
    simp [hElimIdentity_11, hAlgebraMapIdentity_58]
  · intro u hu
    simp only [Sum.elim_inr, add_zero, DyadicCycleBound.prodIdentity]
    rw [valueEqZero_9, mul_zero]
    intro hallImpl
    exact hu ⟨u 0 (), funext fun g => funext fun _ =>
      (cNeAlgebraMap_2 (b := fun g => u g ()) (fun g i => (hallImpl g i).symm) g).symm⟩

theorem submoduleArgProdGt : MonoSubmoduleLocArgData :=
  ⟨fun h hs => submoduleArg h hs fun _ => rfl,
    fun h => submoduleArg (prodGt_3 (submoduleGt_5 h fun i => ((0 : zMod _), i))) le_rfl fun x => by simp,
    matrixIdentity_25, addGt_13, elimGt_2, argRelGt, submoduleInProof_246⟩
lemma subalgebraInProof_7.lift' {V V' : Val} (h : V.Le V') {Θ : (zMod T → ι → F) → submoduleInProof_3} (H : @subalgebraInProof_7 V _ _ s Θ) :
    @subalgebraInProof_7 V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hr using fun c => MatrixOverCondition.exists_liftImpl h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
(hr c _).symm)⟩
lemma subalgebraInProof_7.lift (H : @subalgebraInProof_7 Val.aevalEqZero_2 _ _ s Θ) : subalgebraInProof_7 s Θ := subalgebraInProof_7.lift' (Val.valInProof_4 _) H
end
end ArithmeticProofFramework.DyadicCycleBound
