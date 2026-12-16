module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Matrix

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : FamNodeData P B G)

theorem hqEq {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q)
    {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hp' : p <;> simp_all

theorem mulIdentity_268 {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r}
    (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp_all

theorem mulIdentity_592 {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> simp_all

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem ZXCondition.locUniv [Fintype V'] {S : FamImpl B Z' W' V' X'} {T : FamImpl B Z W V X} {y' : V' → P}
    {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : ProdCoeSortCondition_2 y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) :
    ZXCondition S y' T y := by
  classical
  refine ZXCondition.zXConditionY_2 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1)
    ((Loc.inlMemInr (L := fun v (x' : ∀ v, X' v) (_ : ∀ v, X v) => a v (x' v)) univ fun v _ =>
      ProdCoeSortCondition.detLog (p := y' v) fun _ _ _ _ h1 _ => by simp only [h1 v rfl]).mul (Loc.subst hg))
    fun z w x => ?_
  rw [detIdentityEqMul, h]
  simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem ZXCondition.inrInvFunOn [Nonempty Z'] {S : FamImpl B Z' W' V' X'} {T : FamImpl B Z W V X} {y' : V' → P}
    {y : V → P} (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K}
    (hK : Loc y' y K) (h : ∀ z w x, S z w x =
      if ∀ b, z b ∈ D b then detIdentity_4 K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    ZXCondition S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b u _ => if u ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← famZEqKerRange]
  funext z' w' x
  simp only [famZ, kerRange, Fintype.prod_ite_zero, prod_const_one, h]
  split_ifs with hD
  · rw [Fintype.sum_eq_single (fun b => j b (z' b)),
      if_pos fun b => (hj b).leftInvOn_invFunOn (hD b),
      if_pos fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    intro z hz
    refine ite_eq_right_iff.2 fun hf => ?_
    rw [if_neg fun hi => hz (funext fun b => by rw [← hf b, Function.invFunOn_eq (hi b)]), zero_mul]
  · refine (Fintype.sum_eq_zero _ fun z => ite_eq_right_iff.2 fun hf => ?_).symm
    rw [if_neg fun hi => hD fun b => hf b ▸ Function.invFunOn_mem (hi b), zero_mul]

def lab (node : A → B) (ArithmeticActionDenCondition : B → Finset M) : FamImpl B M Unit A fun _ => M :=
  fun z _ x => open Classical in
  if (∀ b, z b ∈ ArithmeticActionDenCondition b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem labNeZero (node : A → B) {ArithmeticActionDenCondition : B → Finset M} (h : ∀ b, (ArithmeticActionDenCondition b).Nonempty) :
    lab node ArithmeticActionDenCondition ≠ 0 := by
  choose m hm using h
  intro h0
  have := congrFun (congrFun (congrFun h0 m) fun _ => ()) fun a => m (node a)
  simp [lab, hm] at this

theorem nodeLab (T : FamImpl B Z W V X) (node : A → B) (ArithmeticActionDenCondition : B → Finset M) (y : V ⊕ A → P) :
    ZXCondition (T.famSetoidMembership node ArithmeticActionDenCondition) y (famInProof_8 T (lab node ArithmeticActionDenCondition)) y := by
  exact ZXCondition.zXConditionY (.refl _) (fun w => (w, ())) (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    mulIdentity_592 Iff.rfl

theorem labNode (T : FamImpl B Z W V X) (node : A → B) (ArithmeticActionDenCondition : B → Finset M) (y : V ⊕ A → P) :
    ZXCondition (famInProof_8 T (lab node ArithmeticActionDenCondition)) y (T.famSetoidMembership node ArithmeticActionDenCondition) y := by
  exact ZXCondition.zXConditionY (.refl _) Prod.fst (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    (mulIdentity_592 Iff.rfl).symm

theorem labNode_2 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {ArithmeticActionDenCondition : B → Finset M} {finiteSet_9 : B → Finset M'} (h : ∀ b, (ArithmeticActionDenCondition b).card ≤ (finiteSet_9 b).card) :
    ZXCondition (lab node ArithmeticActionDenCondition) pos (lab node finiteSet_9) pos := by
  classical
  choose j hjm hji using fun b => (ArithmeticActionDenCondition b).finite_toSet.exists_injOn_of_encard_le
    (t := (finiteSet_9 b : Set M')) (by simpa using h b)
  refine ZXCondition.inrInvFunOn j (ArithmeticActionDenCondition ·) hji id
    ((Loc.inlMemInr (L := fun a (x' : A → M) (_ : A → M') => if x' a ∈ ArithmeticActionDenCondition (node a) then (1 : ℚ) else 0)
      univ fun a _ => ProdCoeSortCondition.detLog (p := pos a) fun _ _ _ _ h1 _ =>
        congrArg (fun t => if t ∈ ArithmeticActionDenCondition (node a) then (1 : ℚ) else 0) (h1 a rfl)).mul
      (Loc.subst (g := fun (x : A → M) a => j (node a) (x a)) fun v _ _ h => by
        simp only [h v rfl])) fun z w x => ?_
  rw [detIdentityEqMul]
  simp only [lab, Fintype.prod_ite_zero, prod_const_one, Finset.mem_coe]
  by_cases hz : ∀ b, z b ∈ ArithmeticActionDenCondition b
  · rw [if_pos hz]
    exact mulIdentity_268 ⟨fun ⟨_, hx⟩ => ⟨fun a => hx a ▸ hz _, fun b => hjm b (hz b),
      fun a => by rw [hx a]⟩, fun ⟨hx, _, he⟩ => ⟨hz, fun a => hji _ (hx a) (hz _) (he a)⟩⟩
  · rw [if_neg hz, if_neg fun h => hz h.1]

theorem labGtPos {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (ArithmeticActionDenCondition : B → Finset M)
    (finiteSet_9 : B → Finset M') :
    ZXCondition (lab node fun b => ArithmeticActionDenCondition b ×ˢ finiteSet_9 b) pos ((lab node ArithmeticActionDenCondition).kroneckerMapEqTrace (lab node finiteSet_9)) pos ∧
      ZXCondition ((lab node ArithmeticActionDenCondition).kroneckerMapEqTrace (lab node finiteSet_9)) pos (lab node fun b => ArithmeticActionDenCondition b ×ˢ finiteSet_9 b) pos := by
  have h : ∀ z w x, lab node (fun b => ArithmeticActionDenCondition b ×ˢ finiteSet_9 b) z w x =
      (lab node ArithmeticActionDenCondition).kroneckerMapEqTrace (lab node finiteSet_9) z (fun _ => ((), ())) x := by
    intro z w x
    simp only [FamImpl.kroneckerMapEqTrace, ArithmeticProofFramework.tensorKroneckerProduct, lab]
    exact mulIdentity_268 (by simp only [mem_product, Prod.ext_iff, forall_and]; tauto)
  exact ⟨ZXCondition.zXConditionY (.refl _) (fun _ => ((), ())) (g := id) (fun _ _ _ h => h _ rfl) h,
    ZXCondition.zXConditionY (.refl _) (fun _ => ()) (g := id) (fun _ _ _ h => h _ rfl) fun z _ x =>
      (h z _ x).symm⟩

def univInProof_9 (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem falseIdentity {b : B} {z : B → Bool} :
    (∀ b', z b' ∈ univInProof_9 b b') ↔ ∀ b', b' ≠ b → z b' = false := by
  exact forall_congr' fun b' => by by_cases h : b' = b <;> simp [univInProof_9, h]

theorem famGtPos (node : A → B) (pos : A → P) (b : B) :
    ZXCondition (FamImpl.famInProof_18 b {a // node a = b}) (fun a => pos a) (lab node (univInProof_9 b)) pos := by
  classical
  refine ZXCondition.zXConditionY (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' hx => by
      show dite _ _ _ = dite _ _ _
      split
      exacts [hx _ rfl, rfl]) fun z w x => ?_
  simp only [FamImpl.famInProof_18, lab, Equiv.refl_apply, id, falseIdentity]
  refine hqEq ⟨fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  · by_cases ha : node a = b
    · rw [dif_pos ha, h2, ha]
    · rw [dif_neg ha, h1 _ ha]
  · have := h2 a.1
    rwa [dif_pos a.2, a.2] at this

theorem labGtPos_2 (node : A → B) (pos : A → P) (b : B) :
    ZXCondition (lab node (univInProof_9 b)) pos (FamImpl.famInProof_18 b {a // node a = b}) fun a => pos a := by
  classical
  refine ZXCondition.locUniv (.refl _) id (fun a t => if node a ≠ b → t = false then 1 else 0)
    (g := fun x a => x a.1) (fun v _ _ h => h v.1 rfl) fun z w x => ?_
  simp only [lab, FamImpl.famInProof_18, Fintype.prod_ite_zero, prod_const_one, Equiv.refl_apply, id,
    falseIdentity]
  refine mulIdentity_268 ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (h2 a).trans (h1 _ ha), h1,
    fun a => (h2 a).trans (by rw [a.2])⟩, fun ⟨h0, h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  by_cases ha : node a = b
  · exact (h2 ⟨a, ha⟩).trans (by rw [ha])
  · exact (h0 a ha).trans (h1 _ ha).symm

theorem aLeB_15 {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  push_neg at hab
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 hab)] at hn
  linarith [h n]

theorem logIdentity_104 (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) :
    μ k = μ 2 / Real.log 2 * Real.log k := by
  have h1 : μ 1 = 0 := by simpa using mul 1 1 one_pos one_pos
  have hp : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, mul _ _ (pow_pos ha n) ha, ih]; push_cast; ring
  have hl := Real.log_pos one_lt_two
  have h2 : 0 ≤ μ 2 := by linarith [mono 1 2 one_pos one_le_two]
  rw [div_mul_eq_mul_div, eq_div_iff hl.ne']
  refine le_antisymm (aLeB_15 (C := μ 2 * Real.log 2) fun n => ?_)
    (aLeB_15 (C := μ 2 * Real.log 2) fun n => ?_)
  all_goals
    have hknImpl := pow_pos hk n
    have hlo := Nat.pow_log_le_self 2 hknImpl.ne'
    have hhi := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    have a1 := mono _ _ (pow_pos two_pos _) hlo
    have a2 := mono _ _ hknImpl hhi
    have b1Impl := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).2 hlo)
    have b2Impl := Real.log_le_log (by exact_mod_cast hknImpl) ((Nat.cast_le (α := ℝ)).2 hhi)
    simp only [hp _ _ hk, hp _ _ two_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_succ]
      at a1 a2 b1Impl b2Impl
    nlinarith [mul_le_mul_of_nonneg_right a1 hl.le, mul_le_mul_of_nonneg_right a2 hl.le,
      mul_le_mul_of_nonneg_left b1Impl h2, mul_le_mul_of_nonneg_left b2Impl h2]

def univSup_16 (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem univSupIdentity_4 (m : B → ℕ) (b : B) : (univSup_16 m b).card = m b := by
  simp [univSup_16]

theorem labIdentity_13 {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {ArithmeticActionDenCondition : B → Finset M} {finiteSet_9 : B → Finset M'} (h : ∀ b, (ArithmeticActionDenCondition b).card = (finiteSet_9 b).card) :
    ψ.val (lab node ArithmeticActionDenCondition) pos = ψ.val (lab node finiteSet_9) pos := by
  exact supportMonomialEqStep ψ (labNode_2 node pos fun b => (h b).le) (labNode_2 node pos fun b => (h b).ge)

theorem labEqNode (node : A → B) (pos : A → P) {ArithmeticActionDenCondition : B → Finset M} (hM : ∀ b, (ArithmeticActionDenCondition b).Nonempty) :
    ψ.val (lab node ArithmeticActionDenCondition) pos =
      ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (ArithmeticActionDenCondition b).card := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · have : IsEmpty A := ⟨fun a => isEmptyElim (node a)⟩
    rw [show lab node ArithmeticActionDenCondition = evalIdentity_2 default 1 by ext; simp [lab, evalIdentity_2]; exact Subsingleton.elim _ _,
      Finset.univ_eq_empty, Finset.sum_empty]
    exact le_antisymm ((valueNonnegLe ψ (zXConditionEvalIdentity _ 1 pos Empty.elim)).trans_eq (valueEqZero_321 ψ 1 _))
      (valueNonneg_3 ψ _ _)
  haveI : Nonempty M := ⟨(hM b₀).choose⟩
  set lam : (B → ℕ) → ℝ := fun m => ψ.val (lab node (univSup_16 m)) pos
  have hcongrImpl : ∀ {M' : Type} [Fintype M'] [Nonempty M'] (finiteSet_9 : B → Finset M'),
      ψ.val (lab node finiteSet_9) pos = lam fun b => (finiteSet_9 b).card := fun finiteSet_9 =>
    labIdentity_13 ψ node pos fun b => (univSupIdentity_4 (fun b => (finiteSet_9 b).card) b).symm
  have hmono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    valueNonnegLe ψ (labNode_2 node pos fun b => by rw [univSupIdentity_4, univSupIdentity_4]; exact h b)
  have hNeInProof : ∀ m : B → ℕ, (∀ b, 0 < m b) → lab node (univSup_16 m) ≠ 0 := fun m hm =>
    labNeZero node fun b => card_pos.1 (by rw [univSupIdentity_4]; exact hm b)
  have haddImpl : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) →
      lam (m * m') = lam m + lam m' := by
    intro m m' hm hm'
    have e1 : ψ.val (lab node fun b => univSup_16 m b ×ˢ univSup_16 m' b) pos = lam (m * m') := by
      rw [hcongrImpl (fun b => univSup_16 m b ×ˢ univSup_16 m' b)]
      congr 1; funext b; simp [card_product, univSupIdentity_4]
    rw [← e1, supportMonomialEqStep ψ (labGtPos node pos _ _).1 (labGtPos node pos _ _).2,
      ψ.mul pos (hNeInProof m hm) (hNeInProof m' hm')]
  have h1 : lam 1 = 0 := by simpa using haddImpl 1 1 (fun _ => one_pos) fun _ => one_pos
  have hms : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < (Pi.mulSingle b k : B → ℕ) b' :=
    fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs
    exacts [hk, one_pos]
  have hsingle : ∀ b (k : ℕ), 0 < k →
      lam (Pi.mulSingle b k) = ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := by
    intro b k hk
    have e : lam (Pi.mulSingle b 2) = ψ.val (lab node (univInProof_9 b)) pos := by
      rw [hcongrImpl (univInProof_9 b)]
      congr 1; funext b'; by_cases h : b' = b <;> simp [univInProof_9, h, Pi.mulSingle_apply]
    rw [logIdentity_104 (fun k => lam (Pi.mulSingle b k)) (fun a a' ha ha' => by
        rw [← haddImpl _ _ (hms b a ha) (hms b a' ha'), Pi.mulSingle_mul])
      (fun a a' _ h => hmono _ _ (Pi.mulSingle_mono b h)) hk, e,
      supportMonomialEqStep ψ (labGtPos_2 node pos b) (famGtPos node pos b), FamNodeData.I]
  have hprodImpl : ∀ m : B → ℕ, (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) =
        ∑ b ∈ s, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (m b) := by
    intro m hm s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, haddImpl _ _ (hms a _ (hm a)) ?_, hsingle a _ (hm a), ih]
      intro b
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => hms i _ (hm i) b
  rw [hcongrImpl ArithmeticActionDenCondition, ← hprodImpl _ (fun b => card_pos.2 (hM b)), univ_prod_mulSingle]

theorem nodeIdentity {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (ArithmeticActionDenCondition : B → Finset M) (hM : ∀ b, (ArithmeticActionDenCondition b).Nonempty) :
    ψ.val (T.famSetoidMembership node ArithmeticActionDenCondition) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (ArithmeticActionDenCondition b).card := by
  rw [supportMonomialEqStep ψ (nodeLab T node ArithmeticActionDenCondition _) (labNode T node ArithmeticActionDenCondition _),
    famEqAdd ψ h0 (labNeZero node hM) y pos, labEqNode ψ node pos hM]

theorem posBound_4 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (valueNonnegLe ψ (ZXCondition.zXConditionY_2 (fun _ => .refl _) (fun _ _ => id)
    (fun _ _ _ => 1) (Loc.inlMemInr (L := fun a (x' : A' → Bool) (x : A → Bool) =>
      if x' a = x (f a) then (1 : ℚ) else 0) univ fun a _ => ProdCoeSortCondition.detLog (p := pos (f a))
        fun _ _ _ _ h1 h2 =>
          congrArg₂ (fun s t => if s = t then (1 : ℚ) else 0) (h1 a rfl) (h2 (f a) rfl))
      fun z w x' => ?_))
    (Real.log_pos one_lt_two).le
  simp only [Equiv.refl_apply, id, prod_const_one, one_mul, detIdentity_4, FamImpl.famInProof_18]
  rw [Fintype.sum_eq_single (fun _ => z b) fun x hx =>
    mul_eq_zero_of_right _ (if_neg fun h => hx (funext h.2))]
  simp only [Fintype.prod_ite_zero, prod_const_one]
  exact mulIdentity_268 (by tauto)

theorem posIdentity {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  refine le_antisymm (posBound_4 ψ b pos f) ?_
  have := posBound_4 ψ b (pos ∘ f) (Function.surjInv hf)
  rwa [show (pos ∘ f) ∘ Function.surjInv hf = pos from
    funext fun a => by simp [Function.surjInv_eq hf]] at this

theorem posBound_3 {F : TensorValuation P} (hF : ψ.StrictDerivationCondition F id id) (b : B) (pos : A → P) :
    F.g pos ≤ ψ.I b pos := by
  classical
  rw [TensorValuation.g, FamNodeData.I]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · rw [F.const (equalityTensor (A := Bool) (univ : Finset A)) pos fun u => isEmptyElim u]
    exact valueNonneg_3 ψ _ _
  have he : equalityTensor (A := Bool) (univ : Finset A) =
      (FamImpl.famInProof_18 b A).fderivEqMul (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [FamImpl.fderivEqMul, prod_const_one, one_mul, FamImpl.famInProof_18]
    rw [Fintype.sum_eq_single (Function.update (fun _ => false) b (x a₀)) fun z hz => ?_]
    · simp only [equalityTensor, mem_univ, true_implies, forall_const, Function.update_self]
      exact hqEq ⟨fun h => ⟨fun b' hb' => Function.update_of_ne hb' _ _, fun a => h a a₀⟩,
        fun ⟨_, h⟩ u v => (h u).trans (h v).symm⟩
    exact if_neg fun ⟨h1, h2⟩ => hz (funext fun b' => if hb : b' = b then by subst hb; simp [h2 a₀]
      else by simp [h1 b' hb, Function.update_of_ne hb])
  exact (hF _ pos).symm.trans_le (by rw [he]; exact famBound ψ _ pos _ _)

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
