module
public import P.Framework.DyadicCycleBound.EqualityGadgets.ComapEqValuation
public import P.Framework.DyadicCycleBound.EqualityGadgets.ExtendSupp

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x x' w s : ℕ} {p : AddMonoidAlgebraData} {ι : Type}

def addSubgroupInProof_44 (y : Bool × Bool × addSubgroupInProof x' w → F) : Fin 4 → addSubgroupInProof x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]

def submoduleInProof_410 (S : subalgebraInProof_3 D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × addSubgroupInProof x' w → F) : submoduleInProof_3 :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def submoduleInProof_398 (S : subalgebraInProof_3 D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × addSubgroupInProof x' w → F) : submoduleInProof_3 :=
  cond b (adjoinEqTop (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : subalgebraInProof_3 D i p x' w s)

lemma subgroupGtSubmodule_3 [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × addSubgroupInProof x' w → F} (hz : ∀ k, CompCondition (z · k))
    (hy : ∀ k, CompCondition (y · k)) : subgroupInProof_3 D i ((2 * x' + 3) * s) fun u => submoduleInProof_410 S c b (z u) (y u) := by
  have hΦ : subgroupInProof_3 D i (s + s) fun x : ι ⊕ addSubgroupInProof (x' + 1 - c) w → F =>
      S.P c (cond b 1 0) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (false, q))
        (fun q => z (fun j => x (.inl j)) (some (false, q.1), q.2)) (fun q => x (.inr q)) *
      S.P c (cond b 2 3) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (true, q))
        (fun q => z (fun j => x (.inl j)) (some (true, q.1), q.2)) (fun q => x (.inr q)) :=
    (S.addSubgroupInProof_23 c _ (fun k => (hz (none, k)).supportEqAlgebraMap Sum.inl) (fun k => (hy (false, k)).supportEqAlgebraMap Sum.inl)
      (fun k => (hz (some (false, k.1), k.2)).supportEqAlgebraMap Sum.inl) fun k => CompCondition.existsArithmeticAbelianHeights (Sum.inr k)).mul
      (S.addSubgroupInProof_23 c _ (fun k => (hz (none, k)).supportEqAlgebraMap Sum.inl) (fun k => (hy (true, k)).supportEqAlgebraMap Sum.inl)
        (fun k => (hz (some (true, k.1), k.2)).supportEqAlgebraMap Sum.inl) fun k => CompCondition.existsArithmeticAbelianHeights (Sum.inr k))
  refine hΦ.mprInProof.mono ?_ fun u => rfl
  simp only [addSubgroupInProof, Fintype.card_prod, Fintype.card_fin]
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le _ _) hs
  nlinarith

lemma subgroupGtSubmodule_4 (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × addSubgroupInProof x' w → F} (hz : ∀ k, CompCondition (z · k)) (hy : ∀ k, CompCondition (y · k)) :
    subgroupInProof_3 D i ((2 * x' + 3) * s) fun u => submoduleInProof_398 S h b (z u) (y u) := by
  cases b
  · refine (S.subgroupGt h (X := fun u => ![fun q => y u (false, q), fun q => z u ((false, q.1), q.2),
        fun q => z u ((true, q.1), q.2), fun q => y u (true, q)]) fun v k => ?_).mono (by nlinarith) fun u => rfl
    fin_cases v
    · exact hy (false, k)
    · exact hz ((false, k.1), k.2)
    · exact hz ((true, k.1), k.2)
    · exact hy (true, k)
  · refine (subgroupInProof_3.fderivBound (submoduleGt_8 hz fun k => hy (k.1.1, k.1.2, k.2))).mono ?_ fun u => rfl
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have := Nat.mul_le_mul_left (2 * x') hs
    nlinarith

lemma sumIdentity_151 {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → submoduleInProof_3) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  let e : (Option (Bool × A) × B → F) ≃ (B → F) × (A × B → F) × (A × B → F) :=
    { toFun := fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2), fun q => z (some (true, q.1), q.2))
      invFun := fun t q => match q with
        | (none, k) => t.1 k
        | (some (false, a), k) => t.2.1 (a, k)
        | (some (true, a), k) => t.2.2 (a, k)
      left_inv := fun z => by funext q; rcases q with ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl
      right_inv := fun t => rfl }
  refine (Fintype.sum_equiv e _ (fun t => H t.1 t.2.1 t.2.2) fun z => rfl).trans ?_
  simp only [Fintype.sum_prod_type]

lemma submoduleEqAddSubgroup_4 (c : Fin (x' + 1)) (y : Bool × Bool × addSubgroupInProof x' w → F) :
    ∑ z, ∏ b, submoduleInProof_410 S c b z (fun q => y (b, q)) = hat S.P c (addSubgroupInProof_44 y) := by
  refine (sumIdentity_151 (fun θ f₀ f₁ => ∏ b, ∑ t, S.P c (cond b 1 0) θ (fun q => y (b, false, q)) f₀ t *
    S.P c (cond b 2 3) θ (fun q => y (b, true, q)) f₁ t)).trans ?_
  simp only [hat, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  dsimp [addSubgroupInProof_44]
  ring

lemma submoduleEqAddSubgroup_2 (h : Bool) (y : Bool × Bool × addSubgroupInProof x' w → F) :
    ∑ z, ∏ b, submoduleInProof_398 S h b z (fun q => y (b, q)) = S.G h (addSubgroupInProof_44 y) := by
  simp only [submoduleInProof_398, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  rw [ArithmeticProofFramework.DyadicCycleBound.sumIdentity_4]
  rfl

lemma sumIdentity_275 {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → submoduleInProof_3) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  have := Finset.sum_comm (s := (univ : Finset (A × A))) (t := (univ : Finset (B × B)))
    (f := fun p q => H p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

lemma cutOutInWeightGtAddSubgroup_3 (P : MatrixSubmoduleGoodFailData x' w) (c : Fin (x' + 1)) : CutOutInWeightImpl (fun q : Bool × Bool × addSubgroupInProof x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (addSubgroupInProof_44 y) := by
  have key : ∀ θ t₀ t₁, CutOutInWeightImpl (fun q : Bool × Bool × addSubgroupInProof x' w => q.2.1) (0 + 0) fun y =>
      (∑ f₀, P c 0 θ (fun q => y (false, false, q)) f₀ t₀ * P c 1 θ (fun q => y (true, false, q)) f₀ t₁) *
        ∑ f₁, P c 2 θ (fun q => y (true, true, q)) f₁ t₁ * P c 3 θ (fun q => y (false, true, q)) f₁ t₀ :=
    fun θ t₀ t₁ => (cutOutInWeightGt_3 (fun q : addSubgroupInProof x' w => ((false, false, q) : Bool × Bool × addSubgroupInProof x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₀, P c 0 θ a f₀ t₀ * P c 1 θ b f₀ t₁).mul
      (cutOutInWeightGt_3 (fun q : addSubgroupInProof x' w => ((true, true, q) : Bool × Bool × addSubgroupInProof x' w)) (fun q => (false, true, q))
      true (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₁, P c 2 θ a f₁ t₁ * P c 3 θ b f₁ t₀)
  refine ((cutOutInWeightGtSum fun θ => cutOutInWeightGtSum fun t₀ => cutOutInWeightGtSum fun t₁ => key θ t₀ t₁).congr fun y => ?_).mono
    (le_of_eq ?_)
  · simp only [hat]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [sumIdentity_275]
    refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_mul_sum]
    simp only [addSubgroupInProof_44, mul_assoc]
    rfl
  · simp [Fintype.card_prod, addSubgroupInProof]
    ring

lemma cutOutInWeightGtAddSubgroup_2 (G : (Fin 4 → addSubgroupInProof x' w → F) → submoduleInProof_3) : CutOutInWeightImpl (fun q : Bool × Bool × addSubgroupInProof x' w => q.2.1) (2 * (x' * w))
    fun y => G (addSubgroupInProof_44 y) := by
  have h := cutOutInWeightGt_2 (sd := fun q : Bool × Bool × addSubgroupInProof x' w => q.2.1)
    (fun a : Bool × addSubgroupInProof x' w => ((a.1, true, a.2) : Bool × Bool × addSubgroupInProof x' w)) true (fun _ => rfl)
    (T := fun u y => G ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => u (true, q),
      fun q => u (false, q)])
    fun u => cutOutInWeightGt_3 (fun q : addSubgroupInProof x' w => ((false, false, q) : Bool × Bool × addSubgroupInProof x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => G ![a, b, fun q => u (true, q), fun q => u (false, q)]
  refine (h.congr fun y => rfl).mono (le_of_eq ?_)
  simp [Fintype.card_prod, addSubgroupInProof]

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def elimInl_11 : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => elimInProof_36 none (e c)) fun h => elimInProof_36 (some h) e'
lemma elimInlEqAdd (c) : wt (elimInl_11 e e' (.inl c)) = 2 * c + 1 := by
  simp only [elimInl_11, Sum.elim_inl]
  rw [elimIdentity_10 _ (e c).injective, elimEqZero_3]
  simp [Fintype.card_option, Fintype.card_prod]
lemma elimInlInjective : (elimInl_11 e e').Injective := by
  rintro (c | h) (c' | h') H
  · have := congrArg wt H
    rw [elimInlEqAdd, elimInlEqAdd] at this
    exact congrArg _ (Fin.ext (by omega))
  · simp only [elimInl_11, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (tIdentity_4 H) (by simp)
  · simp only [elimInl_11, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (tIdentity_4 H) (by simp)
  · simp only [elimInl_11, Sum.elim_inr] at H
    simpa using tIdentity_4 H

def submoduleInProof_414 (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × addSubgroupInProof x' w → F) : submoduleInProof_3 :=
  adjoinEqTop (IsLeftCondition a θ) * comapEqValuation (elimInl_11 e e') a
    (Sum.elim (fun c => submoduleInProof_410 S c b (inrInProof_2 (e c) θ) y) fun h => submoduleInProof_398 S h b (inrInProof_2 e' θ) y)

lemma submoduleEqElim_6 (m) (y : Bool × Bool × addSubgroupInProof x' w → F) :
    ∑ θ, ∏ b, submoduleInProof_414 S e e' b (elimInl_11 e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (addSubgroupInProof_44 y)) (S.G · (addSubgroupInProof_44 y)) := by
  rcases m with c | h
  · have key : ∀ θ, ∏ b, submoduleInProof_414 S e e' b (elimInl_11 e e' (.inl c)) θ (fun q => y (b, q)) =
        adjoinEqTop (IsLeftCondition (elimInProof_36 none (e c)) θ) * ∏ b, submoduleInProof_410 S c b (inrInProof_2 (e c) θ) (fun q => y (b, q)) := by
      intro θ
      simp only [submoduleInProof_414, maskSubmoduleIdentity (elimInlInjective e e'), Sum.elim_inl, Fintype.prod_bool]
      simp only [elimInl_11, Sum.elim_inl]
      by_cases hj : IsLeftCondition (elimInProof_36 none (e c)) θ
      · simp only [oneIdentity_2 hj, one_mul]
      · simp only [valueEqZero_9 hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, elimEqSum none (e c).injective (fun z => ∏ b, submoduleInProof_410 S c b z (fun q => y (b, q))), submoduleEqAddSubgroup_4]
    rfl
  · have key : ∀ θ, ∏ b, submoduleInProof_414 S e e' b (elimInl_11 e e' (.inr h)) θ (fun q => y (b, q)) =
        adjoinEqTop (IsLeftCondition (elimInProof_36 (some h) e') θ) * ∏ b, submoduleInProof_398 S h b (inrInProof_2 e' θ) (fun q => y (b, q)) := by
      intro θ
      simp only [submoduleInProof_414, maskSubmoduleIdentity (elimInlInjective e e'), Sum.elim_inr, Fintype.prod_bool]
      simp only [elimInl_11, Sum.elim_inr]
      by_cases hj : IsLeftCondition (elimInProof_36 (some h) e') θ
      · simp only [oneIdentity_2 hj, one_mul]
      · simp only [valueEqZero_9 hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, elimEqSum (some h) e'.injective (fun z => ∏ b, submoduleInProof_398 S h b z (fun q => y (b, q))), submoduleEqAddSubgroup_2]
    rfl

lemma elimInlIdentity {b a θ y} (h : submoduleInProof_414 S e e' b a θ y ≠ 0) : IsLeftCondition a θ ∧ ∃ m, a = elimInl_11 e e' m := by
  have h1 := left_ne_zero_of_mul h
  refine ⟨by_contra fun hj => h1 (valueEqZero_9 hj), aEqMaskSubmodule (right_ne_zero_of_mul h)⟩
lemma aEqElimInl {a} {y : Bool × Bool × addSubgroupInProof x' w → F}
    (h : ∑ θ, ∏ b, submoduleInProof_414 S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = elimInl_11 e e' m := by
  obtain ⟨θ, -, hθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (elimInlIdentity S e e' fun h0 => hθ (Finset.prod_eq_zero (mem_univ true) h0)).2
end

include S in
theorem embeddingNonemptyOfCardLe_5 (hx : x' ≤ x) (hs : w ≤ s) : AddSubgroupSubmoduleCondition D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1) := fun c =>
    (Function.Embedding.nonempty_of_card_le (by have := c.2; simp [Fintype.card_option]; omega)).some
  have e' : Bool × Fin x' ↪ Fin (2 * x + 1) :=
    (Function.Embedding.nonempty_of_card_le (by simp; omega)).some
  have hG : ∀ b, subgroupInProof_3 D i (1000 * (x + 2) ^ 2 * (s + 1))
      fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × addSubgroupInProof x' w → F =>
        submoduleInProof_414 S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q) := by
    intro b
    refine ((subgroupGt_2 (a := fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × addSubgroupInProof x' w → F =>
        fun j => v (.inl (.inl j))) (θ := fun v q => v (.inl (.inr q))) (fun k => CompCondition.existsArithmeticAbelianHeights _) fun k => CompCondition.existsArithmeticAbelianHeights _).mul
      (subgroupGtMaskSubmodule (maskSubmodule := elimInl_11 e e') (s := (2 * x' + 3) * s) (a := fun v j => v (.inl (.inl j)))
        (B := fun v => Sum.elim (fun c => submoduleInProof_410 S c b (inrInProof_2 (e c) fun q => v (.inl (.inr q))) fun q => v (.inr q))
          fun h => submoduleInProof_398 S h b (inrInProof_2 e' fun q => v (.inl (.inr q))) fun q => v (.inr q))
        (fun k => CompCondition.existsArithmeticAbelianHeights _) fun m => ?_)).mono ?_ fun v => rfl
    · rcases m with c | t
      · exact subgroupGtSubmodule_3 (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × addSubgroupInProof x' w)
          S hs c b (fun k => CompCondition.existsArithmeticAbelianHeights (.inl (.inr (.inr (e c k.1), k.2)))) fun k => CompCondition.existsArithmeticAbelianHeights (.inr k)
      · exact subgroupGtSubmodule_4 (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × addSubgroupInProof x' w)
          S hs t b (fun k => CompCondition.existsArithmeticAbelianHeights (.inl (.inr (.inr (e' k.1), k.2)))) fun k => CompCondition.existsArithmeticAbelianHeights (.inr k)
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s + ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by
            gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * x * s), Nat.zero_le (x * s), Nat.zero_le (x * x)]
  refine ⟨fun b v => submoduleInProof_414 S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q),
    fun b => (hG b).1, fun b y => (hG b).2 y, ?_, ?_, ?_⟩
  · intro b a θ y h
    obtain ⟨hJImpl, m, hm⟩ := elimInlIdentity S e e' h
    replace hm : a = elimInl_11 e e' m := hm
    subst hm
    refine ⟨fun j k hj => hJImpl (j, k) (Or.inl hj), ?_⟩
    rcases m with c | t
    · simp [elimInl_11, elimEqZero_3]
    · simp [elimInl_11, elimEqOne]
  · intro y
    have hI : (∀ b k, y (b, false, k) = y (!b, true, k)) ↔ (addSubgroupInProof_44 y 0 = addSubgroupInProof_44 y 2 ∧ addSubgroupInProof_44 y 1 = addSubgroupInProof_44 y 3) := by
      constructor
      · intro h
        exact ⟨funext fun k => h false k, funext fun k => h true k⟩
      · rintro ⟨h0, h1⟩ (_ | _) k
        · exact congrFun h0 k
        · exact congrFun h1 k
    convert S.triImpl (addSubgroupInProof_44 y) using 1
    funext t
    refine (sumEqMaskSubmodule (f := fun a => adjoinEqTop (InlCondition_2 a t) * ∑ θ, ∏ b, submoduleInProof_414 S e e' b a θ fun q => y (b, q))
      (elimInlInjective e e') fun a ha => aEqElimInl S e e' (right_ne_zero_of_mul ha)).trans ?_
    simp only [submoduleEqElim_6]
    rw [Fintype.sum_sum_type]
    simp only [elimInl_11, Sum.elim_inl, Sum.elim_inr, elimIff_3]
    exact sumEqElim_2 t _ _
  · intro a
    by_cases ha : ∃ m, a = elimInl_11 e e' m
    · obtain ⟨m, rfl⟩ := ha
      rcases m with c | t
      · refine ((cutOutInWeightGtAddSubgroup_3 S.P c).congr fun y => submoduleEqElim_6 S e e' (.inl c) y).mono (le_of_eq ?_)
        rw [elimInlEqAdd]
        simp only [elimInl_11, Sum.elim_inl, elimEqZero_3]
        push_cast
        ring
      · refine ((cutOutInWeightGtAddSubgroup_2 (S.G t)).congr fun y => submoduleEqElim_6 S e e' (.inr t) y).mono ?_
        simp only [elimInl_11, Sum.elim_inr]
        rw [elimIdentity_10 _ e'.injective, elimEqOne]
        have h1 : (x' : ℝ) ≤ x := by exact_mod_cast hx
        have h2 := mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg (α := ℝ) w)
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        push_cast
        nlinarith
    · refine CutOutInWeightImpl.aevalIff.congr fun y => ?_
      by_contra hNeInProof
      exact ha (aEqElimInl S e e' hNeInProof)

end
end ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
