module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.RangeIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem zXConditionFam_8 (T : FamImpl B Z W V X) (y : V → P) (n m : ℕ) :
    ZXCondition (famInProof_8 (T.finrankEqSubmodule n) (T.finrankEqSubmodule m)) (Sum.elim y y) (T.finrankEqSubmodule (n + m)) y :=
  (zXConditionFam_3 _ _ y).trans <| ZXCondition.zXConditionY (Fin.appendEquiv n m) (Fin.appendEquiv n m)
    (g := fun a v => Fin.append (a v).1 (a v).2) (fun v a a' H => by simp only [H v rfl])
    fun z w x => by
      simp [FamImpl.kroneckerMapEqTrace, ArithmeticProofFramework.tensorKroneckerProduct, FamImpl.finrankEqSubmodule, Fin.prod_univ_add, Fin.appendEquiv]

theorem zXCondition_12 (T : FamImpl B Z W V X) (y : V → P) : ZXCondition T y (T.finrankEqSubmodule 1) y :=
  ZXCondition.zXConditionY (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w) (g := fun a v _ => a v)
    (fun v a a' H => by simp only [H v rfl]) fun z w x => by simp [FamImpl.finrankEqSubmodule]

theorem valueNeZero_8 {T : FamImpl B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.finrankEqSubmodule n ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := iffNeIffZeroApply.1 h0
  exact iffNeIffZeroApply.2 ⟨fun b _ => z b, fun b _ => w b, fun v _ => x v,
    by simpa [FamImpl.finrankEqSubmodule] using pow_ne_zero n hx⟩

variable {P₀ : Type} {F : TensorValuation P₀} (hG0Impl : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include hG0Impl hG

theorem inlLeS {J : Type} [Fintype J] (p₀ : P₀) {T : FamImpl B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → InrCondition y φ → isLeftInProof_2 y φ ((T.finrankEqSubmodule n).fderivEqMul u θ) ≠ 0 →
      F.val (labelledTensor (isLeftInProof_2 y φ ((T.finrankEqSubmodule n).fderivEqMul u θ)) (toLexIdentity p₀ y)) ≤ n * s) :
    ∃ ψ : FamNodeData (P₀ ⊕ J) B G, ψ.StrictDerivationCondition F id Sum.inl ∧ ψ.val T y ≤ s := by
  let 𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ) := Set.range fun n : ℕ =>
    (⟨_, _, _, _, T.finrankEqSubmodule n, y⟩, n * s)
  have hB : PosMatrixSubData F 𝒲 := by
    refine ⟨⟨_, ⟨0, rfl⟩, valueNeZero_8 h0 0, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨_, ⟨n + m, rfl⟩, zXConditionFam_8 T y n m, le_of_eq (by push_cast; ring)⟩
    · rintro _ ⟨n, rfl⟩ R hR hle
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : ZXCondition (T.finrankEqSubmodule 0) y (submoduleMemSubring B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          ZXCondition.zXConditionY (Equiv.ofUnique _ _) (fun _ => ()) (g := fun _ e => e.elim)
            (fun v => v.elim) fun _ _ _ => by simp [FamImpl.finrankEqSubmodule, submoduleMemSubring, FamImpl.famInProof_6]
        obtain ⟨u, θ, φ, -, -, hR'⟩ := polynomialDistinct_5 F p₀ (ZXCondition.trans hle h1) hR
        exact hR'.trans ((F.const _ _ fun u => u.elim).le.trans (by simp))
      · obtain ⟨u, θ, φ, hφ, hNeInProof, hR'⟩ := polynomialDistinct_5 F p₀ hle hR
        exact hR'.trans (h n u θ φ hn hφ hNeInProof)
  obtain ⟨ψ, hψ, hb⟩ := intermediateFieldEqAlgebraMap p₀ hG0Impl hG hB
  exact ⟨ψ, hψ, (valueNonnegLe ψ (zXCondition_12 T y)).trans (by simpa using hb _ ⟨1, rfl⟩ (valueNeZero_8 h0 1))⟩

omit hG0Impl hG in
theorem inlEqS (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    isLeftInProof_2 (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [isLeftInProof_2, Fintype.sum_eq_single x fun x' hx' => if_neg fun H => hx' (funext fun v => H v rfl),
    if_pos fun _ _ => rfl]
  simp

omit hG0Impl hG in
theorem zXConditionGtElim {M' : Type} [Fintype M] [Fintype M'] (T : FamImpl B Z W V X) (y : V → P)
    (node : A → B) (pos : A → P) (n m : ℕ) (ArithmeticActionDenCondition : B → Finset M) (finiteSet_9 : B → Finset M') :
    ZXCondition (famInProof_8 ((T.finrankEqSubmodule n).famSetoidMembership node ArithmeticActionDenCondition) ((T.finrankEqSubmodule m).famSetoidMembership node finiteSet_9))
      (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.finrankEqSubmodule (n + m)).famSetoidMembership node fun b => ArithmeticActionDenCondition b ×ˢ finiteSet_9 b) (Sum.elim y pos) := by
  refine (((nodeLab _ node ArithmeticActionDenCondition _).zXConditionFam.trans
    (nodeLab _ node finiteSet_9 _).zXConditionFam_2).trans
    (ZXCondition.zXConditionY (.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
      (g := fun x => linearIndependentIdentity (linearIndependentIdentity (fun v => x (.inl (.inl v))) fun v => x (.inr (.inl v)))
        (linearIndependentIdentity (fun a => x (.inl (.inr a))) fun a => x (.inr (.inr a)))) (fun p x x' H => ?_)
      fun z w x => ?_)).trans ((zXConditionFam_8 T y n m).zXConditionFam.trans
      ((((zXConditionFam_3 _ _ pos).trans (labGtPos node pos ArithmeticActionDenCondition finiteSet_9).2).zXConditionFam_2).trans
        (labNode _ node _ _)))
  · rcases p with (v | v) | (v | v)
    exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl,
      H (.inr (.inr v)) rfl]
  · simp only [famInProof_8, singleIdentity_2, inlIdentity_19, inrIdentity_9, Equiv.prodProdProdComm_apply]
    exact mul_mul_mul_comm ..

theorem nodeBound [Nonempty V] {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → P₀)
    (node : A → B) (pos : A → P₀) (s : ℝ) (r : B → ℝ)
    (h : ∀ n : ℕ, NodePolynomialCondition F (T.finrankEqSubmodule n) y node pos (n * s) r) :
    ∃ ψ : FamNodeData P₀ B G, ψ.StrictDerivationCondition F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  have hNeInProof : ∀ n (M : Type) [Fintype M] (ArithmeticActionDenCondition : B → Finset M), (∀ b, (ArithmeticActionDenCondition b).Nonempty) →
      (T.finrankEqSubmodule n).famSetoidMembership node ArithmeticActionDenCondition ≠ 0 := fun n M _ ArithmeticActionDenCondition hM =>
    (labNode _ _ _ (Sum.elim y pos)).lamNeZero
      (famNeZero (valueNeZero_8 h0 n) (labNeZero node hM))
  let 𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ Empty) B × ℝ) := {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M)
    (ArithmeticActionDenCondition : B → Finset M), (∀ b, (ArithmeticActionDenCondition b).Nonempty) ∧ w = (⟨_, _, _, _, (T.finrankEqSubmodule n).famSetoidMembership node ArithmeticActionDenCondition,
      Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)⟩, n * s + ∑ b, r b * Real.log (ArithmeticActionDenCondition b).card)}
  have hB : PosMatrixSubData F 𝒲 := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩,
      hNeInProof 0 Unit _ fun _ => univ_nonempty, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, ArithmeticActionDenCondition, hM, rfl⟩ _ ⟨m, M', _, finiteSet_9, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => ArithmeticActionDenCondition b ×ˢ finiteSet_9 b,
        fun b => (hM b).product (hM' b), rfl⟩, zXConditionGtElim T _ node _ n m ArithmeticActionDenCondition finiteSet_9, le_of_eq ?_⟩
      have hl : ∀ b, Real.log (ArithmeticActionDenCondition b ×ˢ finiteSet_9 b).card =
          Real.log (ArithmeticActionDenCondition b).card + Real.log (finiteSet_9 b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (by exact_mod_cast (hM b).card_pos.ne')
          (by exact_mod_cast (hM' b).card_pos.ne')]
      simp only [hl, mul_add, sum_add_distrib]
      push_cast
      ring
    · rintro _ ⟨n, M, _, ArithmeticActionDenCondition, hM, rfl⟩ R hR hle
      rw [← Sum.comp_elim] at hle
      obtain ⟨u, θ, φ, -, hne', hR'⟩ := polynomialDistinct_5 F p₀ hle hR
      rw [inlEqS] at hne' hR'
      exact hR'.trans (h n M ArithmeticActionDenCondition u θ hne')
  obtain ⟨ψ, hψ, hb⟩ := intermediateFieldEqAlgebraMap p₀ hG0Impl hG hB
  have key : ∀ (n : ℕ) (M : Type) [Fintype M] (ArithmeticActionDenCondition : B → Finset M), (∀ b, (ArithmeticActionDenCondition b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (lab node ArithmeticActionDenCondition) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (ArithmeticActionDenCondition b).card := by
    intro n M _ ArithmeticActionDenCondition hM
    have := hb _ ⟨n, M, inferInstance, ArithmeticActionDenCondition, hM, rfl⟩ (hNeInProof n M ArithmeticActionDenCondition hM)
    rwa [supportMonomialEqStep ψ (nodeLab _ _ _ _) (labNode _ _ _ _),
      famEqAdd ψ (valueNeZero_8 h0 n) (labNeZero node hM), pow ψ] at this
  refine ⟨ψ.comapSubmodule Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := key 1 Unit (fun _ => univ) fun _ => univ_nonempty
    simp at this
    exact (le_add_of_nonneg_right (valueNonneg_3 ψ _ _)).trans this
  · have hs : ∑ b', r b' * Real.log (univInProof_9 b b').card = r b * Real.log 2 := by
      rw [Fintype.sum_eq_single b fun b' hb' => by simp [univInProof_9, hb']]
      simp [univInProof_9]
    have := key 0 Bool (univInProof_9 b) fun b' => by by_cases hb : b' = b <;> simp [univInProof_9, hb]
    simp only [hs, Nat.cast_zero, zero_mul, zero_add] at this
    rw [FamNodeData.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (valueNonnegLe ψ (famGtPos node _ b)).trans this

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
