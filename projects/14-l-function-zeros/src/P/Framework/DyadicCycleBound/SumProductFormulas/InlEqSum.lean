module
public import P.Framework.DyadicCycleBound.SumProductFormulas.CutOutInWeight

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section
open W (F)

lemma pIff_3 (p : Prop) : (adjoinEqTop p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [adjoinEqTop, hp]

lemma existsTwoExistsUniqueOfExistsOf (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : addMonoidAlgebra, ∀ c, a c = adjoinEqTop (s = some c) := by
  simp only [indepInProof_5, Bool.forall_bool, ExistsUnique] at h ⊢
  generalize a false = x, a true = y at h ⊢
  revert x y
  decide

variable {V B : Type} [Fintype V]

lemma submoduleIdentity_104 (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → addMonoidAlgebra, (adjoinEqTop (CutOutInWeightCondition σ st) * adjoinEqTop (∀ v c, a v c = adjoinEqTop (st v = some c)) : submoduleInProof_3) =
      adjoinEqTop (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => existsTwoExistsUniqueOfExistsOf (a v) (h v)
  have key : ∀ st : V → addMonoidAlgebra, (∀ v c, a v c = adjoinEqTop (st v = some c)) ↔ st = s := fun st =>
    ⟨fun H => funext fun v => hu v _ (H v), by rintro rfl; exact hs⟩
  simp_rw [propextExactsEq (key _), mul_comm (adjoinEqTop (CutOutInWeightCondition σ _) : submoduleInProof_3), sumIdentity_4]
  refine propextExactsEq (forall_congr' fun c => ?_)
  simp_rw [hs, pIff_3]

lemma inlLeProd [Fintype B] (σ : ℕ) (g : V → addMonoidAlgebra → submoduleInProof_3) (g' : V → (Bool ⊕ B → F) → submoduleInProof_3)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, adjoinEqTop (∀ c, b (.inl c) = adjoinEqTop (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → addMonoidAlgebra, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, adjoinEqTop (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  calc ∑ st : V → addMonoidAlgebra, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ v, g v (st v)
      = ∑ st : V → addMonoidAlgebra, ∑ β : V → Bool ⊕ B → F,
          adjoinEqTop (CutOutInWeightCondition σ st) * adjoinEqTop (∀ v c, β v (.inl c) = adjoinEqTop (st v = some c)) * ∏ v, g' v (β v) := by
        refine sum_congr rfl fun st _ => ?_
        simp_rw [hg, Fintype.prod_sum, mul_sum, prod_mul_distrib, prodIdentity, mul_assoc]
    _ = ∑ β : V → Bool ⊕ B → F, (∑ st : V → addMonoidAlgebra,
          adjoinEqTop (CutOutInWeightCondition σ st) * adjoinEqTop (∀ v c, β v (.inl c) = adjoinEqTop (st v = some c))) * ∏ v, g' v (β v) := by
        rw [sum_comm]; simp_rw [sum_mul]
    _ = _ := by
        refine sum_congr rfl fun β _ => ?_
        by_cases hb : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
        · exact congrArg (· * _) (submoduleIdentity_104 σ (fun v c => β v (.inl c)) hb)
        · push Not at hb
          obtain ⟨v, h1, h2⟩ := hb
          rw [prod_eq_zero (mem_univ v) (hz v _ h1 h2), mul_zero, mul_zero]

lemma inlEqSum_3 {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → submoduleInProof_3) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  let e : (Q → R ⊕ U × C → F) ≃ (Q → R → F) × (Q × U → C → F) :=
    { toFun := fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b)))
      invFun := fun p q => Sum.elim (p.1 q) fun x => p.2 (q, x.1) x.2
      left_inv := fun ω => by funext q x; rcases x with r | ⟨u, c⟩ <;> rfl
      right_inv := fun p => rfl }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun ω => rfl

end
end ArithmeticProofFramework.DyadicCycleBound
