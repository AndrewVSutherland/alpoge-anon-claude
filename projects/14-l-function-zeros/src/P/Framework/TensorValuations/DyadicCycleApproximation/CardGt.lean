module

public import P.Framework.TensorValuations.DyadicCycleApproximation.SubLoc
public import P.Framework.TensorValuations.DyadicCycleApproximation.LoadPos

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks

variable {Y : Type} [Fintype Y] [DecidableEq Y]
theorem iffForallFinTwoForallBool {p : weierstrassCurveSubmodule → Prop} :
    (∀ l, p l) ↔ p (loadInProof_2 0) ∧ p (loadInProof_2 1) ∧ p (loadInProof_2 2) ∧ p (loadInProof_2 3) := by
  simp [Prod.forall, Fin.forall_fin_two, Bool.forall_bool, loadInProof_2] <;> tauto

private theorem prodEqCard {k : ℕ} (r : Fin k → Fin 4) (m : Fin 4 → ℕ)
    (hm : ∀ e, (univ.filter fun e' => r e' = e).card = m e) (e : Fin 4) :
    ∏ e' with r e' = e, Fintype.card Y ≤ Fintype.card (Fin (Fintype.card Y ^ m e)) := by
  simp [hm]

theorem univCard_5 :
    LogIdentityCondition loadInProof (equalityTensor (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  refine MaxCondition.trans ?_ (logIdentityGt_2 (en := loadInProof) (A := fun _ => Y)
    (Fin.castSucc : Fin 3 → Fin 4) (prodEqCard _ ![1, 1, 1, 0] (by decide)))
  refine MaxCondition.sub' (fun _ a _ => a) fun x => ?_
  unfold equalityTensor logIdentity
  congr 1
  refine propext ⟨fun h _ => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
  have hx : ∀ l, x l = x (loadInProof_2 0) :=
    iffForallFinTwoForallBool.2 ⟨rfl, (h 0).symm, (h 1).trans (h 2).symm, (h 2).symm⟩
  exact fun u _ v _ => (hx u).trans (hx v).symm

theorem cardGt_13 [Nonempty Y] {T : (weierstrassCurveSubmodule → Y) → ℚ} (hT : Integral T) :
    LogIdentityCondition loadInProof T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  refine MaxCondition.trans (MaxCondition.logIdentity_11 (en := fun e => loadInProof (![0, 1, 2, 2] e)) (A := fun _ => Y)
    loadInProof_2 (fun f x y => ![t fun l => cond l.2 (![y 2, y 3] l.1) (![x, y 0] l.1),
      if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] f)
    (fun f x y y' h => ?_) fun x => ?_)
    (logIdentityGt_2 (en := loadInProof) (A := fun _ => Y) ![0, 1, 2, 2]
      (prodEqCard _ ![1, 1, 2, 0] (by decide)))
  · fin_cases f
    · simp [h 0 false rfl, h 2 false rfl, h 3 false rfl]
    · simp [h 0 true rfl]
    · simp [h 1 false rfl]
    · simp [h 1 true rfl, h 2 true rfl, h 3 true rfl]
  rw [ht, Fintype.sum_eq_single ![x (loadInProof_2 1), x (loadInProof_2 2), x (loadInProof_2 2), x (loadInProof_2 3)]]
  · simp only [Fin.prod_univ_four]
    simp
    congr 1
    funext ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl
  · intro y hy
    rw [prod_eq_zero_iff]
    by_contra! h
    have h1 := h 1 (mem_univ _)
    have h2 := h 2 (mem_univ _)
    have h3 := h 3 (mem_univ _)
    simp at h1 h2 h3
    exact hy (funext fun i => by fin_cases i <;> simp [h1, h2, h3])

end GridTensorNetworks

end ArithmeticProofFramework
