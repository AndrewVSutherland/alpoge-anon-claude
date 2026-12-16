module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.DetEqUniv
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.SumLeCard

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory
set_option linter.unusedSectionVars false
variable {V A : Type} {Z W : V → Type} [Fintype V] [DecidableEq V] [Fintype A]
  [∀ v, Fintype (Z v)] [∀ v, Fintype (W v)] {m : ℕ}

private def existsLogCard (ord : V → ℕ) (q : V → Fin m) : ℕ := ∑ w, q w * ord w

private theorem ordIdentity_2 (ord : V → ℕ) (q : V → Fin m) (v : V) :
    ∑ w, castSuccSucc q v w * ord w + ord v = existsLogCard ord q + ∑ w, ord w := by
  have e (w : V) : (castSuccSucc q v w : ℕ) * ord w + (if w = v then ord w else 0) =
      q w * ord w + ord w := by
    by_cases h : w = v <;> simp [castSuccSucc, h] <;> ring
  simpa [existsLogCard, sum_add_distrib] using sum_congr rfl fun w (_ : w ∈ univ) => e w

private theorem ordStrictBound {ord : V → ℕ} {q q' : V → Fin m} {u v : V}
    (h : castSuccSucc q' u = castSuccSucc q v) (huv : ord u < ord v) : existsLogCard ord q' < existsLogCard ord q := by
  have h1 := ordIdentity_2 ord q' u
  have h2 := ordIdentity_2 ord q v
  rw [h] at h1
  omega

private theorem prodCommUnivLe {f : (V → Fin (m + 1)) → V → ℝ} (h0 : ∀ t v, 0 ≤ f t v)
    (h1 : ∀ t v, f t v ≤ 1) :
    ∏ t, ∏ v, f t v ≤ ∏ q : V → Fin m, ∏ v, f (castSuccSucc q v) v := by
  refine prod_comm.trans_le ((prod_le_prod₀ (fun v _ => prod_nonneg fun t _ => h0 t v)
    fun v _ => ?_).trans_eq prod_comm)
  rw [← prod_image (f := fun t => f t v) (injectiveInProof_42 v).injOn]
  exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun t _ => h0 t v) fun t _ _ => h1 t v

theorem expCard {G : (∀ v, Z v × W v) → ℚ} {ord : V → ℕ} {h c : ℝ}
    (hG : OrdUpdateCondition G ord h) (hc : 0 ≤ c)
    (r : (V → Fin m) → A → ∀ v, Z v × W v) {θ : (V → Fin m) → A → ℚ}
    (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
    (hr : ∀ q (f : ∀ v, Z v → ℝ), ∑ a, ∏ v, f v (r q a v).1 = c * ∏ v, ∑ b, f v b)
    (x) :
    |(detEqUniv r θ (fun _ => G) x : ℝ)| ≤
      Real.exp h ^ (m + 1) ^ Fintype.card V * c ^ m ^ Fintype.card V := by
  obtain ⟨p, hp0, hpd, hps, resInProof_17⟩ := hG
  have hp1 (v : V) (y) : p v y ≤ 1 := (hps v y).trans' (by
    simpa using single_le_sum (fun a _ => hp0 v (Function.update y v (a, (y v).2)))
      (mem_univ (y v).1))
  have hb := sumLeCard_9 (existsLogCard ord) (fun q z => ∏ v, p v (diteEqRight r z x (castSuccSucc q v))) hc
    (fun _ _ => prod_nonneg fun _ _ => hp0 _ _)
    (fun q q' z a hNeInProof hle => prod_congr rfl fun v _ => hpd v _ _
      (by rw [updateIdentity_8 r z x a fun e => hNeInProof (injectiveInProof_42 v e)])
      fun u hu => updateIdentity_8 r z x a fun e => absurd (ordStrictBound e hu) (not_lt.2 hle))
    fun q z => by
      let F (v : V) (b : Z v) := p v (Function.update (diteEqRight r z x (castSuccSucc q v)) v
        (b, (diteEqRight r z x (castSuccSucc q v) v).2))
      have e (a : A) (v : V) :
          p v (diteEqRight r (Function.update z q a) x (castSuccSucc q v)) = F v (r q a v).1 := by
        refine hpd v _ _ (by simp [F, diteEqLeftEq]) fun u hu => ?_
        have huv := ne_of_apply_ne ord hu.ne
        rw [Function.update_of_ne huv]
        exact updateIdentity_8 r z x a fun e => by
          simpa [castSuccSucc, huv, Fin.ext_iff] using congrFun e u
      rw [sum_congr rfl fun a _ => prod_congr rfl fun v _ => e a v, hr q F]
      exact mul_le_of_le_one_right hc (prod_le_one₀ (fun v _ => sum_nonneg fun b _ => hp0 _ _)
        fun v _ => hps v _)
  rw [Fintype.card_fun, Fintype.card_fin] at hb
  calc _ ≤ _ := castSumAbsSumLeSumAbs r hθ _ x
    _ ≤ ∑ z, Real.exp h ^ (m + 1) ^ Fintype.card V *
        ∏ q, ∏ v, p v (diteEqRight r z x (castSuccSucc q v)) :=
      sum_le_sum fun z _ => (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ => resInProof_17 _).trans (by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (prodCommUnivLe (f := fun t v => p v (diteEqRight r z x t))
          (fun _ _ => hp0 _ _) fun _ _ => hp1 _ _) (by positivity))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem sumEquivGt {R ν : ℕ} (f : ∀ v, (Fin ν → Z v) → ℝ) :
    ∑ a : Fin ν → (∀ v, Z v) × Fin R, ∏ v, f v (fun i => (a i).1 v) =
      (R : ℝ) ^ ν * ∏ v, ∑ b, f v b := by
  calc _ = ∑ p : (Fin ν → ∀ v, Z v) × (Fin ν → Fin R), ∏ v, f v fun i => p.1 i v :=
        Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ => rfl
    _ = (R : ℝ) ^ ν * ∑ b : Fin ν → ∀ v, Z v, ∏ v, f v fun i => b i v := by
        simp [Fintype.sum_prod_type, mul_sum, Fintype.card_fun]
    _ = _ := by
        rw [Fintype.prod_sum]
        exact congrArg _ (Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl)

end ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory
