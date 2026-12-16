module

public import Mathlib

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {EvalElimCondition Wo ordInProof_9 ordInProof_10 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (ordInProof_9 v)] [∀ v, Fintype (ordInProof_10 v)]

def OrdUpdateCondition (T : (∀ v, EvalElimCondition v × Wo v) → ℚ) (ord : V → ℕ) (h : ℝ) : Prop :=
  ∃ p : V → (∀ v, EvalElimCondition v × Wo v) → ℝ, (∀ v x, 0 ≤ p v x) ∧
    (∀ v x x', (x v).1 = (x' v).1 → (∀ u, ord u < ord v → x u = x' u) → p v x = p v x') ∧
    (∀ v x, ∑ a : EvalElimCondition v, p v (Function.update x v (a, (x v).2)) ≤ 1) ∧
    ∀ x, |(T x : ℝ)| ≤ Real.exp h * ∏ v, p v x

def ordInProof_3 (S : (∀ v, EvalElimCondition v × Wo v) → ℚ) (T : (∀ v, ordInProof_9 v × ordInProof_10 v) → ℚ)
    (x : ∀ v, (EvalElimCondition v × ordInProof_9 v) × (Wo v × ordInProof_10 v)) : ℚ :=
  S (fun v => ((x v).1.1, (x v).2.1)) * T fun v => ((x v).1.2, (x v).2.2)

def ordInProof (n : ℕ) (T : (∀ v, EvalElimCondition v × Wo v) → ℚ) (x : ∀ v, (Fin n → EvalElimCondition v) × (Fin n → Wo v)) : ℚ :=
  ∏ i, T fun v => ((x v).1 i, (x v).2 i)

namespace ProdSumUnusedSectionVarsTheory
set_option linter.unusedSectionVars false

private theorem updateIdentity_27 {X Y : V → Type} (g : ∀ v, X v → Y v) (x : ∀ v, X v) (v : V) (a : X v) :
    (fun w => g w (Function.update x v a w)) = Function.update (fun w => g w (x w)) v (g v a) := by
  exact funext fun w => Function.apply_update g x v a w

theorem ordInProof_7 {S : (∀ v, EvalElimCondition v × Wo v) → ℚ} {T : (∀ v, ordInProof_9 v × ordInProof_10 v) → ℚ} {ord : V → ℕ}
    {h h' : ℝ} (hS : OrdUpdateCondition S ord h) (hT : OrdUpdateCondition T ord h') : OrdUpdateCondition (ordInProof_3 S T) ord (h + h') := by
  obtain ⟨p, hp0, hpd, hps, hpT⟩ := hS
  obtain ⟨q, hq0Impl, hNatDegreeStrictBound, hqs, hLogLePow_13⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1)) * q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (hp0 _ _) (hq0Impl _ _), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact congrArg₂ (· * ·) (hpd v _ _ (h1 ▸ rfl) fun u hu => h2 u hu ▸ rfl)
      (hNatDegreeStrictBound v _ _ (h1 ▸ rfl) fun u hu => h2 u hu ▸ rfl)
  · refine le_of_eq_of_le ?_ (mul_le_one₀ (hps v fun w => ((x w).1.1, (x w).2.1))
      (sum_nonneg fun _ _ => hq0Impl _ _) (hqs v fun w => ((x w).1.2, (x w).2.2)))
    rw [Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg₂ (· * ·)
      (congrArg (p v) (updateIdentity_27 (fun _ y => (y.1.1, y.2.1)) x v _))
      (congrArg (q v) (updateIdentity_27 (fun _ y => (y.1.2, y.2.2)) x v _))
  · simp only [ordInProof_3, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (hpT _) (hLogLePow_13 _) (abs_nonneg _) ((abs_nonneg _).trans (hpT _))

theorem ordInProof_5 {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : OrdUpdateCondition T ord h)
    (n : ℕ) :
    OrdUpdateCondition (ordInProof n T) ord (n * h) := by
  obtain ⟨p, hp0, hpd, hps, hpT⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i),
    fun v x => prod_nonneg fun i _ => hp0 _ _, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact prod_congr rfl fun i _ => hpd v _ _ (h1 ▸ rfl) fun u hu => h2 u hu ▸ rfl
  · refine le_of_eq_of_le ?_ (prod_le_one₀ (s := univ) (fun i _ => sum_nonneg fun _ _ => hp0 _ _)
      fun i _ => hps v fun w => ((x w).1 i, (x w).2 i))
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun a _ => prod_congr rfl fun i _ => congrArg (p v)
      (updateIdentity_27 (fun _ y => (y.1 i, y.2 i)) x v _)
  · simp only [ordInProof, Rat.cast_prod, abs_prod, Real.exp_nat_mul]
    rw [prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hpT _

section jump_iterate_vojtaConst_le_ack
variable (T : (∀ v, EvalElimCondition v × Wo v) → ℚ) (ord : V → ℕ)

open Classical in
private def eNNRealLeMetric (k : ℕ) (x : ∀ v, EvalElimCondition v × Wo v) : ℝ :=
  ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x' : ℝ)|

private theorem ordNonneg (k : ℕ) (x : ∀ v, EvalElimCondition v × Wo v) : 0 ≤ eNNRealLeMetric T ord k x := by
  exact sum_nonneg fun _ _ => abs_nonneg _

private theorem ordIdentity {k k' : ℕ} {x y : ∀ v, EvalElimCondition v × Wo v} (hk : ∀ u, ord u < k ↔ ord u < k')
    (h : ∀ u, ord u < k → x u = y u) : eNNRealLeMetric T ord k x = eNNRealLeMetric T ord k' y := by
  unfold eNNRealLeMetric; congr 1; ext x'
  simp only [mem_filter, mem_univ, true_and, ← hk]
  exact forall_congr' fun u => imp_congr_right fun hu => by rw [h u hu]

private theorem ordBound_4 (k : ℕ) (x : ∀ v, EvalElimCondition v × Wo v) :
    eNNRealLeMetric T ord (k + 1) x ≤ eNNRealLeMetric T ord k x := by
  unfold eNNRealLeMetric
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  exact fun u hu => hx' u (by omega)

private theorem ordBound_2 (v : V) (x : ∀ v, EvalElimCondition v × Wo v) :
    ∑ a : EvalElimCondition v, eNNRealLeMetric T ord (ord v + 1) (Function.update x v (a, (x v).2)) ≤
      eNNRealLeMetric T ord (ord v) x := by
  classical
  unfold eNNRealLeMetric
  conv_rhs => rw [← sum_fiberwise _ fun x' : ∀ v, EvalElimCondition v × Wo v => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_)
    fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  refine ⟨fun u hu => ?_, by simp [hx' v (by omega)]⟩
  rw [hx' u (by omega), Function.update_of_ne (by rintro rfl; omega)]

private theorem ordBound_3 (k : ℕ) (x : ∀ v, EvalElimCondition v × Wo v) : |(T x : ℝ)| ≤ eNNRealLeMetric T ord k x := by
  exact single_le_sum (f := fun x' => |(T x' : ℝ)|) (fun _ _ => abs_nonneg _) (by simp)

variable {T ord}

theorem ordInProof_2 (hordImpl : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (EvalElimCondition t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : OrdUpdateCondition T ord h := by
  have hUIdentity_3 : ∀ u, ord u < ord t + 1 → u = t := fun u hu => by
    by_contra hNeInProof; have := ht u hNeInProof; omega
  refine ⟨fun v x => if v = t then 1 else eNNRealLeMetric T ord (ord v + 1) x / eNNRealLeMetric T ord (ord v) x,
    fun v x => ?_, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs
    exacts [zero_le_one, div_nonneg (ordNonneg T ord _ x) (ordNonneg T ord _ x)]
  · dsimp only
    split_ifs with hvImpl
    · rfl
    rw [ordIdentity T ord (fun _ => Iff.rfl) fun u hu => ?_, ordIdentity T ord (fun _ => Iff.rfl) h2]
    rcases eq_or_ne u v with rfl | huv
    exacts [Prod.ext h1 (@Subsingleton.elim _ (hW u hvImpl) _ _),
      h2 u (by have := hordImpl.ne huv; omega)]
  · by_cases hvImpl : v = t
    · subst hvImpl
      simpa using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have hd (a : EvalElimCondition v) : eNNRealLeMetric T ord (ord v) (Function.update x v (a, (x v).2)) =
        eNNRealLeMetric T ord (ord v) x := ordIdentity T ord (fun _ => Iff.rfl) fun u hu =>
      Function.update_of_ne (by rintro rfl; omega) _ _
    simp only [if_neg hvImpl, hd, ← sum_div]
    exact div_le_one_of_le₀ (ordBound_2 T ord v x) (ordNonneg T ord _ x)
  · have key : ∀ k, ord t + 1 ≤ k → eNNRealLeMetric T ord k x ≤ Real.exp h *
        ∏ v with ord v < k,
          if v = t then 1 else eNNRealLeMetric T ord (ord v + 1) x / eNNRealLeMetric T ord (ord v) x := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        rw [eq_singleton_iff_unique_mem.2 ⟨by simp, fun u hu => hUIdentity_3 u (mem_filter.1 hu).2⟩,
          prod_singleton, if_pos rfl, mul_one]
        refine le_trans (le_of_eq ?_) (hh (x t))
        unfold eNNRealLeMetric; congr 1; ext x'
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun g => g t (by omega), fun g u hu => by obtain rfl := hUIdentity_3 u hu; exact g⟩
      | succ k hk ih =>
        by_cases hvImpl : ∃ v, ord v = k
        · obtain ⟨v, rfl⟩ := hvImpl
          have hvt : v ≠ t := by rintro rfl; omega
          have hf : univ.filter (ord · < ord v + 1) = insert v (univ.filter (ord · < ord v)) := by
            ext u
            simp only [mem_filter, mem_univ, true_and, mem_insert, Nat.lt_succ_iff_lt_or_eq,
              hordImpl.eq_iff]
            exact or_comm
          rw [hf, prod_insert (by simp), if_neg hvt, mul_left_comm]
          exact le_of_eq_of_le (div_mul_cancel_of_imp fun h0 => le_antisymm
            (h0 ▸ ordBound_4 T ord _ x) (ordNonneg T ord _ x)).symm
            (mul_le_mul_of_nonneg_left ih
              (div_nonneg (ordNonneg T ord _ x) (ordNonneg T ord _ x)))
        · push_neg at hvImpl
          have hk' : ∀ u, ord u < k + 1 ↔ ord u < k :=
            fun u => by have := hvImpl u; omega
          rw [ordIdentity T ord hk' fun _ _ => rfl, filter_congr fun u _ => hk' u]
          exact ih
    have hK := key (univ.sup ord + 1) (by have := le_sup (f := ord) (mem_univ t); omega)
    rw [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (le_sup (mem_univ v))] at hK
    exact (ordBound_3 T ord _ x).trans hK

end jump_iterate_vojtaConst_le_ack
end ProdSumUnusedSectionVarsTheory
end ArithmeticProofFramework.FlatRealization
