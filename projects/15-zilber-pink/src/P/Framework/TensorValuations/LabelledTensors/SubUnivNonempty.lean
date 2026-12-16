module

public import P.Framework.TensorValuations.LabelledTensors.RecGt
import P.Framework.TensorValuations.LabelledTensors.ZeroLocusNeEval

@[expose] public section

open Finset

namespace ArithmeticProofFramework.L2Point

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : TensorValuation P)

noncomputable def subInProof_111 (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem univIdentity_35 (y : V → P) : subInProof_111 F y univ = F.g y :=
  F.leAntisymmLogEq (Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩)

def subInProof_61 (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem sumEqSingleIteEqLeftGt {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ)
    {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : subInProof_61 S T z = T m fun v => (z v).1 := by
  obtain ⟨u₀, minimalPeriodInProof⟩ := hS
  have e : ∀ m', (∀ u ∈ S, (z u).2 = m') ↔ m = m' := fun m' =>
    ⟨fun h' => (h u₀ minimalPeriodInProof).symm.trans (h' u₀ minimalPeriodInProof), fun e u hu => e ▸ h u hu⟩
  simp [subInProof_61, e]

theorem valueEqZero_473 {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V}
    (hu : u ∈ S) (hvImpl : v ∈ S) (h : (z u).2 ≠ (z v).2) : subInProof_61 S T z = 0 :=
  sum_eq_zero fun _ _ => if_neg fun h' => h ((h' u hu).trans (h' v hvImpl).symm)

theorem polynomialBound_46 (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (q : V) :
    F.val (labelledTensor (subInProof_61 (insert q S) T) y) ≤
      F.val (labelledTensor (subInProof_61 S T) y) +
        (subInProof_111 F y (insert q S) - subInProof_111 F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ x, subInProof_61 S T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 :=
    fun x hx u hu v hvImpl => by_contra fun h => hx (valueEqZero_473 T hu hvImpl h)
  refine le_trans ?_ (F.polynomialBound (subInProof_61 S T) y S hS (fun _ a => a.2) hc q)
  refine F.finrankBound (IsRationalTensorRestriction.sub' (fun _ a => (a, a.2)) fun x => ?_) y
  dsimp only
  split_ifs with hq
  · unfold subInProof_61
    refine sum_congr rfl fun m _ => if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu),
      fun h u hu => ?_⟩ rfl rfl
    obtain rfl | hu := mem_insert.1 hu
    · obtain ⟨u₀, h₀⟩ := hS
      exact (hq u₀ h₀).symm.trans (h u₀ h₀)
    · exact h u hu
  · exact sum_eq_zero fun _ _ => if_neg fun h => hq fun u hu =>
      (h u (mem_insert_of_mem hu)).trans (h q (mem_insert_self q S)).symm

theorem polynomialBound_29 (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (B : Finset V) :
    F.val (labelledTensor (subInProof_61 (B ∪ S) T) y) ≤
      F.val (labelledTensor (subInProof_61 S T) y) +
        (subInProof_111 F y (B ∪ S) - subInProof_111 F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    rw [insert_union]
    have := polynomialBound_46 F T y (S := B ∪ S) (hS.mono subset_union_right) q
    linarith

theorem equivPerm_31 [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    IsRationalTensorRestriction (tensorKroneckerProduct (equalityTensor (A := Equiv.Perm M) univ) (integralInProof (X := fun _ : M => X) T))
      (integralInProof (X := fun (_ : M) v => X v × M) fun _ => subInProof_61 univ T) := by
  refine IsRationalTensorRestriction.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  dsimp only [tensorKroneckerProduct, integralInProof, equalityTensor]
  split_ifs with h
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [one_mul, ← Equiv.prod_comp (z v₀).1 fun m => T m fun v => (z v).2 m]
    refine prod_congr rfl fun i _ => ?_
    rw [sumEqSingleIteEqLeftGt univ_nonempty T (z := fun v => ((z v).2 ((z v).1 i), (z v).1 i))
      (m := (z v₀).1 i) fun u _ => by rw [h u (mem_univ _) v₀ (mem_univ _)]]
    exact congrArg _ (funext fun v => by dsimp only; rw [h v (mem_univ _) v₀ (mem_univ _)])
  · push_neg at h
    obtain ⟨u, -, v, -, huv⟩ := h
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 huv
    rw [zero_mul]
    refine Eq.symm (prod_eq_zero (mem_univ i) (valueEqZero_473 T (mem_univ u) (mem_univ v) ?_))
    exact hi

theorem logBound_228 (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h := Real.log_le_log (div_pos hp hf) (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg N) N)
  rw [Real.log_div hp.ne' hf.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem logLePolynomial_5 [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (labelledTensor (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (labelledTensor (subInProof_61 univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (hT m)
  have hs : subInProof_61 univ T ≠ 0 := fun h0 => hx (by
    simpa [h0] using (sumEqSingleIteEqLeftGt univ_nonempty T (z := fun v => (x v, m)) fun _ _ => rfl).symm)
  have key := F.finrankBound (equivPerm_31 T) y
  rw [F.mul _ _ y (neIffArbitrary _) (integralNeZero hT), F.logCard_2, F.integralInProof _ hT,
    F.integralInProof _ fun _ => hs, Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul,
    show (F.g fun v : (univ : Finset V) => y v) = F.g y from univIdentity_35 F y] at key
  have hsum : (Fintype.card M : ℝ) * s ≤ ∑ m, F.val (labelledTensor (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (labelledTensor (T m) y)) s fun m _ => (h m).2
  have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hM
  linarith [mul_le_mul_of_nonneg_left (logBound_228 (Fintype.card M)) (F.valueNonneg_17 y)]

theorem integralGt [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    IsRationalTensorRestriction (subInProof_61 univ fun w : Fin n → M => integralInProof (X := fun _ : Fin n => X) fun i => T (w i))
      (tensorPower n (subInProof_61 univ T)) := by
  refine IsRationalTensorRestriction.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z v₀).2
  · rw [sumEqSingleIteEqLeftGt univ_nonempty _ fun u _ => h u]
    dsimp only [integralInProof, tensorPower]
    exact prod_congr rfl fun i _ =>
      (sumEqSingleIteEqLeftGt univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) (m := (z v₀).2 i)
        fun u _ => congrFun (h u) i).symm
  · push_neg at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [valueEqZero_473 _ (mem_univ u) (mem_univ v₀) hu]
    dsimp only [tensorPower]
    refine Eq.symm (prod_eq_zero (mem_univ i) (valueEqZero_473 T (mem_univ u) (mem_univ v₀) ?_))
    exact hi

theorem logLePolynomial_6 [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (labelledTensor (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (labelledTensor (subInProof_61 univ T) y) := by
  refine ProdIteEqNatDegreeProdLeTheory.aLeB_2 (c := F.g y) fun n => ?_
  have hw : ∀ w : Fin n → M, integralInProof (X := fun _ : Fin n => X) (fun i => T (w i)) ≠ 0 ∧
      n * s ≤ F.val (labelledTensor (integralInProof (X := fun _ : Fin n => X) fun i => T (w i)) y) := fun w => by
    refine ⟨integralNeZero fun i => (h (w i)).1, ?_⟩
    rw [F.integralInProof _ fun i => (h (w i)).1]
    simpa using card_nsmul_le_sum univ (fun i => F.val (labelledTensor (T (w i)) y)) s fun i _ => (h (w i)).2
  have h1 := logLePolynomial_5 F _ y hw
  have h2 := F.finrankBound (integralGt T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem logLePolynomial_2 [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V}
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (labelledTensor (T m) y)) :
    s + subInProof_111 F y S * Real.log (Fintype.card M) ≤ F.val (labelledTensor (subInProof_61 S T) y) := by
  haveI : Nonempty V := ⟨hS.choose⟩
  have h1 := polynomialBound_29 F T y hS univ
  rw [union_eq_left.2 (subset_univ S), univIdentity_35] at h1
  linarith [logLePolynomial_6 F T y h]

end ArithmeticProofFramework.L2Point
