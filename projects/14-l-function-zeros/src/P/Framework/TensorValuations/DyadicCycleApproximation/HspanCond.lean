module

public import P.Framework.TensorValuations.DyadicCycleApproximation.MemConst
import P.Framework.TensorValuations.DyadicCycleApproximation.PowIffAdd
import P.Framework.TensorValuations.DyadicCycleApproximation.ToFunEn
import P.Framework.TensorValuations.DyadicCycleApproximation.Filter

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace ForAllDataTranscendentalCondition
open DyadicCycleBound

private theorem expLePow_9 {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, ← one_div, one_div_le_one_div (by positivity) (by positivity),
    show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
  {en : P → Bool → V}

open UnusedVariablesUnusedSectionVarsTheory in
private theorem cardInProof_71
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (hJImpl : J ≤ 2 ^ n)
    (h : SignTypeCardCondition (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J
      (tensorPower n (filterInProof_3 π (Fin (2 ^ β)))) (tensorPower n (edgeInProof en (Fin (2 ^ l))))) :
    MvPolynomialHouseExpHouseData (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
      (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (SignTypeCondition en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, hh, Z, hA⟩ := h
  haveI : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let e : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : ∀ _ : V, Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) :=
    fun _ w i => (e w.1 i, e w.2 i)
  choose t ht ht' using fun j => existsSumOfInjective (en := en) (A j) r
  have key : ∀ x, tensorPower n (filterInProof_3 π (Fin (2 ^ β))) (fun v => r v (x v)) = filterInProof_3 π _ x :=
    fun x => filterIdentity_9 π e x
  have hbdImpl : ∀ x j, |t j x| ≤ 2 ^ (l * n * Fintype.card P) := fun x j => by
    simpa [Fintype.card_fun, ← pow_mul] using (ht j).eqOrNeAbsZero x
  have hgood : ∀ j, SignTypeCondition en (fun _ => l * n) (t j) := fun j =>
    powIff_5.2 ((ht j).equivOfCardEqSumEquiv (by simp only [Fintype.card_fin, Fintype.card_fun]; ring))
  rw [show (C + C' + (l * Fintype.card P + 3)) * n
    = (C + (l * Fintype.card P + 3)) * n + C' * n by ring]
  refine MvPolynomialHouseExpHouseData.accInProof (ValuationCondition := SignTypeCondition en fun _ => l * n) (fun t s ht => ?_)
    (valuationConditionAcc (b := l * n * Fintype.card P + n)
      (powIff_5.2 edgeInProof_2) (by positivity) t
      hgood
      hh (fun x => Z fun v => r v (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) hJImpl
      fun x => ?_)
  · simpa [add_one_mul] using UnusedVariablesUnusedSectionVarsTheory.sumGt_15 hc le_rfl t s ht
  · split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |t j x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (l * n * Fintype.card P) :=
          sum_le_sum fun j _ => hbdImpl x j
      _ ≤ 2 ^ n * 2 ^ (l * n * Fintype.card P) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJImpl) (by positivity)
      _ = _ := by ring
  · have hx := hA fun v => r v (x v)
    rw [key] at hx
    simp only [ht', filterInProof_3] at hx
    split_ifs at hx ⊢ <;> simpa using hx

open UnusedVariablesUnusedSectionVarsTheory in
private theorem powBoundInProof_722
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l : ℕ}
    (h : MemExpCondition memConst (filterInProof_3 π (Fin (2 ^ β))) (edgeInProof en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      MvPolynomialHouseExpHouseData (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (SignTypeCondition en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n)
        (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, H⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have hn0Impl : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hK : (1 : ℝ) ≤ 2 * ((C : ℝ) + C') := by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have : (0 : ℝ) ≤ C' := by positivity
    linarith
  have hfnImpl : f (2 * ((C : ℝ) + C')) ≤ n := by
    have h1 := Nat.le_ceil c
    have h2 : (((8 * ⌈c⌉₊ + 1) * (C + C') ^ 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (0 : ℝ) ≤ ((C : ℝ) + C') ^ 3 := by positivity
    push_cast at h2
    nlinarith [hf _ hK, mul_le_mul_of_nonneg_right h1 h3]
  obtain ⟨J, hJImpl, A, hh, Z, hA⟩ := H _ hK n hfnImpl (1 / 2 ^ (C' * n))
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at hJImpl
  refine cardInProof_71 hc π hC' hn0Impl (by exact_mod_cast hJImpl) ⟨A, hh, Z, fun x => (hA x).trans ?_⟩
  calc _ = Real.exp (-(2 * (((C + C') * n : ℕ) : ℝ))) := by congr 1; push_cast; ring
    _ ≤ _ := expLePow_9 (by positivity)
    _ = _ := by rw [show (C + C') * n + 1 = C' * n + C * n + 1 by ring]

end

theorem hspanCond (h : ¬ MaxCondition_2 memConst) : SubmoduleSpanCondition_8 := by
  refine ⟨5, fun ν k₀ => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * ν + k₀ + 1 := ⟨_, rfl⟩
  obtain ⟨g, hspanImpl, hg⟩ := UnusedVariablesUnusedSectionVarsTheory.powIffAdd a
  have hD : 0 < 4 ^ a := by positivity
  haveI : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → NumberFieldLamCondition) × Fin (4 ^ a) → Bool → Fin (a * a) → NumberFieldLamCondition :=
    fun p c => cond c (p.1 + g p.2) p.1
  choose n₀ hn₀ using fun π => powBoundInProof_722 (en := en)
    (fun S hS => UnusedVariablesUnusedSectionVarsTheory.notTrueFilterFalse hD hg S fun u p => hS (u, p)) π
    (UnusedVariablesUnusedSectionVarsTheory.filterInProof_22 h en (fun S _ => hg S) π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, hspanImpl, le_rfl, univ.sup n₀,
    4 * Fintype.card ((Fin (a * a) → NumberFieldLamCondition) × Fin (4 ^ a)) + 3, fun C C' n hC hC' hn π =>
      hn₀ π C C' n hC hC' ((Nat.mul_le_mul_right _ (le_sup (mem_univ π))).trans hn)⟩
  rw [← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end ForAllDataTranscendentalCondition

end ArithmeticProofFramework
