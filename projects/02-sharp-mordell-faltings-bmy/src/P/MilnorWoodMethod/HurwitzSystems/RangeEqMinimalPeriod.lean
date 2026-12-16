import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData
import P.MilnorWoodMethod.HurwitzSystems.MulNeOne

open Function

namespace Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.RelOfPairwiseConsIsChainTheory
open Arithmetic.MilnorWood.TranspositionSystems Arithmetic.MilnorWood.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem sublistInProof (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (cardEqPos ε v l).2.Sublist l
  | _, [] => by simp [cardEqPos]
  | v, i :: l => by
    by_cases h : v ∈ ε i
    · simp only [cardEqPos, h, ↓reduceIte]
      exact (sublistInProof ε _ l).cons_cons i
    · simp only [cardEqPos, h, ↓reduceIte]
      exact (sublistInProof ε v l).cons i

private theorem kIdentity_2 (hN : MvPolynomialHouseExpHouseData) (k : List (Fin d)) (hk : KillingFormToSubmoduleCondition k) : existsNumberFieldFinrank (matrixNeNatAbs k) = k := by
  obtain ⟨l, _, hu⟩ := hN d (matrixNeNatAbs k)
  have hs : KillingFormToSubmoduleCondition (existsNumberFieldFinrank (matrixNeNatAbs k)) ∧ matrixNeNatAbs (existsNumberFieldFinrank (matrixNeNatAbs k)) = matrixNeNatAbs k :=
    Classical.epsilon_spec (p := fun l => KillingFormToSubmoduleCondition l ∧ matrixNeNatAbs l = matrixNeNatAbs k) ⟨k, hk, rfl⟩
  exact (hu _ hs).trans (hu k ⟨hk, rfl⟩).symm

private theorem subIdentity_248 : ∀ k : List (Fin d), k.Pairwise (· < ·) → k ≠ [] → toFunInvFun k = k.length - 1
  | [], _, h => (h rfl).elim
  | [a], _, _ => by simp [toFunInvFun]
  | a :: b :: l, hk, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hk (by simp)
    have ih := subIdentity_248 (b :: l) hk.of_cons (by simp)
    have hlt : (a : ℕ) < b := hab
    rw [toFunInvFun, ih]
    simp only [polynomialIdentity_2, List.length_cons]
    rw [Int.sign_eq_one_of_pos (by omega)]
    push_cast
    ring

private theorem pass [Fintype V] (hN : MvPolynomialHouseExpHouseData) (hB : AnalyticOnNhdSubfieldCondition) (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V)
    (S : Finset (Fin (d + 2))) (w : V) : ∃ k : List (Fin (d + 2)), endInProof_2 ε w (cardLeAdd S) = matrixNeNatAbs k ∧
      existsNumberFieldFinrank (endInProof_2 ε w (cardLeAdd S)) = k ∧ (k ≠ [] → epsilonInProof (endInProof_2 ε w (cardLeAdd S)) = k.length - 1) := by
  set hLNonneg := (List.finRange (d + 2)).filter (· ∈ S)
  have hc : cardLeAdd S = matrixNeNatAbs hLNonneg := rfl
  refine ⟨(cardEqPos ε w hLNonneg).2, ?_⟩
  have hdel : endInProof_2 ε w (cardLeAdd S) = matrixNeNatAbs (cardEqPos ε w hLNonneg).2 := by rw [hc]; exact ((hW d V ε w).1 hLNonneg).2
  have hAevalEqPow : ((cardEqPos ε w hLNonneg).2).Pairwise (· < ·) :=
    (((List.pairwise_lt_finRange (d + 2)).filter _)).sublist (sublistInProof ε w hLNonneg)
  have hred : KillingFormToSubmoduleCondition (cardEqPos ε w hLNonneg).2 := hAevalEqPow.isChain.imp (fun _ _ h => ne_of_lt h)
  refine ⟨hdel, by rw [hdel, kIdentity_2 hN _ hred], fun hNeInProof => ?_⟩
  rw [hdel, (hB (d + 2)).1 _ hred, subIdentity_248 _ hAevalEqPow hNeInProof]

theorem rangeEqMinimalPeriod (hN : MvPolynomialHouseExpHouseData) (hB : AnalyticOnNhdSubfieldCondition) (hW : ForAllDataGenCondition) (hC : ForAllDataIccCondition)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (hvImpl : ClosedImpl ε S v) :
    ∑ j ∈ Finset.range (minimalPeriod (fun w => subalgebraMatrixInl ε w (cardLeAdd S)) v),
        ((existsNumberFieldFinrank (endInProof_2 ε ((fun w => subalgebraMatrixInl ε w (cardLeAdd S))^[j] v) (cardLeAdd S))).length : ℤ) =
      2 * (minimalPeriod (fun w => subalgebraMatrixInl ε w (cardLeAdd S)) v : ℤ) - 2 := by
  classical
  set c := cardLeAdd S with hc
  set f : V → V := fun w => subalgebraMatrixInl ε w c with hf
  have W := hW d V ε
  have hpowImpl : ∀ j v, subalgebraMatrixInl ε v (c ^ j) = f^[j] v := by
    intro j
    induction j with
    | zero => intro v; simp [(W v).2.1]
    | succ j ih =>
      intro v
      rw [pow_succ, (((W v).2.2.2.2 _).1 c).1, ih, iterate_succ_apply']
  set len : V → ℤ := fun w => ((existsNumberFieldFinrank (endInProof_2 ε w c)).length : ℤ) with hlen
  change ∑ j ∈ Finset.range (minimalPeriod f v), len (f^[j] v) = 2 * (minimalPeriod f v : ℤ) - 2
  have hm := Nat.find_spec hvImpl
  set m := Nat.find hvImpl with hMEqAdd
  have hminImpl : ∀ j, 0 < j → j < m → endInProof_2 ε v (c ^ j) ≠ 1 := fun j hj hjm h =>
    Nat.find_min hvImpl hjm ⟨hj, h⟩
  have hsum : ∑ j ∈ Finset.range m, len (f^[j] v) = 2 * (m : ℤ) - 2 := by
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rcases n with _ | n
    ·
      have h1 : endInProof_2 ε v c = 1 := by simpa [hn] using hm.2
      obtain ⟨k, hk, hnfImpl, -⟩ := pass hN hB hW ε S v
      have hk0Impl : k = [] := by
        rw [← hnfImpl, h1, show (1 : Order.DualNumberInProof (d + 2)) = matrixNeNatAbs [] from rfl, kIdentity_2 hN [] List.isChain_nil]
      rw [hn]
      simp only [zero_add, Finset.sum_range_one, iterate_zero_apply, Nat.cast_one]
      show ((existsNumberFieldFinrank (endInProof_2 ε v (cardLeAdd S))).length : ℤ) = 2 * 1 - 2
      rw [hnfImpl, hk0Impl]
      simp
    · have hbc := (hC d V ε S).1 v n (fun j hj => hminImpl j (by simp at hj; omega) (by simp at hj; omega))
      set u := f^[n + 1] v with hu
      have hmul : endInProof_2 ε v (c ^ (n + 1)) * endInProof_2 ε u c = 1 := by
        rw [hu, ← hpowImpl, ← (((W v).2.2.2.2 _).1 c).2, ← pow_succ, ← hn]
        exact hm.2
      have hinv : endInProof_2 ε v (c ^ (n + 1)) = (endInProof_2 ε u c)⁻¹ := eq_inv_of_mul_eq_one_left hmul
      obtain ⟨k, hk, hnfImpl, hw⟩ := pass hN hB hW ε S u
      have hKNeIdeal : k ≠ [] := by
        rintro rfl
        apply hminImpl (n + 1) (by omega) (by omega)
        rw [hinv]
        show (endInProof_2 ε u (cardLeAdd S))⁻¹ = 1
        rw [hk]
        simp [matrixNeNatAbs]
      rw [hinv, (hB (d + 2)).2.2.1, ← hc, hw hKNeIdeal] at hbc
      have hsum' : ∑ j ∈ Finset.range (n + 1), ((existsNumberFieldFinrank (endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ j)) (cardLeAdd S))).length : ℤ) =
          ∑ j ∈ Finset.range (n + 1), len (f^[j] v) :=
        Finset.sum_congr rfl fun j _ => by rw [← hc, hpowImpl]
      rw [hsum'] at hbc
      have hlu : len u = k.length := by
        show ((existsNumberFieldFinrank (endInProof_2 ε u (cardLeAdd S))).length : ℤ) = k.length
        rw [hnfImpl]
      rw [hn, Finset.sum_range_succ, ← hu, hlu]
      push_cast
      linarith
  have hper : IsPeriodicPt f m v := by
    show f^[m] v = v
    rw [← hpowImpl, ← ((W v).2.2.2.2 _).2.1, hm.2, (W v).2.1]
  set p := minimalPeriod f v with hSpanIdentity
  have hp : 0 < p := hper.minimalPeriod_pos hm.1
  obtain ⟨q, hq⟩ := hper.minimalPeriod_dvd
  have hrep : ∀ r, ∑ j ∈ Finset.range (p * r), len (f^[j] v) = r * ∑ j ∈ Finset.range p, len (f^[j] v) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hpr : f^[p * r] v = v := (isPeriodicPt_minimalPeriod f v).mul_const r
      have : ∀ x ∈ Finset.range p, len (f^[p * r + x] v) = len (f^[x] v) := fun x _ => by
        rw [add_comm, iterate_add_apply, hpr]
      rw [Finset.sum_congr rfl this]
      push_cast
      ring
  have hqm := hrep q
  rw [← hq, hsum] at hqm
  set L := ∑ j ∈ Finset.range p, len (f^[j] v)
  have hq0Impl : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; omega
    · exact h
  have hmqImpl : (m : ℤ) = p * q := by rw [hq]; push_cast; ring
  rcases Nat.lt_or_ge q 2 with hq1Impl | hq2Impl
  · have : q = 1 := by omega
    subst this
    rw [hmqImpl] at hqm
    push_cast at hqm
    linarith
  · exfalso
    have hExpEqBy_2 : (2 : ℤ) ≤ q := by exact_mod_cast hq2Impl
    have hmainImpl : (q : ℤ) * (2 * p - L) = 2 := by rw [hmqImpl] at hqm; linarith
    have hx : 0 < 2 * (p : ℤ) - L := by
      by_contra hx
      push Not at hx
      nlinarith
    have hqe : q = 2 := by
      have : (q : ℤ) ≤ 2 := by nlinarith
      omega
    subst hqe
    set g := endInProof_2 ε v (c ^ p) with hg
    have hg1 : g ≠ 1 := hminImpl p hp (by omega)
    have hVIdentity : subalgebraMatrixInl ε v g = v := by
      rw [hg, ((W v).2.2.2.2 _).2.1, hpowImpl]
      exact isPeriodicPt_minimalPeriod f v
    have hgg : g * g = 1 := by
      have h2 := hm.2
      rw [hq, pow_mul, pow_two, (((W v).2.2.2.2 _).1 _).2, hpowImpl, isPeriodicPt_minimalPeriod f v] at h2
      exact h2
    exact AppendCancelRightEqNilOrConcatTheory.mulNeOne hN hW ε hε v g (((W v).2.2.2.2 _).2.2.1) hVIdentity hg1 hgg

end Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.RelOfPairwiseConsIsChainTheory
