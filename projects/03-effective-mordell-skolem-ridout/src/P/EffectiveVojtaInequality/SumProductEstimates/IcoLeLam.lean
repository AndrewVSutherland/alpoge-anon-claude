module
public import P.EffectiveVojtaInequality.SumProductEstimates.LamCondition

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.NatCastCardFilterFilterFalseOfMemTheory
open Finset Real
open scoped Classical

variable {Ω α : Type}

private theorem sumEqSupp (μ : matrixInProof_18 Ω) (s : Finset ℤ) (E : ℤ → Ω → Prop) [∀ k ω, Decidable (E k ω)] :
    ∑ k ∈ s, μ.arithmeticOrder (E k) = ∑ ω ∈ μ.supp, μ.w ω * (#(s.filter fun k => E k ω) : ℝ) := by
  unfold matrixInProof_18.arithmeticOrder
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : E k ω <;> simp [h]

private theorem suppEqMul (μ : matrixInProof_18 Ω) (E : Ω → Prop) [DecidablePred E] (c : ℝ) :
    ∑ ω ∈ μ.supp, μ.w ω * (if E ω then c else 0) = c * μ.arithmeticOrder E := by
  unfold matrixInProof_18.arithmeticOrder
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h, mul_comm]

private theorem valueNonneg_148 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (E : Ω → Prop) : 0 ≤ μ.arithmeticOrder E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem icoEqN (a : ℤ) (n : ℕ) : (Finset.Ico a (a + n)).card = n := by
  rw [Int.card_Ico]; omega

private theorem icoBound_5 (a : ℤ) (n r R : ℕ) (hRLeA : (R : ℤ) ≤ a) (z v : ℤ) (P : Prop) :
    (#((Finset.Ico a (a + n)).filter fun k => (k < z ∧ ¬ k < z + v) ∧ P) : ℝ) ≤
      (if (P ∧ (R : ℝ) < (z : ℝ)) ∧ v < -(r : ℤ) then (n : ℝ) else 0) +
        (if P ∧ (R : ℝ) < (z : ℝ) then (r : ℝ) else 0) := by
  by_cases hP : P
  swap
  · simp [hP]
  simp only [hP, and_true, true_and]
  have swapApplyDef : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hSpaceEqMemBallSelf : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn : (#((Finset.Ico a (a + n)).filter fun k => k < z ∧ ¬ k < z + v) : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.Ico a (a + n)) (fun k => k < z ∧ ¬ k < z + v)
    rw [icoEqN] at this
    exact_mod_cast this
  by_cases hz : (R : ℝ) < (z : ℝ)
  swap
  · have hz' : z ≤ (R : ℤ) := by exact_mod_cast not_lt.mp hz
    have : (Finset.Ico a (a + n)).filter (fun k => k < z ∧ ¬ k < z + v) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k hk h
      simp only [Finset.mem_Ico] at hk
      omega
    rw [this, ite_eq_right (fun h => hz h.1), ite_eq_right hz]
    simp
  by_cases hvImpl : v < -(r : ℤ)
  · rw [ite_eq_left ⟨hz, hvImpl⟩, ite_eq_left hz]
    linarith
  · have hsub : (Finset.Ico a (a + n)).filter (fun k => k < z ∧ ¬ k < z + v) ⊆ Finset.Ico (z - r) z := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      omega
    have h1 := Finset.card_le_card hsub
    rw [Int.card_Ico] at h1
    have h2 : (z - (z - r)).toNat = r := by omega
    rw [h2] at h1
    rw [ite_eq_right (fun h => hvImpl h.2), ite_eq_left hz, zero_add]
    exact_mod_cast h1

private theorem icoLeSub (a : ℤ) (n r R : ℕ) (z v : ℤ) (P : Prop) :
    (#((Finset.Ico a (a + n)).filter fun k => (¬ k < z ∧ k < z + v) ∧ P) : ℝ) ≤
      (if P ∧ a - R < v then (n : ℝ) else 0) +
        (if (P ∧ (R : ℝ) < (z : ℝ)) ∧ (r : ℤ) < v then (n : ℝ) else 0) +
        (if P ∧ (R : ℝ) < (z : ℝ) then (r : ℝ) else 0) := by
  by_cases hP : P
  swap
  · simp [hP]
  simp only [hP, and_true, true_and]
  have swapApplyDef : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hSpaceEqMemBallSelf : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn : (#((Finset.Ico a (a + n)).filter fun k => ¬ k < z ∧ k < z + v) : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.Ico a (a + n)) (fun k => ¬ k < z ∧ k < z + v)
    rw [icoEqN] at this
    exact_mod_cast this
  have hi1 : (0 : ℝ) ≤ if a - R < v then (n : ℝ) else 0 := by split_ifs <;> linarith
  have hi2Impl : (0 : ℝ) ≤ if (R : ℝ) < (z : ℝ) ∧ (r : ℤ) < v then (n : ℝ) else 0 := by split_ifs <;> linarith
  have hDivXIdentity : (0 : ℝ) ≤ if (R : ℝ) < (z : ℝ) then (r : ℝ) else 0 := by split_ifs <;> linarith
  by_cases hz : (R : ℝ) < (z : ℝ)
  · by_cases hvImpl : (r : ℤ) < v
    · rw [ite_eq_left (show (R : ℝ) < (z : ℝ) ∧ (r : ℤ) < v from ⟨hz, hvImpl⟩)]
      linarith
    · have hsub : (Finset.Ico a (a + n)).filter (fun k => ¬ k < z ∧ k < z + v) ⊆ Finset.Ico z (z + r) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
        omega
      have h1 := Finset.card_le_card hsub
      rw [Int.card_Ico] at h1
      have h2 : (z + r - z).toNat = r := by omega
      rw [h2] at h1
      have h3 : (#((Finset.Ico a (a + n)).filter fun k => ¬ k < z ∧ k < z + v) : ℝ) ≤ r := by
        exact_mod_cast h1
      rw [ite_eq_left hz]
      linarith
  · have hz' : z ≤ (R : ℤ) := by exact_mod_cast not_lt.mp hz
    by_cases hvImpl : a - R < v
    · rw [ite_eq_left hvImpl]
      linarith
    · have : (Finset.Ico a (a + n)).filter (fun k => ¬ k < z ∧ k < z + v) = ∅ := by
        apply Finset.filter_false_of_mem
        intro k hk h
        simp only [Finset.mem_Ico] at hk
        omega
      rw [this]
      simp only [Finset.card_empty, Nat.cast_zero]
      linarith

theorem icoLeLam (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (Z V : Ω → ℤ) (lam : Ω → α)
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.arithmeticOrder (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.arithmeticOrder (fun ω => P (lam ω) (Z ω)) * μ.arithmeticOrder (fun ω => Q (V ω)))
    (l : α) (R a n r : ℕ) (hRLeA : R ≤ a) (θ : ℝ) (hV₁ : μ.arithmeticOrder (fun ω => V ω < -(r : ℤ)) ≤ θ) :
    ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.arithmeticOrder (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) ≤
      (n * θ + r) * μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
  have hp := valueNonneg_148 μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
  have hLeSuccOfLeIdentity : (R : ℤ) ≤ (a : ℤ) := by exact_mod_cast hRLeA
  calc ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.arithmeticOrder (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l)
      = ∑ ω ∈ μ.supp, μ.w ω *
          (#((Finset.Ico (a : ℤ) (a + n)).filter fun k => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) : ℝ) :=
        sumEqSupp μ _ (fun k ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l)
    _ ≤ ∑ ω ∈ μ.supp, μ.w ω *
          ((if (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ) then (n : ℝ) else 0) +
            (if lam ω = l ∧ (R : ℝ) < (Z ω : ℝ) then (r : ℝ) else 0)) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (icoBound_5 (a : ℤ) n r R hLeSuccOfLeIdentity (Z ω) (V ω) (lam ω = l)) (hμ.1 ω)
    _ = n * μ.arithmeticOrder (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) +
          r * μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [suppEqMul μ (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)),
          suppEqMul μ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))]
    _ = n * (μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * μ.arithmeticOrder (fun ω => V ω < -(r : ℤ))) +
          r * μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
    _ ≤ n * (μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * θ) +
          r * μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by gcongr
    _ = (n * θ + r) * μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by ring

theorem icoLeLam_2 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (Z V : Ω → ℤ) (lam : Ω → α)
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.arithmeticOrder (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.arithmeticOrder (fun ω => P (lam ω) (Z ω)) * μ.arithmeticOrder (fun ω => Q (V ω)))
    (l : α) (R a n r : ℕ) (θ : ℝ) (hV₂ : μ.arithmeticOrder (fun ω => (r : ℤ) < V ω) ≤ θ) :
    ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.arithmeticOrder (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) ≤
      n * (μ.arithmeticOrder (fun ω => lam ω = l) * μ.arithmeticOrder (fun ω => (a : ℤ) - R < V ω)) +
        (n * θ + r) * μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
  have hp := valueNonneg_148 μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
  calc ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.arithmeticOrder (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l)
      = ∑ ω ∈ μ.supp, μ.w ω *
          (#((Finset.Ico (a : ℤ) (a + n)).filter fun k => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) : ℝ) :=
        sumEqSupp μ _ (fun k ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l)
    _ ≤ ∑ ω ∈ μ.supp, μ.w ω *
          ((if lam ω = l ∧ (a : ℤ) - R < V ω then (n : ℝ) else 0) +
            (if (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω then (n : ℝ) else 0) +
            (if lam ω = l ∧ (R : ℝ) < (Z ω : ℝ) then (r : ℝ) else 0)) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (icoLeSub (a : ℤ) n r R (Z ω) (V ω) (lam ω = l)) (hμ.1 ω)
    _ = n * μ.arithmeticOrder (fun ω => lam ω = l ∧ (a : ℤ) - R < V ω) +
          n * μ.arithmeticOrder (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
          r * μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [suppEqMul μ (fun ω => lam ω = l ∧ (a : ℤ) - R < V ω),
          suppEqMul μ (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω),
          suppEqMul μ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))]
    _ = n * (μ.arithmeticOrder (fun ω => lam ω = l) * μ.arithmeticOrder (fun ω => (a : ℤ) - R < V ω)) +
          n * (μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * μ.arithmeticOrder (fun ω => (r : ℤ) < V ω)) +
          r * μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        rw [hind (fun l' _ => l' = l) (fun v => (a : ℤ) - R < v),
          hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
    _ ≤ n * (μ.arithmeticOrder (fun ω => lam ω = l) * μ.arithmeticOrder (fun ω => (a : ℤ) - R < V ω)) +
          n * (μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * θ) +
          r * μ.arithmeticOrder (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by gcongr
    _ = _ := by ring

end Corollaries.SumProduct.NatCastCardFilterFilterFalseOfMemTheory
