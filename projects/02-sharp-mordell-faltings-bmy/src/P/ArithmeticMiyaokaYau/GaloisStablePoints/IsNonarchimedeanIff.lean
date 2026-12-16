import P.ArithmeticMiyaokaYau.GaloisStablePoints.Choose

noncomputable section

namespace Arithmetic.EffectiveFormImpl.AbsSumLeSumAbsAddLeAddLeftTheory

variable {α : Type} [CardNatAbsCondition α]

theorem contDiffAtEqFderiv_2 {f : α × ℕ → ℕ} {n : α → ℕ} (hf : lamInProof f) (hn : lamInProof n) :
    lamInProof fun a => ∑ s ∈ Finset.range (n a), f (a, s) := by
  obtain ⟨B, c, m, b⟩ := hf
  have tB := lamInProof.lamInProof_17 c
  refine lamInProof.lamInProof_2 (g := fun a => n a * B (sz a + n a)) (by fun_prop) fun a => ?_
  refine (Finset.sum_le_card_nsmul _ _ (B (sz a + n a)) fun s hs => (b (a, s)).trans (m ?_)).trans (by simp)
  exact Nat.add_le_add_left (Finset.mem_range.1 hs).le _

theorem isNonarchimedeanIff {f : α × ℕ → ℝ} {n : α → ℕ} (hf : lamInProof f) (hn : lamInProof n) :
    lamInProof fun a => ∑ s ∈ Finset.range (n a), f (a, s) :=
  (contDiffAtEqFderiv_2 hf.size hn).ofRealIdentity_3.lamInProof_28 fun a => (Finset.abs_sum_le_sum_abs _ _).trans (by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun s _ => leCeilCeilLeLe _)

end Arithmetic.EffectiveFormImpl.AbsSumLeSumAbsAddLeAddLeftTheory
