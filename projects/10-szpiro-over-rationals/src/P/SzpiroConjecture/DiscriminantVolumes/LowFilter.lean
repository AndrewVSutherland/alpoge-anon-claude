module
public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

private lemma powBoundInProof_1397 {X : ℝ} (hX : 1 ≤ X) {a : ℝ} (ha : a ≤ 5 / 6)
    (ε : ℝ) : X ^ (a + ε) ≤ X ^ ((5 : ℝ) / 6 + ε) :=
  Real.rpow_le_rpow_of_exponent_le hX (by linarith)

private lemma powIdentity_779 {X : ℝ} (hX : 0 < X) (ε : ℝ) :
    X ^ (1 + ε) * X ^ (-(1 : ℝ) / 6) = X ^ ((5 : ℝ) / 6 + ε) := by
  rw [← Real.rpow_add hX]
  ring_nf

theorem lowFilter : CardConditionCondition_25 := by
  intro C hLogLeZ hAx shiftInProof_6 n X hX S hS
  classical
  have hValuationIdentity_3 : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  let integerInProof_37 : ℤ × ℤ → Prop := fun q => q.1 = 0 ∨ q.2 = 0
  let low : ℤ × ℤ → Prop := fun q => (integralExistsLift q.1 q.2 : ℝ) ≤ X
  let R := S.filter fun q => ¬ integerInProof_37 q
  have hcard : (S.card : ℝ) =
      (S.filter integerInProof_37).card + (R.filter low).card + (R.filter fun q => ¬ low q).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) integerInProof_37,
      ← Finset.card_filter_add_card_filter_not (s := R) low]
    push_cast
    ring
  have h₁ : ((S.filter integerInProof_37).card : ℝ) ≤
      corollariesInProof_21 n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (hAx n X hX _ fun q hq => ?_).trans ?_
    · obtain ⟨hqS, hq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hr, hd, hc⟩ := hS q hqS
      exact ⟨hr, hq, hd, hc⟩
    · exact mul_le_mul_of_nonneg_left
        (powBoundInProof_1397 hX (by norm_num) _) (Nat.cast_nonneg _)
  have h₂ : ((R.filter low).card : ℝ) ≤ 9 * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (shiftInProof_6 X hX _ fun q hq => (Finset.mem_filter.mp hq).2).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by norm_num)
  have h₃ : ((R.filter fun q => ¬ low q).card : ℝ) ≤
      C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (hLogLeZ n X X hX hX _ fun q hq => ?_).trans_eq ?_
    · obtain ⟨hMulLeM, hh⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqS, hq⟩ := Finset.mem_filter.mp hMulLeM
      obtain ⟨hr, hd, hc⟩ := hS q hqS
      simp only [integerInProof_37, not_or] at hq
      exact ⟨hr, hq.1, hq.2, hd, hc, (not_le.mp hh).le⟩
    · rw [mul_assoc, powIdentity_779 hValuationIdentity_3]
  rw [hcard]
  push_cast [allDegreesFormRange]
  linarith

end Corollaries.ConductorCountBounds
