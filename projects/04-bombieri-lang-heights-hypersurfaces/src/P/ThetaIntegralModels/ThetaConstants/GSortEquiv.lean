module
public import P.ThetaIntegralModels.ThetaConstants.MultisetMatrix

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

def arithmeticAbelianHeights_41 (g : ℕ) : ℕ := g * (g + 1) / 2

def arithmeticAbelianHeights_20 (g : ℕ) : ℕ := 2 * (g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1)

def factorialInProof_41 (g : ℕ) : ℕ := 2 * (arithmeticAbelianHeights_41 g + 1).factorial * (arithmeticAbelianHeights_41 g + 1) * 2 ^ (arithmeticAbelianHeights_41 g + 1)

def factorialInProof_51 (g D : ℕ) : ℕ := 1 + 4 * g * D ^ 2 + 48 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 6 * factorialInProof_41 g

def dualInProof_12 (g : ℕ) : ℕ := 2 * factorialInProof_51 g (arithmeticAbelianHeights_20 g)

def MatrixMultisetCondition (g : ℕ) (c δ : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ →
    ∀ (v : Fin g → ℤ), (∀ j, |v j| ≤ 1) → ∀ s : Multiset (Fin g), s.card ≤ 2 →
      ‖prodCexp_3 s M τ (fun j => (v j : ℝ) / M) 0 -
          prodInProof s (fun j => (v j : ℝ) / M) * cexpInProof τ 0 fun j => (v j : ℝ) / M‖ ≤
        δ / M ^ 2 * ‖cexpInProof τ 0 fun j => (v j : ℝ) / M‖

def MatrixCexpCondition (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ →
    ∀ (u b : Fin g → ℝ), (∀ j, |(M : ℝ) * u j| ≤ 1) →
      ‖cexpInProof τ 0 u‖ / 2 ≤ ‖prodCexp_3 0 M τ u fun j => (b j : ℂ)‖

def FactorialCondition_2 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ g' ≤ g, MatrixMultisetCondition g' c (1 / factorialInProof_41 g') M ∧ MatrixCexpCondition g' c M

theorem SiegelCondition.normLeSingle {g : ℕ} {c c' : ℝ} (h : c' ≤ c) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelCondition c τ) :
    SiegelCondition c' τ := by
  obtain ⟨hS, hq, hd, ho⟩ := hτ
  refine ⟨hS, fun x => ?_, fun j => h.trans (hd j), fun i j => ?_⟩
  · have h0 : 0 ≤ ∑ j, (τ j j).im * x j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg hS.2.diag_pos.le (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right h h0).trans (hq x)
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (ho i j)

theorem MatrixMultisetCondition.mono {g M : ℕ} {c δ δ' : ℝ} (h : MatrixMultisetCondition g c δ M) (hδ : δ ≤ δ') :
    MatrixMultisetCondition g c δ' M := by
  intro τ hτ v hvImpl s hs
  refine (h τ hτ v hvImpl s hs).trans ?_
  gcongr

theorem FactorialCondition_2.mono {g g' M : ℕ} {c c' : ℝ} (h : FactorialCondition_2 g c M) (hg : g' ≤ g) (hc : c ≤ c') :
    FactorialCondition_2 g' c' M := by
  intro g'' hAlgebraicIndependentEqBy
  obtain ⟨h₁, h₂⟩ := h g'' (hAlgebraicIndependentEqBy.trans hg)
  exact ⟨fun τ hτ => h₁ τ (SiegelCondition.normLeSingle hc hτ), fun τ hτ => h₂ τ (SiegelCondition.normLeSingle hc hτ)⟩

theorem factorialBound_12 (g : ℕ) : 2 ≤ factorialInProof_41 g := by
  unfold factorialInProof_41
  have h₁ := (arithmeticAbelianHeights_41 g + 1).factorial_pos
  have h₂ : 0 < 2 ^ (arithmeticAbelianHeights_41 g + 1) := by positivity
  have h₃ : 0 < arithmeticAbelianHeights_41 g + 1 := Nat.succ_pos _
  calc 2 = 2 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> omega

theorem cardEqAdd_9 (g : ℕ) : Fintype.card (Option (arithmeticAbelianHeights g)) = arithmeticAbelianHeights_41 g + 1 := by
  rw [Fintype.card_option, arithmeticAbelianHeights_41, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem valuePos_89 (g : ℕ) : 0 < arithmeticAbelianHeights_20 g := by
  unfold arithmeticAbelianHeights_20
  positivity

theorem unfoldPowLePowRightLe {g g' : ℕ} (h : g' ≤ g) : arithmeticAbelianHeights_20 g' ≤ arithmeticAbelianHeights_20 g := by
  unfold arithmeticAbelianHeights_20
  have hb : 2 + 2 * g' ^ 2 * 2 ^ g' ≤ 2 + 2 * g ^ 2 * 2 ^ g := by
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) h
    gcongr
  have hp : (2 + 2 * g' ^ 2 * 2 ^ g') ^ g' ≤ (2 + 2 * g ^ 2 * 2 ^ g) ^ g :=
    (Nat.pow_le_pow_left hb g').trans (Nat.pow_le_pow_right (by positivity) h)
  have h4 := Nat.pow_le_pow_right (show 4 > 0 by norm_num) h
  gcongr

theorem factorialBound_29 {g g' : ℕ} (h : g' ≤ g) : factorialInProof_41 g' ≤ factorialInProof_41 g := by
  have hs : arithmeticAbelianHeights_41 g' + 1 ≤ arithmeticAbelianHeights_41 g + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))) 1
  unfold factorialInProof_41
  have h₁ := Nat.factorial_le hs
  have h₂ := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hs
  gcongr

end Arithmetic.AbelianHeights
