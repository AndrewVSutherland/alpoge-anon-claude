module

public import P.Framework.DyadicCycleBound.EqualityGadgets.LoadState

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop}


private lemma addLePow_50 {x d r c t : ℕ} {Ψ Φ toExtInProof : ℝ} (hr : 0 < r) (hx : x ≤ toExtInProof) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * toExtInProof ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have e : (x : ℝ) * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) =
      2 * (x * d * Ψ) + (d * r * c : ℕ) * x ^ 2 := by
    push_cast; field_simp; ring
  have := mul_le_mul (Nat.cast_le.2 ht) (pow_le_pow_left₀ x.cast_nonneg hx 2) (by positivity)
    (by positivity)
  rw [e]; linarith

lemma addGtCard_3 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ c', ∀ (𝒜 : SubmoduleFinAttributeCandData) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), GaussianRealDistCondition 𝒜 c nR N (valuationLtOne_3 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 →
    GaussianRealDistCondition 𝒜 c' nR (N + 6 * B) (valuationLtOne_3 fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hc⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, lab, V, h1, hV, h2, h3, h4, h5⟩ := h
  refine (hc 𝒜 X X R Λ (valuationLtOne_3 π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) lab V hV
    (injectiveInProof_17 π) (fun k _ o => (h3 k o).map fun m => (m, (false, true), cl k)) (by simpa using h2)
    (fun k _ => h4 k) hK (fun ω hω => by simpa using expLeY (n := fun k o => n k o ω) (h5 ω hω) hB)
    (fun ω hω => ?_)).mono le_rfl h1 le_rfl le_rfl le_rfl
  simp only [Bd.valuationInProof_2, Fintype.sum_unique, Bool.false_eq_true, ↓reduceIte, ← sum_div]
  exact div_le_div_of_nonneg_right (h5 ω hω) r.cast_nonneg

lemma existsCardComm (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, OrderReductionHypothesesSubmodule hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hc⟩ := addGtCard_3 D hr c
  refine ⟨c' + 6 + card D * r * c', fun 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ _ _ _ sd hΦ h => ?_⟩
  obtain ⟨X, _, _, π, Ψ, hCommState, ⟨Y, _, e, hCommState_2, comm⟩, state, contDiffAtIdentity⟩ := h
  have H := hc 𝒜 X π nR N K B Ψ state ((Nat.mul_le_mul_right _ (by omega)).trans_lt sd.load)
    (contDiffAtIdentity.trans hΦ)
  refine submoduleInProof_10.mono ⟨X, _, ‹_›, fun k => π k.1, _, hCommState, ⟨Y, _, e, hCommState_2, fun k => comm k.1⟩, H, ?_⟩
    (by omega) (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.mul_le_mul_right B (by omega)) N)
    (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_left oneLeMulOfOneLeOfOneLe (by omega))
    (one_mul toExtInProof).ge le_rfl
  simpa [Fintype.card_sigma] using
    addLePow_50 hr hCommState contDiffAtIdentity (Nat.le_add_left _ (c' + 6))

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
