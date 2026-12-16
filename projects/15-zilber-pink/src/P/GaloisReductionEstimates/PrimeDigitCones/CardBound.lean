module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.ExpectCommExpectProductTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {Γ Δ : Type}

open Classical in
theorem cardIdentity_131 [Fintype Γ] (A : Finset Γ) :
    (𝔼 x : Γ, if x ∈ A then (1 : ℝ) else 0) = A.card / Fintype.card Γ := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  simp

open Classical in
theorem cardIdentity_41 [Fintype Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (A : Finset Γ) :
    eventProbability (fun o => E o ∈ A) = A.card / Fintype.card Γ := by
  rw [AbsSubLeExpectEqSumDivCardTheory.indepGtExpectCongrGt hE]
  convert cardIdentity_131 A

open Classical in
theorem keySimpRwMem [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (A : Set (Γ × Δ)) :
    (𝔼 c : Δ, eventProbability fun o => (E o, c) ∈ A) = 𝔼 x : Γ × Δ, if x ∈ A then (1 : ℝ) else 0 := by
  have key : ∀ c : Δ, (eventProbability fun o => (E o, c) ∈ A) = 𝔼 g : Γ, if (g, c) ∈ A then (1 : ℝ) else 0 := fun c => by
    convert AbsSubLeExpectEqSumDivCardTheory.indepGtExpectCongrGt hE (fun g => (g, c) ∈ A)
  simp_rw [key]
  rw [Finset.expect_comm, ← Finset.univ_product_univ, Finset.expect_product]

open Classical in
theorem addBound_192 [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ]
    {V : MixedSampleSpace → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (hPowEqMatrix : ∀ A : Finset (Γ × Δ), eventProbability (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : MixedSampleSpace → Γ} (toNNRealInProof_27 : IsUniformLocal Ê) (h₀ : eventProbability (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : MixedSampleSpace → Δ, IsUniformLocal (pairVariables Ê Z) ∧ eventProbability (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ := by
  have hV2 : Loc fun o => (V o).2 := AbsSubLeExpectEqSumDivCardTheory.locGt hV hV (fun a _ => a.2)
  obtain ⟨Z, hZImpl, hi, hNeInProof⟩ := AbsSubLeExpectEqSumDivCardTheory.disjointIdentity (Z := Ê) (V := fun o => (V o).2) toNNRealInProof_27.1 hV2
    (τ := τ + τ₀) (by
      intro A
      have h1 : eventProbability (fun o => (Ê o, (V o).2) ∈ A) ≤ eventProbability (fun o => V o ∈ A) +
          eventProbability (fun o => (Ê o, (V o).2) ≠ V o) := AbsSubLeExpectEqSumDivCardTheory.addDistinct_2 (fun o => (Ê o, (V o).2)) V (· ∈ A)
      have h2 : (eventProbability fun o => (Ê o, (V o).2) ≠ V o) = eventProbability fun o => Ê o ≠ (V o).1 :=
        AbsSubLeExpectEqSumDivCardTheory.propextSubmoduleEq fun o => by simp [Prod.ext_iff]
      have h3 : (eventProbability fun o => V o ∈ A) ≤ A.toFinset.card / Fintype.card (Γ × Δ) + τ := by
        have := hPowEqMatrix A.toFinset
        simpa using this
      have h4 : (𝔼 c : Δ, eventProbability fun o => (Ê o, c) ∈ A) = A.toFinset.card / Fintype.card (Γ × Δ) := by
        rw [keySimpRwMem toNNRealInProof_27 A, ← cardIdentity_131 A.toFinset]
        refine Finset.expect_congr rfl fun x _ => ?_
        simp [Set.mem_toFinset]
      linarith)
  exact ⟨Z, indepIff.2 ⟨toNNRealInProof_27, hZImpl, hi.symm⟩, hNeInProof⟩

open Classical in
theorem cardBound_102 {α : Type} [Fintype α] [Fintype Γ] {T : MixedSampleSpace → α} (hT : IsUniformLocal T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    eventProbability (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + eventProbability (fun o => T o ∉ G) := by
  set S : Finset α := Finset.univ.filter fun a => φ a ∈ A ∧ a ∈ G with hS
  have h1 : eventProbability (fun o => φ (T o) ∈ A) ≤ eventProbability (fun o => T o ∈ S) + eventProbability (fun o => T o ∉ G) :=
    AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun o hB hC hA => hB (by simp [hS, hA, not_not.1 hC])
  have h2 : eventProbability (fun o => T o ∈ S) = S.card / Fintype.card α := cardIdentity_41 hT S
  have h3 : S.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro a ha
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at ha ⊢
      exact ha.1
    · intro a ha b hb e
      simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hφ ha.2 hb.2 e
  have h4 : (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card Γ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | h0
    · have hA : A.card = 0 := by
        have := A.card_le_univ
        omega
      have hS0 : S.card = 0 := by omega
      simp [hS0, hA]
    · calc (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card α :=
            div_le_div_of_nonneg_right (by exact_mod_cast h3) (by positivity)
        _ ≤ A.card / Fintype.card Γ :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h0) (by exact_mod_cast hc)
  linarith

end ZeroFreeHalfPlane.ExpectCommExpectProductTheory
