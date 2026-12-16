module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
import P.GaloisReductionEstimates.PrimeDigitCones.CardBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {Γ Δ : Type}

theorem addBound_98 [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] [DecidableEq Γ] [DecidableEq Δ]
    {V : MixedSampleSpace → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (hPowEqMatrix : ∀ A : Finset (Γ × Δ), eventProbability (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : MixedSampleSpace → Γ} (toNNRealInProof_27 : IsUniformLocal Ê) (h₀ : eventProbability (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : MixedSampleSpace → Δ, IsUniformLocal (pairVariables Ê Z) ∧ eventProbability (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ :=
  ExpectCommExpectProductTheory.addBound_192 hV hPowEqMatrix toNNRealInProof_27 h₀

theorem cardBound_45 {α : Type} [Fintype α] [Fintype Γ] [DecidableEq Γ] {T : MixedSampleSpace → α} (hT : IsUniformLocal T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    eventProbability (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + eventProbability (fun o => T o ∉ G) :=
  ExpectCommExpectProductTheory.cardBound_102 hT φ hφ hc A

end ZeroFreeHalfPlane
