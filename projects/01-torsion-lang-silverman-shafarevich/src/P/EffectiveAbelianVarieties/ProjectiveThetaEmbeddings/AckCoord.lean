import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.Neron
open scoped ENNReal NNReal Classical

namespace AddLtAckCoeffNeZeroTheory
variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicClosureCarrier F] {a : L →+* AlgebraicClosureCarrier} {ψ : K →+* F} {g : ℕ}
theorem mono {m : TopFormModel L K g} {H H' : ℝ} (l : H ≤ H') (h : EventuallyDegreeBelowCondition m H) : EventuallyDegreeBelowCondition m H' := by
  obtain ⟨L₁, _, _, b, h⟩ := h
  exact ⟨L₁, inferInstance, inferInstance, b, fun L' K' _ _ _ _ _ c e => (h L' K' c e).imp fun _ p => ⟨p.1, p.2.1, p.2.2.trans l⟩⟩
theorem coeffEqF (m : TopFormModel L K g) : (m.coeff : K) ≠ 0 := fun e => m.coeff_ne_zero (Subtype.ext e)
theorem valuationBound_14 (al : TopFormModelCoordCondition) (differentiableOnIdentity : RelIndexCondition_2) (h : IsCompositumAlgebraMapCondition a ψ) (m : TopFormModel L K g) : BijectiveOfRealCondition AlgebraicClosureCarrier (fun j => ψ (m.coord j)) ∧
    ∀ σ : AlgebraicClosureCarrier →+* ℂ, topFormModelCoeff σ (ψ m.coeff) (fun j => ψ (m.coord j)) = m.eNNReal (σ.comp a) :=
  have p := (al L K g).1 m
  have q := differentiableOnIdentity L K F a ψ h g (m.coeff : K) fun j => (m.coord j : K)
  ⟨q.1.1 p.1, fun σ => (q.2 p.1 (coeffEqF m) σ).trans (p.2 _)⟩
theorem factorialBound {g C : ℕ} (g0Impl : g ≠ 0) (h : C + 1 ≤ ack 28 (g + 5)) : C + 1 ≤ ack 31 g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero g0Impl
  have a : 28 + 1 + n < ack (28 + 1) n := add_lt_ack _ _
  have b : n + 1 + 5 ≤ ack (28 + 1) n := le_trans (show n + 1 + 5 ≤ 28 + 1 + n by omega) a.le
  exact h.trans ((ack_mono_right 28 b).trans ((ack_succ_succ 28 n).ge.trans (ack_mono_left (n + 1) (show 28 + 1 ≤ 31 by omega))))
def PrimesPminLogPminData : Prop := ∃ (R M₂ : ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ), (MatrixSiegelCondition_75 M₂ fun g M => C₂ g M) ∧
  ∀ g, 0 < R g ∧ Even (R g) ∧ M₂ (8 * g) ∣ R g ∧ C₂ (8 * g) (R g) + 1 ≤ ack 28 (g + 5)
end AddLtAckCoeffNeZeroTheory
end CanonicalHeights.P
