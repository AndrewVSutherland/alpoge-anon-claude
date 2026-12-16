module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Dominates

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftCondition_21
open Arithmetic.CompleteVarieties Arithmetic.V.SchemeSetting

theorem mulIdentity_316 (hFE : NumberFieldCharZeroCondition) {k K : Type} [Field k]
    [NumberField k] [Field K] [Algebra k K] [CharZero K] {n : ℕ} (hrank : Module.rank K Ω[K⁄k] = n)
    (aevalEqPolynomial : Module.Basis (Fin n) K (Derivation ℚ K K)) {τ y : Fin n → K}
    (hderImpl : ∀ a b, aevalEqPolynomial b (τ a) = if a = b then 1 else 0) {a φ c : K}
    (h : a • φ • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (τ i)) =
      c • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (y i))) :
    a * φ = c * arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) y := by
  obtain ⟨E, hE, -⟩ := hFE k K n hrank aevalEqPolynomial
  have hτ : (Matrix.of fun i j => aevalEqPolynomial j (τ i)).det = 1 := by
    have honeImpl : (Matrix.of fun i j => aevalEqPolynomial j (τ i)) = 1 := by
      ext i j
      simp [hderImpl, Matrix.one_apply]
    rw [honeImpl, Matrix.det_one]
  have hEImpl := congrArg E h
  simp only [map_smul, smul_eq_mul] at hEImpl
  rw [hE τ, hE y, hτ, mul_one] at hEImpl
  simpa [arithmeticEqMvPolynomial, mul_assoc] using hEImpl

end Arithmetic.CompleteVarieties.LiftCondition_21
