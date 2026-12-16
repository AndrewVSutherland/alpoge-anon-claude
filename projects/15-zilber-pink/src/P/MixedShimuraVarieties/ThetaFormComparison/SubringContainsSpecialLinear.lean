import P.MixedShimuraVarieties.ThetaFormComparison.DynamicalSetting
import P.MixedShimuraVarieties.ThetaFormComparison.NormBound

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof
open MvPolynomial PureShimura
variable {A κ : Type} [Fintype κ] (Y : Set A) (θ : A → κ → ℂ)
def mvPolynomialDistBound (b : ℕ) (u : A → ℂ) : Set (κ ⊕ Unit → ℂ) := mvPolynomialInProof_2.distBound_5 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) Y
def SubringLamCondition (h : MvPolynomial κ ℂ) (b : ℕ) (u : A → ℂ) : Prop := CoeffWeightedHomogeneousComponent Y θ b u ∧ (vanishingIdeal ℂ (mvPolynomialDistBound Y θ b u)).IsPrime ∧
  ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (mvPolynomialDistBound Y θ b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ mvPolynomialDistBound Y θ b u
variable {Y θ} {b d : ℕ} {u : A → ℂ}
omit [Fintype κ] in
theorem elimIff_5 {z} : z ∈ mvPolynomialDistBound Y θ b u ↔ ∃ s : ℂ, s ≠ 0 ∧ ∃ x ∈ Y, z = Sum.elim (s • θ x) fun _ => s ^ b * u x := by
  simp [mvPolynomialDistBound, mvPolynomialInProof_2.distBound_5, funext_iff]
def SubringContainsSpecialLinear : Prop := ∀ (A κ : Type) [Fintype κ] (Y : Set A) (θ : A → κ → ℂ) b (u : A → ℂ) h Δ p, PureShimuraBounds.B.ZModTailDistSigData Y θ Δ → p ∈ Y → eval (θ p) h ≠ 0 → θ p ≠ 0 → 0 < b →
  (∀ c, SubringLamCondition Y θ h 1 (θ · c)) → (∀ L : MvPolynomial κ ℂ, L.IsHomogeneous b → SubringLamCondition Y θ h b fun x => u x + eval (θ x) L) → u p ≠ 0 →
    ∃ P, SiegelOptimalBounds.SubfieldWittVectorCondition Set.univ (Δ * b) P ∧ eval (θ p) P ≠ 0 ∧ ∀ x ∈ Y, u x = 0 → eval (θ x) P = 0
end MixedShimuraBounds.commuteInProof
