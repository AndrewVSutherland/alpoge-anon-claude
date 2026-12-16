module
public import Mathlib

@[expose] public section

open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real
open scoped Classical MatrixGroups

namespace GaloisImages

def ExplicitBoundsImpl (A E : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ 12 / 11 *
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) +
    A * (log |(discr F : ℝ)| + finrank ℚ F * (1 + log (finrank ℚ F)) ^ E)

variable {F : Type} [Field F]

abbrev Points (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def arithmeticAction (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Points W →+ Points W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def WithoutComplexMultiplication (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def ContainsSpecialLinear (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

def Full (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

def ZModPointsCondition (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ Points W) (φ : Matrix (Fin 2) (Fin 2) (ZMod p)), Function.Injective e ∧
    φ.trace = 0 ∧ φ.det ≠ 0 ∧ ∀ σ, ∃ M, (∀ v, arithmeticAction W σ (e v) = e (M *ᵥ v)) ∧ (M * φ = φ * M ∨ M * φ = -(φ * M))

def PointsAddOrderOfCondition (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ T : Points W, addOrderOf T = p ∧ ∀ σ, arithmeticAction W σ T ∈ AddSubgroup.zmultiples T

def UniformImpl (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic], WithoutComplexMultiplication W → ∀ p : ℕ, p.Prime →
    (c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear W p ∧ (¬(p : ℤ) ∣ discr F → Full W p)) ∧
      (c * finrank ℚ F ^ 2 < p → (ContainsSpecialLinear W p ∨ PointsAddOrderOfCondition W p) ∧ ¬ZModPointsCondition W p)

def PrimeDepDepData : Prop := ∀ A E : ℕ, ExplicitBoundsImpl A E → UniformImpl ((A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)))

end GaloisImages
