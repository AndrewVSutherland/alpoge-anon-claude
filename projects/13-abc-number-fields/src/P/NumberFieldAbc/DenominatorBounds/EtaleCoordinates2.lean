import P.NumberFieldAbc.DenominatorBounds.PrimeWittVectorCondition
import P.NumberFieldAbc.DenominatorBounds.PolynomialMvPolynomialCondition
import P.NumberFieldAbc.HasseDerivatives.HasseDerivPsum
import P.NumberFieldAbc.DenominatorBounds.Dominates
import P.NumberFieldAbc.DenominatorBounds.Hyperbolic

noncomputable section
namespace Arithmetic.LeadInlCarrier
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement V
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

structure EtaleCoordinates (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type}
    (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  adjoinEqTop_2 : IntermediateField.adjoin E {θ} = ⊤
  valueIdentity : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

namespace EtaleCoordinates
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ]
  {z : φ → ζ → F}
  (κ : EtaleCoordinates E F d z)
def expBound (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
def mvPolynomialNorm : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
def mvPolynomialInProof_4 (β : φ → F) (N M : ℕ) : E := (Algebra.norm E
    (κ.expBound β N) * Algebra.norm E κ.mvPolynomialNorm ^ M)⁻¹
end EtaleCoordinates

def NumberFieldFinrankCondition_45 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L →
      (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤
        L + C * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.LeadInlCarrier
