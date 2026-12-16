import P.AbcPolynomialMethod.NumberFieldAbcTriples.InrInl2
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial _root_.NumberField Arithmetic

def submoduleSubfield_41 (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (m k : ℕ)
    (ρ : InrCarrierCarrier_3 N q d → MvPolynomial (InrCarrier N q d) R)
    (τ : InrCarrier N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => m) :=
  null (ι := InrCarrier N q d × Fin d) (κ := InrCarrierCarrier_3 N q d × Fin d) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => aevalIdentity p (fun _ : InrCarrier N q d × Fin d => m) (ResidueGeometry.PrimeFieldClosure p) (l, x.2)) (ρ x.1))
    (fun x => τ x.1) γ
    (fun j _ => (∏ i, grpOver p _ _ (X (comapIdentity_10 j, i))) ^ g j)

section Field
variable {F : Type} [Field F] [NumberField F]

def normComapIdentity_2 {N q d : ℕ} (z : InrCarrier N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z InrCarrier.maxLeRange) * Algebra.norm ℤ (z InrCarrier.g) * Algebra.norm ℤ (z InrCarrier.comapIdentity) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

end Field

def CardMatrixCondition_3 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (InrCarrier N q d) ≤ traceEqMul N q d t u ∧ Fintype.card (InrCarrierCarrier_3 N q d) ≤ traceEqMul N q d t u ∧
    d + 1 ≤ traceEqMul N q d t u ∧ logInProof_21 N q t + 1 ≤ traceEqMul N q d t u ∧ (∀ j ≤ d, logInProof_49 N q d t u j ≤ traceEqMul N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q)
      (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (x : InrCarrierCarrier_3 N q d),
      (mvPolynomialInProof_194 R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (logInProof_5 N q d t) (toFunInvFun_3 N q t) (mvPolynomialSupport N q t) x).totalDegree ≤ traceEqMul N q d t u

end ExplicitBounds.SubspaceTheorem
