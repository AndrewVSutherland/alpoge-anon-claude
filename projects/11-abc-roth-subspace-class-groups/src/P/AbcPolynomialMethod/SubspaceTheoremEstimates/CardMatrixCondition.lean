import P.AbcPolynomialMethod.SubspaceTheoremEstimates.InrMulLeMulRight
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ExplicitBoundsCondition
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.NumberFieldMatrixCondition

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial _root_.NumberField Arithmetic

def mvPolynomialInProof_102 (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finiteIndexInProof_15 : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) : InrCarrierCarrier_3 N q d → MvPolynomial (InrCarrier N q d) R :=
  mvPolynomialInProof_155 R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (eD N q d t) (explicitBounds_11 N q t) (explicitBounds_21 N q t) (matrixZModEqProd N q t)

def submoduleSubfield_21 (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (m k : ℕ)
    (ρ : InrCarrierCarrier_3 N q d → MvPolynomial (InrCarrier N q d) R) (τ : InrCarrier N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => m) :=
  null (ι := InrCarrier N q d × Fin d) (κ := InrCarrierCarrier_3 N q d × Fin d) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => aevalIdentity p (fun _ : InrCarrier N q d × Fin d => m) (ResidueGeometry.PrimeFieldClosure p) (l, x.2)) (ρ x.1))
          (fun x => τ x.1) γ
    (fun j _ => (∏ i, grpOver p _ _ (X (comapIdentity_10 j, i))) ^ g j)

def PrimeWittVectorCondition_21 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], primeWittVector N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    jjImpl ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    grpOver p _ (ResidueGeometry.PrimeFieldClosure p)
            (∏ i, X (InrCarrier.maxLeRange, i) ^ explicitBounds_8 N q d t * X (InrCarrier.g, i) ^ explicitBounds_25 N q d t * X (InrCarrier.comapIdentity, i) ^ ex i) ∈
      submoduleSubfield_21 p N q d σ (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
        (mvPolynomialInProof_102 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂) (inlInr_25 N q d t c h') (explicitBounds_19 N q d t u h')
            (explicitBounds_18 N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def matrixInProof_3 {N q d : ℕ} (z : InrCarrier N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z InrCarrier.maxLeRange) * Algebra.norm ℤ (z InrCarrier.g) * Algebra.norm ℤ (z InrCarrier.comapIdentity) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure MatrixRelEvalNormData_2 (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finiteIndexInProof_15 : Fin d → Fin q)
    (M M₀ : ℤ)
    (jjImpl : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : InrCarrier N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (mvPolynomialInProof_102 N q d t (𝓞 F) B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x) = 0
  coeff : ∀ x a, modularFormCard.varLocalHeight ((mvPolynomialInProof_102 N q d t (𝓞 F) B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, modularFormCard.varLocalHeight (z l) ≤ inlInr_25 N q d t c h' l * J
  weight : ∀ l, inlInr_25 N q d t c h' l ≤ primeWittVector N q d t u
  cbImpl : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  valuationNeZeroIffLe : jjImpl ≤ d
  valueNeZero_11 : j₁ ≠ j₂
  mvPolynomialIffValuation : ∀ j ≤ d, Arithmetic.intLogHeight (Algebra.norm ℤ (z (comapIdentity_10 j))) ≤ (primeWittVector N q d t u : ℝ) * J ∧ 0 ≤
          explicitBounds_19 N q d t u h' j ∧
    explicitBounds_19 N q d t u h' j + 1 / (primeWittVector N q d t u : ℝ) ≤
        explicitBounds_18 N q d t u j * (Arithmetic.intLogHeight (Algebra.norm ℤ (z (comapIdentity_10 j))) / J)
  ne : matrixInProof_3 z B M M₀ ≠ 0
  small : Arithmetic.intLogHeight (matrixInProof_3 z B M M₀) ≤ (primeWittVector N q d t u : ℝ) * J
end Field

def NumberFieldFinrankCondition_140 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (infinitePlaceInProof_42 : InfinitePlace F → Fin q) (submoduleZMod_2 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, arithmeticRoth_3 B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    logIdeal_7 T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (arithmeticRoth_3 B (infinitePlaceInProof_42 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - logIdeal_3 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * logDiscr_3 B ≤ J →
    (explicitBounds_41 N q t : ℝ) * Real.log (idealAbsNorm T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
        J / ((u : ℝ) + 1) < affineHeight ξ →
    ∃ (z : InrCarrier N q d → 𝓞 F) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), MatrixRelEvalNormData_2 N q d t u B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ c' h'
          ((cF N q d t u : ℝ) * logDiscr_3 B) J z

def CardMatrixCondition_4 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (InrCarrier N q d) ≤ primeWittVector N q d t u ∧ Fintype.card (InrCarrierCarrier_3 N q d) ≤ primeWittVector N q d t u ∧
    d + 1 ≤ primeWittVector N q d t u ∧ explicitBounds_10 N q t + 1 ≤ primeWittVector N q d t u ∧ (∀ j ≤ d, explicitBounds_18 N q d t u j ≤ primeWittVector N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ)
        (jjImpl : ℕ)
      (j₁ j₂ : Fin N) (x : InrCarrierCarrier_3 N q d),
      (mvPolynomialInProof_102 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x).totalDegree ≤ primeWittVector N q d t u

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
