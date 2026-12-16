import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa6
import P.EffectiveHeightBounds.KappaConstants.Kappa3
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial _root_.NumberField Arithmetic

def mvPolynomialInProof_40 (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d
    → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) : InrCarrierCarrier_2 N q d (kappa5 N t) → MvPolynomial (InrCarrierCarrier N q d (kappa5
        N t)) R :=
  mvPolynomialInProof_65 R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa13 N q d t) (arithmeticRoth_7 N q t) (kappa15 N q t)

def submoduleSubfield_14 (p : ℕ) [Fact p.Prime] (N q d r₁ : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (m k : ℕ)
    (ρ : InrCarrierCarrier_2 N q d r₁ → MvPolynomial (InrCarrierCarrier N q d r₁) R) (τ : InrCarrierCarrier N q d r₁ → ℝ) (γ : ℕ → ℝ) (g :
        ℕ → ℕ) :
    ℕ → Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d r₁ × Fin d => m) :=
  null (ι := InrCarrierCarrier N q d r₁ × Fin d) (κ := InrCarrierCarrier_2 N q d r₁ × Fin d) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => aevalIdentity p (fun _ : InrCarrierCarrier N q d r₁ × Fin d => m) (ResidueGeometry.PrimeFieldClosure p) (l, x.2)) (ρ
          x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, grpOver p _ _ (X (comapIdentity_9 j, i))) ^ g j)

def PrimeWittVectorCondition_12 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    jjImpl ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    grpOver p _ (ResidueGeometry.PrimeFieldClosure p)
            (∏ i, X (InrCarrierCarrier.maxLeRange, i) ^ kappa12 N q d t * X (InrCarrierCarrier.g, i) ^ kappa16 N q d t * X (InrCarrierCarrier.comapIdentity, i) ^ ex
                i) ∈
      submoduleSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u)
        (mvPolynomialInProof_40 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂) (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d
            t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def normComapIdentity {N q d r₁ : ℕ} (z : InrCarrierCarrier N q d r₁ → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀
    : ℤ) : ℤ :=
  Algebra.norm ℤ (z InrCarrierCarrier.maxLeRange) * Algebra.norm ℤ (z InrCarrierCarrier.g) * Algebra.norm ℤ (z InrCarrierCarrier.comapIdentity) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure MatrixRelEvalNormData (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finiteIndexInProof_15 : Fin d → Fin q) (M
    M₀ : ℤ)
    (jjImpl : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : InrCarrierCarrier N q d (kappa5 N t) → 𝓞
             F) : Prop where
  rel : ∀ x, eval z (mvPolynomialInProof_40 N q d t (𝓞 F) B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x) = 0
  coeff : ∀ x a, modularFormCard.varLocalHeight ((mvPolynomialInProof_40 N q d t (𝓞 F) B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, modularFormCard.varLocalHeight (z l) ≤ inlInr_10 N q d t c h' l * J
  weight : ∀ l, inlInr_10 N q d t c h' l ≤ kappa22 N q d t u
  cbImpl : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  valuationNeZeroIffLe : jjImpl ≤ d
  valueNeZero_11 : j₁ ≠ j₂
  mvPolynomialIffValuation : ∀ j ≤ d, Arithmetic.intLogHeight (Algebra.norm ℤ (z (comapIdentity_9 j))) ≤ (kappa22 N q d t u :
          ℝ) * J ∧ 0 ≤ arithmeticRoth_5 N q d t u h' j ∧
    arithmeticRoth_5 N q d t u h' j + 1 / (kappa22 N q d t u : ℝ) ≤ arithmeticRoth_6 N q d t u j * (Arithmetic.intLogHeight (Algebra.norm ℤ
        (z (comapIdentity_9 j))) / J)
  ne : normComapIdentity z B M M₀ ≠ 0
  small : Arithmetic.intLogHeight (normComapIdentity z B M M₀) ≤ (kappa22 N q d t u : ℝ) * J
end Field

def NumberFieldFinrankCondition_46 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
        1) < affineHeight ξ →
    ∃ (z : InrCarrierCarrier N q d (kappa5 N t) → 𝓞 F) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), MatrixRelEvalNormData N q d t u B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ c' h' ((cF N q d t u :
          ℝ) * logDiscr_3 B) J z

def CardCondition_23 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (InrCarrierCarrier N q d (kappa5 N t)) ≤ kappa22 N q d t u ∧ Fintype.card (InrCarrierCarrier_2 N q d (kappa5 N
        t)) ≤ kappa22 N q d t u ∧
    d + 1 ≤ kappa22 N q d t u ∧ kappa10 N q t + 1 ≤ kappa22 N q d t u ∧ (∀ j ≤ d, arithmeticRoth_6 N q d t u j ≤ kappa22 N q d
        t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ :
        ℤ) (jjImpl : ℕ)
      (j₁ j₂ : Fin N) (x : InrCarrierCarrier_2 N q d (kappa5 N t)),
      (mvPolynomialInProof_40 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x).totalDegree ≤ kappa22 N q d t u

def NumberFieldMatrixCondition_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ logDiscr_3 B

end ExplicitBounds.SubspaceTheorem
