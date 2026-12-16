module
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.InrInl3
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic

def submoduleSubfield_41 (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (m k : ℕ) (ρ : InrCarrierCarrier_3 N q d → MvPolynomial (InrCarrier N q d) R)
    (τ : InrCarrier N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => m) :=
  null (ι := InrCarrier N q d × Fin d) (κ := InrCarrierCarrier_3 N q d × Fin d) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => aevalIdentity p (fun _ : InrCarrier N q d × Fin d => m) (ResidueGeometry.PrimeFieldClosure p) (l, x.2)) (ρ x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, grpOver p _ _ (X (comapIdentity_10 j, i))) ^ g j)

def PrimeWittVectorCondition_41 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], traceEqMul N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    jjImpl ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    grpOver p _ (ResidueGeometry.PrimeFieldClosure p)
            (∏ i, X (InrCarrier.maxLeRange, i) ^ logInProof_18 N q d t * X (InrCarrier.g, i) ^ logInProof_53 N q d t * X (InrCarrier.comapIdentity, i) ^ ex i) ∈
      submoduleSubfield_41 p N q d σ (logInProof_21 N q t + 1) (traceEqMul N q d t u)
        (mvPolynomialInProof_194 R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (logInProof_5 N q d t) (toFunInvFun_3 N q t) (mvPolynomialSupport N q t)) (inlInr_65 N q d t c h') (logInProof_89 N q d t u h')
        (logInProof_49 N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def normComapIdentity_2 {N q d : ℕ} (z : InrCarrier N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z InrCarrier.maxLeRange) * Algebra.norm ℤ (z InrCarrier.g) * Algebra.norm ℤ (z InrCarrier.comapIdentity) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure MatrixRelEvalFinitePlaceData (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ)
    (jjImpl : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : InrCarrier N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (mvPolynomialInProof_194 (𝓞 F) B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (logInProof_5 N q d t) (toFunInvFun_3 N q t) (mvPolynomialSupport N q t) x) = 0
  coeff : ∀ x a, modularFormCard.varLocalHeight ((mvPolynomialInProof_194 (𝓞 F) B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (logInProof_5 N q d t) (toFunInvFun_3 N q t) (mvPolynomialSupport N q t) x).coeff a) ≤ o
  size : ∀ l, modularFormCard.varLocalHeight (z l) ≤ inlInr_65 N q d t c h' l * J
  weight : ∀ l, inlInr_65 N q d t c h' l ≤ traceEqMul N q d t u
  cbImpl : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  valuationNeZeroIffLe : jjImpl ≤ d
  valueNeZero_11 : j₁ ≠ j₂
  mvPolynomialIffValuation : ∀ j ≤ d, intLogHeight (Algebra.norm ℤ (z (comapIdentity_10 j))) ≤ (traceEqMul N q d t u : ℝ) * J ∧ 0 ≤ logInProof_89 N q d t u h' j ∧
    logInProof_89 N q d t u h' j + 1 / (traceEqMul N q d t u : ℝ) ≤ logInProof_49 N q d t u j * (intLogHeight (Algebra.norm ℤ (z (comapIdentity_10 j))) / J)
  ne : normComapIdentity_2 z B M M₀ ≠ 0
  small : intLogHeight (normComapIdentity_2 z B M M₀) ≤ (traceEqMul N q d t u : ℝ) * J
end Field

def NumberFieldFinrankCondition_298 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (infinitePlaceInProof_42 : InfinitePlace F → Fin q) (submoduleZMod_2 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (arithmeticRoth_3 B (infinitePlaceInProof_42 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (arithmeticRoth_3 B (submoduleZMod_2 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * logDiscr_6 T B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < affineHeight ξ →
    ∃ (z : InrCarrier N q d → 𝓞 F) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), MatrixRelEvalFinitePlaceData N q d t u B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ c' h' ((cF N q d t u : ℝ) * logDiscr_6 T B) J z

def CardMatrixCondition_3 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (InrCarrier N q d) ≤ traceEqMul N q d t u ∧ Fintype.card (InrCarrierCarrier_3 N q d) ≤ traceEqMul N q d t u ∧
    d + 1 ≤ traceEqMul N q d t u ∧ logInProof_21 N q t + 1 ≤ traceEqMul N q d t u ∧ (∀ j ≤ d, logInProof_49 N q d t u j ≤ traceEqMul N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ)
      (j₁ j₂ : Fin N) (x : InrCarrierCarrier_3 N q d),
      (mvPolynomialInProof_194 R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (logInProof_5 N q d t) (toFunInvFun_3 N q t) (mvPolynomialSupport N q t) x).totalDegree ≤ traceEqMul N q d t u

def NumberFieldFinitePlaceCondition_58 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (T : Finset (FinitePlace F))
    (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ logDiscr_6 T B

end Arithmetic.Roth.Subspace
