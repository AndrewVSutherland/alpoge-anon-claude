import P.AbcPolynomialMethod.SubspaceTheoremEstimates.CardMatrixCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeCharPCondition3
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeInfinitePlaceCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.NcardConditionCondition

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def subfieldInProof_17 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    Pt p (InrCarrierCarrier_3 N q d × Fin d) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => aevalIdentity p (fun _ : InrCarrier N q d × Fin d => m) (ResidueGeometry.PrimeFieldClosure p) (l, x.2))
    (mvPolynomialInProof_102 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x.1)

def subfieldInProof_37 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    Pt p (Fin N) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
      InrCarrier N q d × Fin d => m)
    (a b) * aevalIdentity p (fun _ : InrCarrier N q d × Fin d => m) (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y b j, i)

def subfieldInProof_10 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => m) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
        InrCarrier N q d × Fin d => m :=
  grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.maxLeRange, i)) ^ explicitBounds_8 N q d t *
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => m) (subfieldInProof_37 p N q d m i a) P

def matrixWittVector_2 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (ResidueGeometry.PrimeFieldClosure p)) :=
  ((B f).map (σ i))⁻¹
end

def subfieldInProof_31 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1 :=
  grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (∏ i : Fin d, X (InrCarrier.maxLeRange, i) ^ explicitBounds_8 N q d t * X (InrCarrier.g, i) ^ explicitBounds_25 N q d t)

def subfieldInProof_99 (p : ℕ) [Fact p.Prime] (N q d t : ℕ)
    (h : Fin d → MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1 :=
  grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (∏ i : Fin d, aeval ![X (InrCarrier.a, i), X (InrCarrier.comapIdentity, i)] (h i))

def explicitBounds_35 (N q d t : ℕ) : ℕ :=
  (explicitBounds_8 N q d t * (eD N q d t + 1) + explicitBounds_27 N q d t + explicitBounds_21 N q t + explicitBounds_22 N q t + 4) ^ 4

def explicitBounds_46 (N q d t u : ℕ) : ℕ := primeWittVector N q d t u / 2

def PrimeWittVectorCondition_38 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], primeWittVector N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
      (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => explicitBounds_10 N q t + 1)
    (γ : ℝ), P ∈ submoduleDep_2 p _ _ 1 γ → γ ≤ explicitBounds_27 N q d t →
    (∀ f j, ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t) N
        (matrixWittVector_2 p N q d σ B i f)) P ∈
      submoduleDep_3 p _ _ (valuationLtOne_2 {j}) (kappa9 N q t * explicitBounds_8 N q d t)) →
    ∃ R' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1,
      R' ∈ submoduleDep p _ _ 1 (explicitBounds_35 N q d t) ∧ R' ∈ submoduleDep p _ _ (fun x => inlInr_25 N q d t c h' x.1)
          (explicitBounds_19 N q d t u h' 0 / d) ∧
      subfieldInProof_10 p N q d t (explicitBounds_10 N q t + 1) i a P - R' ∈
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) * submoduleDep p _ _ 1 (explicitBounds_35 N q d t)

def PrimeWittVectorCondition_40 : Prop :=
  MatrixLinearIndependentCondition_3 → PrimeCharPCondition_45 → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime],
      primeWittVector N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
      (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => explicitBounds_10 N q t + 1)
    (γ : ℝ), P ∈ submoduleDep_2 p _ _ 1 γ → γ ≤ explicitBounds_27 N q d t →
    (∀ f j, ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t) N
        (matrixWittVector_2 p N q d σ B i f)) P ∈
      submoduleDep_3 p _ _ (valuationLtOne_2 {j}) (kappa9 N q t * explicitBounds_8 N q d t + 1)) →
    subfieldInProof_10 p N q d t (explicitBounds_10 N q t + 1) i a P ∈
      (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.existsMatrixTrace, i)) ^ explicitBounds_8 N q d t} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))) * submoduleDep p _ _ 1 (explicitBounds_35 N q d t)

def PrimeWittVectorCondition_42 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], primeWittVector N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    jjImpl ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ explicitBounds_25 N q d t) ∧
    subfieldInProof_31 p N q d t * subfieldInProof_99 p N q d t h ∈
      (submoduleSubfield_21 p N q d σ (explicitBounds_10 N q t + 1) (primeWittVector N q d t u) (mvPolynomialInProof_102 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂)
          (inlInr_25 N q d t c h') (explicitBounds_19 N q d t u h') (explicitBounds_18 N q d t u) 1 ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))) *
        submoduleDep p _ _ 1 (explicitBounds_46 N q d t u)

def PrimeWittVectorCondition_24 : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
      (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (x : InrCarrierCarrier_3 N q d) (i : Fin d), 1 ≤ primeWittVector N q d t u →
    grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (map ((iterateFrobenius (ResidueGeometry.PrimeFieldClosure p) p (explicitBounds_10 N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (mvPolynomialInProof_102 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x))) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
        (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))

def ExplicitBoundsCondition_30 : Prop :=
  PrimeCharPCondition_106 → MatrixLinearIndependentCondition_3 → PrimeCharPCondition_45 → PrimeCharPCondition_85 → PrimeWittVectorCondition_24 → PrimeWittVectorCondition_38 →
      PrimeWittVectorCondition_40 → PrimeWittVectorCondition_42

def ExplicitBoundsCondition_31 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (explicitBounds_8 N q d t + explicitBounds_25 N q d t) : ℕ) +
        4 * (explicitBounds_30 N q d t u (d + 1) + explicitBounds_31 N q d t u (d + 1) + explicitBounds_25 N q d t + 2) ≤ explicitBounds_46 N q d t u ∧
      2 * explicitBounds_46 N q d t u ≤ primeWittVector N q d t u

def ExplicitBoundsCondition_16 : Prop := PrimeWittVectorCondition_42 → PrimeInfinitePlaceCondition → ExplicitBoundsCondition_31 → PrimeWittVectorCondition_24 → PrimeWittVectorCondition_21

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
