import P.AbcPolynomialMethod.SubspaceTheoremEstimates.NumberFieldMatrixCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeCharPCondition3
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeInfinitePlaceCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeCharPCondition2
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def subfieldInProof_9 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    Pt p (InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin
        d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => aevalIdentity p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => m) (ResidueGeometry.PrimeFieldClosure p) (l, x.2))
    (mvPolynomialInProof_40 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x.1)

def subfieldInProof_14 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    Pt p (Fin N) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5
      N t) × Fin d => m)
    (a b) * aevalIdentity p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => m) (ResidueGeometry.PrimeFieldClosure p) (InrCarrierCarrier.y b j, i)

def subfieldInProof_24 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => m) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N
        t) × Fin d => m :=
  grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t *
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => m) (subfieldInProof_14 p N q d t m i a) P

def matrixWittVector (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (ResidueGeometry.PrimeFieldClosure p)) :=
  ((B f).map (σ i))⁻¹
end

def subfieldInProof_40 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 :=
  grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (∏ i : Fin d, X (InrCarrierCarrier.maxLeRange, i) ^ kappa12 N q d t * X (InrCarrierCarrier.g, i) ^ kappa16 N q
          d t)

def subfieldInProof_60 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (h : Fin d → MvPolynomial (Fin 2)
    (ResidueGeometry.PrimeFieldClosure p)) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 :=
  grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (∏ i : Fin d, aeval ![X (InrCarrierCarrier.a, i), X (InrCarrierCarrier.comapIdentity, i)] (h i))

def arithmeticRoth_15 (N q d t : ℕ) : ℕ :=
  (kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + kappa15 N q t + kappa20 N q t + 4) ^ 4

def arithmeticRoth_22 (N q d t u : ℕ) : ℕ := kappa22 N q d t u / 2

def PrimeWittVectorCondition_29 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
      Fin N => kappa10 N q t + 1)
    (γ : ℝ), P ∈ submoduleDep_2 p _ _ 1 γ → γ ≤ kappa14 N q d t →
    (∀ f j, ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N (matrixWittVector p N q d σ B i
        f)) P ∈
      submoduleDep_3 p _ _ (valuationLtOne_2 {j}) (kappa9 N q t * kappa12 N q d t)) →
    ∃ R' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1,
      R' ∈ submoduleDep p _ _ 1 (arithmeticRoth_15 N q d t) ∧ R' ∈ submoduleDep p _ _ (fun x => inlInr_10 N q d t c h' x.1) (arithmeticRoth_5 N
          q d t u h' 0 / d) ∧
      subfieldInProof_24 p N q d t (kappa10 N q t + 1) i a P - R' ∈
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) * submoduleDep p _ _ 1 (arithmeticRoth_15 N q d t)

def PrimeWittVectorCondition_26 : Prop :=
  PrimeCharPCondition_110 → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact
      p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
      Fin N => kappa10 N q t + 1)
    (γ : ℝ), P ∈ submoduleDep_2 p _ _ 1 γ → γ ≤ kappa14 N q d t →
    (∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5 N t) →
      ev (ResidueGeometry.PrimeFieldClosure p) _ (aevalIdentitySucc p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N e)
          (ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N (matrixWittVector p N q d σ B i
              f)) P) ∈
        submoduleInProof_130 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N ((kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) *
            kappa12 N q d t +
          (kappa10 N q t + 1) * (kappa5 N t + 1))) →
    subfieldInProof_24 p N q d t (kappa10 N q t + 1) i a P ∈
      (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.existsMatrixTrace, i)) ^ kappa12 N q d t} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) * submoduleDep p _ _ 1 (arithmeticRoth_15 N q d t)

def PrimeWittVectorCondition_20 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N),
    jjImpl ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ kappa16 N q d t) ∧
    subfieldInProof_40 p N q d t * subfieldInProof_60 p N q d t h ∈
      (submoduleSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvPolynomialInProof_40 N q d t R B finiteIndexInProof_15 M M₀ jjImpl
          j₁ j₂)
          (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) 1 ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) *
        submoduleDep p _ _ 1 (arithmeticRoth_22 N q d t u)

def PrimeWittVectorCondition_10 : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector
      p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (x : InrCarrierCarrier_2 N q d (kappa5 N t)) (i : Fin d), 1 ≤ kappa22 N q d t u →
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (map ((iterateFrobenius (ResidueGeometry.PrimeFieldClosure p) p (kappa10 N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (mvPolynomialInProof_40 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x))) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))

def ArithmeticRothCondition_21 : Prop :=
  PrimeCharPCondition_145 → PrimeCharPCondition_110 → PrimeCharPCondition_45 → PrimeCharPCondition_85 → PrimeWittVectorCondition_10
      → PrimeWittVectorCondition_29 → PrimeWittVectorCondition_26 →
      PrimeWittVectorCondition_20

def ArithmeticRothCondition_26 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (kappa12 N q d t + kappa16 N q d t) : ℕ) +
        4 * (kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) + kappa16 N q d t + 2) ≤ arithmeticRoth_22 N q d t u ∧
      2 * arithmeticRoth_22 N q d t u ≤ kappa22 N q d t u

def ArithmeticRothCondition_29 : Prop := PrimeWittVectorCondition_20 → PrimeInfinitePlaceCondition → ArithmeticRothCondition_26 → PrimeWittVectorCondition_10 → PrimeWittVectorCondition_12

end ExplicitBounds.SubspaceTheorem
