import P.AbcPolynomialMethod.AllDegreesAbc.RelativeLogHeight

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

def finrankExp_2 (F : Type) [Field F] [NumberField F] : ℝ := 2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)

def NumberFieldInfinitePlaceCondition_31 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ finrankExp_2 F * w (u : F)

def CardMvPolynomialCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ mvPolynomialInProof_70 (s := s) n k τ u l ∧ mvPolynomialInProof_70 (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ traceEqMul k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ arithmeticAllDegreesForm_3 s z u M ∧ normFinrank (z (u j)) ≤ mvPolynomialSupport_2 k * J / 4 ∧
    0 ≤ inrAevalIff_2 k γ j ∧ inrAevalIff_2 k γ j + 1 / (traceEqMul k : ℝ) ≤ g j * (normFinrank (z (u j)) / (mvPolynomialSupport_2 k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  arithmeticAllDegreesForm_3 s z u M ≠ 0 ∧ normFinrank (arithmeticAllDegreesForm_3 s z u M) ≤ traceEqMul k * (mvPolynomialSupport_2 k * J)

def NumberFieldCardCondition_16 : Prop := NumberFieldLogCondition → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    sizeMvPolynomial ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (mvPolynomialSupport_2 k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (logMvPolynomial n k q J + eeInProof q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ finrankExp_2 F * w (z (u j) : F)) →
  (∀ l : ArithmeticCarrier ι Unit s, inlInr_20 n k q J τ z u l * Real.log q ≤ mvPolynomialInProof_70 n k τ u l * (mvPolynomialSupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 n k q J z u c l) - inlInr_20 n k q J τ z u l * Real.log q) ≤ mvPolynomialSupport_2 k * J) ∧
  (traceEqMul k : ℝ) * (Q' + 1) * Real.log q ≤ mvPolynomialSupport_2 k * J

def NumberFieldCardCondition_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (AevalIdentitySubmoduleSystem Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ AevalIdentitySubmoduleSystem → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, TotalDegreeCoeffCondition k AevalIdentitySubmoduleSystem J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : ArithmeticCarrier_3 κ Unit s, TotalDegreeCoeffCondition (traceEqMul k) Q' (mvPolynomialSupport_2 k * J) (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u i) ∧
    aeval (fun l => (inlInr_19 n k q J z u c l : F) / (q : F) ^ inlInr_20 n k q J τ z u l) (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, inlInr_19 n k q J z u c (arithmeticAllDegreesForm_6 (ι := ι) s j) = z (u j)

def NumberFieldMvPolynomialCondition_33 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : ArithmeticCarrier_3 κ Unit s, MvPolynomial.map σ (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u i) =
      relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ supportSup_2 n k τ ρ i) ∧
    supportSup_2 n k τ ρ i ≤ (n + 1) * k ^ 3

end Arithmetic.AllDegreesForm.WeightedHomogenization
