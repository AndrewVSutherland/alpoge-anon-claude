import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldMvPolynomialCondition2

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport mvPolynomialSupport_3 zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

def NumberFieldMaxCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ normFinrank x ∧ normFinrank x ≤ varLocalHeight x ∧ normFinrank (x * y) ≤ normFinrank x + normFinrank y

def MvPolynomialCondition_3 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (mvPolynomialSupport n k : ℝ) * τ l ≤ zilberPinkHeightsIdentity n k τ l ∧ zilberPinkHeightsIdentity n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : ArithmeticCarrier ι Unit s, 0 ≤ mvPolynomialInProof_70 (s := s) n k τ u l ∧ mvPolynomialInProof_70 (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, mvPolynomialInProof_70 (s := s) n k τ u (inrInProof j () 1) = zilberPinkHeightsIdentity n k τ (u j) * subgroupInProof_14 n k

def NumberFieldCondition_30 : Prop := NumberFieldMaxCondition → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J →
  (∀ j < s, g j ≤ traceEqMul k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ arithmeticAllDegreesForm_3 s z u M ∧ normFinrank (z (u j)) ≤ mvPolynomialSupport_2 k * J / 4 ∧
    0 ≤ inrAevalIff_2 k γ j ∧ inrAevalIff_2 k γ j + 1 / (traceEqMul k : ℝ) ≤ g j * (normFinrank (z (u j)) / (mvPolynomialSupport_2 k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  arithmeticAllDegreesForm_3 s z u M ≠ 0 ∧ normFinrank (arithmeticAllDegreesForm_3 s z u M) ≤ traceEqMul k * (mvPolynomialSupport_2 k * J)

def NumberFieldPrimeCondition_22 : Prop := NumberFieldLogCondition → ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  sizeMvPolynomial ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (mvPolynomialSupport_2 k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (traceEqMul k : ℝ) * (Q' + 1) * Real.log q ≤ mvPolynomialSupport_2 k * J ∧ Real.log q ≤ mvPolynomialSupport_3 k * J ∧
    Q' * Real.log q ≤ mvPolynomialSupport_2 k * J ∧ Q' * Real.log (3 + finrankExp_2 F) ≤ mvPolynomialSupport_2 k * J

def NumberFieldPrimeCondition_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ mvPolynomialSupport_3 k * J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, inlInr_20 (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤ mvPolynomialInProof_70 (s := s) n k τ u (Sum.inl l) * (mvPolynomialSupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 (s := s) n k q J z u c (Sum.inl l)) - inlInr_20 (s := s) n k q J τ z u (Sum.inl l) * Real.log q) ≤
      mvPolynomialSupport_2 k * J) ∧
  inlInr_20 (s := s) n k q J τ z u aevalIff_5 * Real.log q ≤ mvPolynomialInProof_70 (s := s) n k τ u aevalIff_5 * (mvPolynomialSupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 (s := s) n k q J z u c aevalIff_5) - inlInr_20 (s := s) n k q J τ z u aevalIff_5 * Real.log q) ≤ mvPolynomialSupport_2 k * J

def NumberFieldPrimeCondition_14 : Prop := NumberFieldMaxCondition → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ mvPolynomialSupport_3 k * J → Q' * Real.log q ≤ mvPolynomialSupport_2 k * J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    inlInr_20 (s := s) n k q J τ z u (inrInProof j () a) * Real.log q ≤ mvPolynomialInProof_70 (s := s) n k τ u (inrInProof j () a) * (mvPolynomialSupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 (s := s) n k q J z u c (inrInProof j () a)) - inlInr_20 (s := s) n k q J τ z u (inrInProof j () a) * Real.log q) ≤
      mvPolynomialSupport_2 k * J

def NumberFieldPrimeCondition_10 : Prop := NumberFieldMaxCondition → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ mvPolynomialSupport_3 k * J → Q' * Real.log q ≤ mvPolynomialSupport_2 k * J → Q' * Real.log (3 + finrankExp_2 F) ≤ mvPolynomialSupport_2 k * J →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (logMvPolynomial n k q J + eeInProof q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ finrankExp_2 F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    inlInr_20 (s := s) n k q J τ z u (inrInProof j () a) * Real.log q ≤ mvPolynomialInProof_70 (s := s) n k τ u (inrInProof j () a) * (mvPolynomialSupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 (s := s) n k q J z u c (inrInProof j () a)) - inlInr_20 (s := s) n k q J τ z u (inrInProof j () a) * Real.log q) ≤
      mvPolynomialSupport_2 k * J

def NumberFieldMvPolynomialCondition_73 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (AevalIdentitySubmoduleSystem Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J → Q' + 1 ≤ AevalIdentitySubmoduleSystem →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, TotalDegreeCoeffCondition k AevalIdentitySubmoduleSystem J (ρ i)) →
  ∀ i : ArithmeticCarrier_3 κ Unit s, TotalDegreeCoeffCondition (traceEqMul k) Q' (mvPolynomialSupport_2 k * J) (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u i)

def NumberFieldMvPolynomialCondition_50 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : ArithmeticCarrier_3 κ Unit s,
    aeval (fun l => (inlInr_19 n k q J z u c l : F) / (q : F) ^ inlInr_20 n k q J τ z u l) (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, inlInr_19 n k q J z u c (arithmeticAllDegreesForm_6 (ι := ι) s j) = z (u j)

def MvPolynomialCondition_24 : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R') (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (mvPolynomialInProof_76 (s := s) w E U) = mvPolynomialInProof_76 (s := s) w E (MvPolynomial.map σ U)

def NumberFieldMvPolynomialCondition_70 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ supportSup_2 n k τ ρ i) ∧
    supportSup_2 n k τ ρ i ≤ (n + 1) * k ^ 3

end Arithmetic.AllDegreesForm.WeightedHomogenization
