import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition
import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldLogFinrankCondition
import P.NumberFieldHouses.EffectiveCurveHeights.WeightInr

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

section
variable {ι κ : Type} {s : ℕ}

def mvPolynomialInProof_138 (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def mvPolynomialInProof_70 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : ArithmeticCarrier ι Unit s → ℝ := inlSubgroup n k τ (mvPolynomialInProof_138 u)

def arithmeticAllDegreesForm_6 (s : ℕ) (j : ℕ) : ArithmeticCarrier ι Unit s := inrAevalIff s j ()

def mvPolynomialInProof_76 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    MvPolynomial (ArithmeticCarrier ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (aevalIff_5 : ArithmeticCarrier ι Unit s)
      (E - Finsupp.weight w a))
    (U.coeff a)

def relativeLogHeightImpl {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R)
    (u : ℕ → ι) :
    ArithmeticCarrier_3 κ Unit s → MvPolynomial (ArithmeticCarrier ι Unit s) R
  | Sum.inl i => mvPolynomialInProof_76 (zilberPinkHeightsIdentity n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (inrInProof j f 0) * X (inrInProof j f 1),
      X (inrInProof j f 2) * X aevalIff_5 + X (inrInProof j f 3) * X (inrInProof j f 0) - 1] : Fin 2 →
          MvPolynomial (ArithmeticCarrier ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def eeInProof (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def arithmeticAllDegreesForm_3 (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def inlInr_19 (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : ArithmeticCarrier ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ eeInProof q (z (u j)),
      (q : 𝓞 F) ^ (logMvPolynomial n k q J + eeInProof q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def inlInr_20 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : ArithmeticCarrier ι Unit s → ℕ
  | Sum.inl l => logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ l
  | Sum.inr (Sum.inl _) => logMvPolynomial n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![eeInProof q (z (u j)), logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ (u j),
                                       eeInProof q (z (u j)) + 1,
      logMvPolynomial n k q J + 1] : Fin 4 → ℕ) a

def supportSup_2 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (zilberPinkHeightsIdentity n k τ) a
end Field

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

def finrankExp_2 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)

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
    0 ≤ inrAevalIff_2 k γ j ∧ inrAevalIff_2 k γ j + 1 / (traceEqMul k : ℝ) ≤ g j * (normFinrank (z (u j)) / (mvPolynomialSupport_2 k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  arithmeticAllDegreesForm_3 s z u M ≠ 0 ∧ normFinrank (arithmeticAllDegreesForm_3 s z u M) ≤ traceEqMul k * (mvPolynomialSupport_2 k * J)

def NumberFieldCardCondition_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (AevalIdentitySubmoduleSystem Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ AevalIdentitySubmoduleSystem → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, TotalDegreeCoeffCondition k AevalIdentitySubmoduleSystem J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : ArithmeticCarrier_3 κ Unit s, TotalDegreeCoeffCondition (traceEqMul k) Q' (mvPolynomialSupport_2 k * J) (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u i) ∧
    aeval (fun l => (inlInr_19 n k q J z u c l : F) / (q : F) ^ inlInr_20 n k q J τ z u l)
        (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, inlInr_19 n k q J z u c (arithmeticAllDegreesForm_6 (ι := ι) s j) = z (u j)

def NumberFieldMvPolynomialCondition_33 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : ArithmeticCarrier_3 κ Unit s, MvPolynomial.map σ (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u i) =
      relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ supportSup_2 n k τ ρ i) ∧
    supportSup_2 n k τ ρ i ≤ (n + 1) * k ^ 3

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

def CardMvPolynomialCondition_4 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : WittVectorSubfieldCarrier p) (z' : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p), m * z' aevalIff_5 = 1 →
    SubmoduleSubfieldSubfieldCondition p n s (traceEqMul k) z' (relativeLogHeightImpl n k τ E ρ u) (arithmeticAllDegreesForm_6 s) g (mvPolynomialInProof_70 n k τ u) (inrAevalIff_2 k γ) →
    SubmoduleSubfieldSubfieldCondition p n s k (fun l => m ^ zilberPinkHeightsIdentity n k τ l * z' (Sum.inl l)) ρ u g τ γ

def PrimeCoprimeCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : WittVectorSubfieldCarrier p)

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

theorem arithmeticAllDegreesForm_29 (h : NumberFieldInfinitePlaceCondition) : NumberFieldInfinitePlaceCondition_31 :=
  fun F _ _ a u hu => h F a u hu

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end
