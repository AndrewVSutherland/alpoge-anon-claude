import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition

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

def mvPolynomialInProof_76 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) : MvPolynomial (ArithmeticCarrier ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (aevalIff_5 : ArithmeticCarrier ι Unit s) (E - Finsupp.weight w a))
    (U.coeff a)

def relativeLogHeightImpl {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) :
    ArithmeticCarrier_3 κ Unit s → MvPolynomial (ArithmeticCarrier ι Unit s) R
  | Sum.inl i => mvPolynomialInProof_76 (zilberPinkHeightsIdentity n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (inrInProof j f 0) * X (inrInProof j f 1),
      X (inrInProof j f 2) * X aevalIff_5 + X (inrInProof j f 3) * X (inrInProof j f 0) - 1] : Fin 2 → MvPolynomial (ArithmeticCarrier ι Unit s) R) a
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
  | Sum.inr (Sum.inr ((j, _), a)) => (![eeInProof q (z (u j)), logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ (u j), eeInProof q (z (u j)) + 1,
      logMvPolynomial n k q J + 1] : Fin 4 → ℕ) a

def supportSup_2 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (zilberPinkHeightsIdentity n k τ) a
end Field

end Arithmetic.AllDegreesForm.WeightedHomogenization
