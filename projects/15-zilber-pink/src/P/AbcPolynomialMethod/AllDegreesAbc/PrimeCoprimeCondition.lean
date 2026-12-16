import P.AbcPolynomialMethod.AllDegreesAbc.RelativeLogHeight

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

def CardMvPolynomialCondition_4 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : WittVectorSubfieldCarrier p) (z' : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p), m * z' aevalIff_5 = 1 →
    SubmoduleSubfieldSubfieldCondition p n s (traceEqMul k) z' (relativeLogHeightImpl n k τ E ρ u) (arithmeticAllDegreesForm_6 s) g (mvPolynomialInProof_70 n k τ u) (inrAevalIff_2 k γ) →
    SubmoduleSubfieldSubfieldCondition p n s k (fun l => m ^ zilberPinkHeightsIdentity n k τ l * z' (Sum.inl l)) ρ u g τ γ

def PrimeCoprimeCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : WittVectorSubfieldCarrier p)

end Arithmetic.AllDegreesForm.WeightedHomogenization
