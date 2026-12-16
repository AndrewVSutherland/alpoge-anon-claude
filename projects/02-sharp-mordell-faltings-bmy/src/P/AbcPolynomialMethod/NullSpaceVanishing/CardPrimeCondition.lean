import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticAllDegreesFormCondition2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def CardPrimeCondition_4 : Prop := PrimeDepCondition_7 → PrimeDepCondition_4 → ArithmeticAllDegreesFormCondition → ConstantSizeCIntermediateField → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (x : CardZModCondition ι Unit s k) (N : ℝ) (dp : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → FilterExpCondition_3 x dq →
    E.RulesSumCondition (subgroupElim_2 ι κ Unit n s k x) (evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)) dp (1 / (constantSizeC k : ℝ)) →
    ∀ i : Fin s, evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl) (submoduleSubgroup_2 κ n i) (subgroupElim κ n x i) ≤ arithmeticConstantTuple k s i / constantSizeC k

def CardPrimeCondition_5 : Prop := PrimeDepCondition_7 → PrimeDepCondition_12 → PrimeDepCondition_4 → ArithmeticAllDegreesFormCondition → CardPrimeCondition → CardPrimeCondition_4 → ConstantSizeCIntermediateField → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι Unit s k) (N : ℝ)
    (dp : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → FilterExpCondition_3 x dq →
    E.RulesSumCondition (subgroupElim_2 ι κ Unit n s k x) (evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)) dp (1 / (constantSizeC k : ℝ)) →
    MaxSubgroupCondition x (fun j _ => g j) τ γ → SubmoduleSubfieldSubfieldCondition p n s k z ρ pl g τ γ

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
