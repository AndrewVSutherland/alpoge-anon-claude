import P.AbcPolynomialMethod.TowerConstants.SubgroupElim
import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
open Arithmetic.E

variable [CardNatAbsCondition]

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def MaxSubgroupCondition (x : CardZModCondition ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eCImpl k / k ≤ maxSubgroup x l ∧ (maxSubgroup x l : ℝ) ≤ τ l + eCImpl k / k + 3 / CardNatAbsCondition.sz k) ∧
  (∀ i : Fin s, γ i + 2 * eCImpl k ≤ subEvalIdentity x i)

open Classical in
def FilterExpCondition_3 (x : CardZModCondition ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i) + mvPolynomialBound k s (i + 1) * eCImpl k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) ≤ mvPolynomialBound k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def CardSubgroupElimCondition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ φ n s k →
  k < CardNatAbsCondition.sz k ∧ ∀ x : CardZModCondition ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArithmeticBoundConditionCondition

def CardCondition_14 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (natIdealIdentity_2 : ℕ → φ → ℝ),
      (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ natIdealIdentity_2 j f ∧ natIdealIdentity_2 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * natIdealIdentity_2 j f) →
    ∃ x : CardZModCondition ι φ s k, MaxSubgroupCondition x g τ γ ∧ FilterExpCondition_3 x (fun i f => natIdealIdentity_2 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (CardNatAbsCondition.sz k : ℝ) ≤ natIdealIdentity_2 i f)

def CardPrimeCondition_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    MaxSubgroupCondition x g τ γ → (CardNatAbsCondition.sz k : ℝ) ≤ N →
        ∀ (i : Fin s) (m : ℕ) (P : Fin m → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)),
    (m : ℝ) ≤ mvPolynomialBound k s (i + 1) * N → (∀ a, P a ∈ submoduleDep p _ _ 1 k ⊓ submoduleDep p _ _ τ (γ i)) →
    ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s),
        R ∈ submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
      (∏ a, supIdentity (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        submoduleDep_6 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (fun l => (subgroupInProof_25 κ x i l : ℝ))
                (intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i) * N)

def SubgroupElimCondition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : CardZModCondition ι φ s k), 1 ≤ k →
  ∀ l, (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1

end Arithmetic.ConstantTuple.RuleSystem
