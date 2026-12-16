import P.TranscendenceValuations.ValuationHeightBounds.OverAlgebraicClosure
import P.TranscendenceValuations.TrdegIntermediateFields.SubfieldCountableCondition
import P.TranscendenceValuations.CurvePlaces.IsAlgClosedCharZeroCondition
import P.TranscendenceValuations.TranscendenceBasisExistence.ValuationIffUniformBoundsCondition

set_option autoImplicit false
noncomputable section
namespace UniformPoints.S
open MvPolynomial IntermediateField Set GT Module
open UniformBounds (IsAlgClosedCharZeroCondition_5 CharZeroCondition_5 UniformBoundsCondition_2 IntermediateFieldCharZeroCondition LeadInlCarrier)
open UniformBounds.GeneralPosition (CutOutInWeight)
open ValuationHeightToolkit (colLeSpan)
open Fintype (card)
def MvPolynomialAdjoinCondition_2 : Prop := CharZeroCondition_5 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) (g : ι → MvPolynomial ι k) δ, adjoin k (range x) = ⊤ → (∀ i, (g i).totalDegree ≤ δ) →
  (AlgebraicIndependent k fun i => aeval x (g i)) → finrank (adjoin k (range fun i => aeval x (g i))) K ≤ (δ + 1) ^ card ι
def ContainsSpecialLinearCardCondition_2 : Prop := IsAlgClosedCharZeroCondition_5 fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → let X := {x : ι → k | ∀ A ∈ T, eval x A = 0}
  {x ∈ X | ∃ q, eval x q ≠ 0 ∧ ∀ x' ∈ X, eval x' q ≠ 0 → x' = x}.encard ≤ ((δ + 1) ^ card ι : ℕ)
def MvPolynomialTotalDegreeCondition_31 : Prop := IsAlgClosedCharZeroCondition_5 fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → ∃ 𝒵 : Set (Set (ι → k)), 𝒵.encard ≤ ((2 * δ + 4) ^ card ι : ℕ) ∧
  ⋃₀ 𝒵 = {x | ∀ A ∈ T, eval x A = 0} ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred univ Z
def UniformBoundsGeneralPosition_2 (p : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (N : ℕ), ℕ → (Fin N → L) → Prop) : Prop := IsAlgClosedCharZeroCondition_5 fun k _ => ∀ (L : Type) [Field L] [Algebra k L] N δ (X : Set (Fin N → k)) (ξ : Fin N → L),
  CutOutInWeight δ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → p k L N δ ξ
def totalDegreeGt_2 (k : Type) {L σ : Type} [Field k] [Field L] [Algebra k L] (w : Option σ → L) : ℕ := (minpoly (adjoin k (range (w ∘ some))) (w none)).natDegree
def MvPolynomialAevalCondition_13 : Prop := UniformBoundsGeneralPosition_2 fun k _ _ _ _ N δ ξ => ∀ c ≥ δ, ∀ (σ : Type) [Fintype σ] (a : Option σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k), let w := fun o => aeval ξ (a o) / aeval ξ b
  (∀ o, (a o).totalDegree ≤ c) → b.totalDegree ≤ c → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent k w →
    ∃ R, colLeSpan k w = Ideal.span {R} ∧ R.degreeOf none = totalDegreeGt_2 k w ∧ R.totalDegree ≤ (N + 1) * (c + 2) ^ N
def GeneralTypeIsTranscendenceBasis : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → UniformBoundsGeneralPosition_2 fun k L _ _ _ N δ ξ => ∀ (W : Type) [Field W] [Algebra k W], GeneralType k W → Nonempty (W →ₐ[k] L) → ∃ d ≤ N, ∃ w : Option (Fin d) → W,
  IsTranscendenceBasis k (w ∘ some) ∧ adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Option (Fin d) → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
    (∀ o, (a o).totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16)) ∧ b.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ b ≠ 0 ∧ ∀ o, j (w o) = aeval ξ (a o) / aeval ξ b
def rtImpl {k L ρ σ : Type} [Field k] [Field L] [Algebra k L] [Fintype ρ] (β : ρ → L) (c : Option σ → ρ → k) (o : σ) : L := (∑ l, c (some o) l • β l) / ∑ l, c none l • β l
def IsAlgClosedAdjoinCondition : Prop := UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → IntermediateFieldCharZeroCondition k K → LeadInlCarrier F j → ∀ (π ρ σ : Type) [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → K) (i : Option (Option σ) → ρ → π) (p : π → k) (η : π → F),
  let w := rtImpl β fun o l => p (i o l); let w' : Option σ → L := rtImpl (j ∘ β) fun o l => η (i o l); adjoin k (range η) = ⊤ → colLeSpan k η ≤ colLeSpan k p → ∑ l, p (i none l) • β l ≠ 0 → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent F w' → totalDegreeGt_2 F w' ≤ totalDegreeGt_2 k w →
    GeneralType k (adjoin k (range w)) → GeneralType F (adjoin F (range w'))
def MvPolynomialDynamicalSetting : Prop := IsAlgClosedCharZeroCondition_5 fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => rtImpl β fun o l => p (i o l); IntermediateFieldCharZeroCondition k L → DynamicalSetting.Irred univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) →
    ((fun p => adjoin k (range (w p))) '' {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ totalDegreeGt_2 k (w p) ∧
      GeneralType k (adjoin k (range (w p)))}).Subsingleton
def subalgebraPowerSeries : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → UniformBoundsGeneralPosition_2 fun k L _ _ _ N δ _ => {W : IntermediateField k L | GeneralType k W}.encard ≤ (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24) : ℕ)
def TM : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → UniformBounds.IdealMvPolynomialBaseDenData → subalgebraPowerSeries → IsTranscendenceBasisAtTopTheory.IsAlgClosedCharZeroCondition_6
def submoduleSize : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → IsTranscendenceBasisAtTopTheory.IsAlgClosedCharZeroCondition_6 → IsTranscendenceBasisAtTopTheory.IsAlgClosedCharZeroCondition_15
end UniformPoints.S
