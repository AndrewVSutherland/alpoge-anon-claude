import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.CurvePlaces.CoeffConditionUniformPointsCondition
import P.TranscendenceValuations.EffectiveIdealMembership.LiminfIsProbabilityMeasure

set_option autoImplicit false
noncomputable section
namespace UniformPoints
open MvPolynomial IntermediateField Set GT
open UniformBounds (FrameElimCondition_2 IsAlgClosedCharZeroCondition_5)
open UniformBounds.GeneralPosition (CutOutInWeight points)
open SmoothHypersurfaces.EffectiveFormImpl (affineHeightIdeal)
def MvPolynomialCardCondition_2 (k : Type) [Field k] (σ C : ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w, Fintype.card ι + Fintype.card κ ≤ σ →
  (∀ a, (q a).totalDegree ≤ σ) → w.totalDegree ≤ σ → subgroupInProof_32.LiminfLimUnderTheory.Bd C ((· ∘ π) '' subgroupInProof_32.LiminfLimUnderTheory.ZsImpl q w)
def ComputableUniformlyCondition : Prop := affineHeightIdeal (MvPolynomialCardCondition_2 ℂ)
def ComputableUniformlyCondition_4 : Prop := affineHeightIdeal fun σ C => IsAlgClosedCharZeroCondition_5 fun k _ => MvPolynomialCardCondition_2 k σ C
def ComputableUniformlyCondition_2 : Prop := ComputableUniformlyCondition → ComputableUniformlyCondition_4
def MeasureNNRealCondition_2 : Prop := ComputableUniformlyCondition_4 → IntermediateFieldGeneralType
def ComputableUniformlyCondition_3 : Prop := ∀ μ : ℕ → ℕ, Computable μ → UniformlyImpl fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ ∃ e ≤ B, σ ≤ e ∧ CutOutInWeight e Z ∧ ¬ DominatesImpl (μ e) Z
def UniformUniformBoundsCondition_2 : Prop := IntermediateFieldGeneralType → UniformImpl → ComputableUniformlyCondition_3
def UniformBoundsSubringCondition : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => UniformBounds.NumberFieldHeightOneSpectrum k K → ∀ m > 0, UniformBounds.subringInProof k K m → ∀ w ≥ (Fintype.card σ + 2) * (m + 1) ^ 2, UniformBounds.AdjoinDerivationCondition k (UniformBounds.ratFuncSubmodule D w : Set K)
def CutOutInWeightDominatesCondition : Prop := affineHeightIdeal fun σ C => IsAlgClosedCharZeroCondition_5 fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), CutOutInWeight σ X → ValuationSubringFintyCondition σ X → DominatesImpl C X
def UniformUniformBoundsCondition : Prop := CutOutInWeightDominatesCondition → UniformImpl → ComputableUniformlyCondition_3 → UniformlyEncardCondition_3 ∧ UniformlyEncardCondition_2
def UniformBoundsGeneralPosition_3 : Prop := UniformBounds.GeneralPosition.BoundedDegreeImpl → CoeffCondition
def UniformCmpCondition : Prop := UniformImpl → ComputableIccCondition
theorem cardLePow_13 (u : UniformImpl) (cmp : IntermediateFieldGeneralType) (elimConditionIff_2 : UniformUniformBoundsCondition_2) (bne : CutOutInWeightDominatesCondition) (uniformPoints_10 : UniformUniformBoundsCondition) (uniformPoints_73 : UniformBoundsGeneralPosition_3) (b : UniformBounds.GeneralPosition.BoundedDegreeImpl) (valuationLtOne_6 : UniformCmpCondition) : CoeffConditionUniformPointsCondition :=
  have l := uniformPoints_10 bne u (elimConditionIff_2 cmp u)
  ⟨l.1, l.2, uniformPoints_73 b, valuationLtOne_6 u⟩
end UniformPoints
