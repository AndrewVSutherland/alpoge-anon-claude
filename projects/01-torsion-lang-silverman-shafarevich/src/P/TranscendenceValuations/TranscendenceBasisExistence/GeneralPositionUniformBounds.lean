import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin
import P.TranscendenceValuations.CurvePlaces.CutOutInWeight

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ValuationHeightToolkit Set
def ValuationSubringIsTranscendence : Prop := BGtPrimePrimeSetoidData fun k Ω L _ _ _ _ _ _ => ∀ (S τ κ : Type) [Field S] [Algebra k S] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), IntermediateFieldCharZeroCondition k L →
  IsTranscendenceBasis k t → IsTranscendenceBasisValuation k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  GeneralType (adjoin k (range s)) S → GeneralType Ω L
def IsAlgClosedCharZeroCondition_19 : Prop := UpdateSubringCondition → GeneralTypeIsAlgebraicCondition → SubringContainsSpecialLinear_2 → SubringMatrixCondition_3 → ValuationSubringIsTranscendence
def IsAlgClosedCharZeroCondition_14 : Prop := GeneralTypeIsAlgebraicCondition → ValuationSubringIsTranscendence → IntermediateFieldTrdegCondition
def IsAlgClosedCharZeroCondition_5 (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], p k
def ElimAlgebraMapCondition : Prop := IsAlgClosedCharZeroCondition_5 fun k _ => ∀ (L ι ν μ : Type) [Field L] [Algebra k L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ colLeSpan k c,
  ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (finiteIndexInProof : ν → L'), s ∉ colLeSpan k c' → colLeSpan k (Sum.elim c ξ) ≤ colLeSpan k (Sum.elim (algebraMap _ L' ∘ c') finiteIndexInProof) →
    (∀ x : ν → k, colLeSpan k (Sum.elim c ξ) ≤ colLeSpan k (Sum.elim c' x) → colLeSpan k finiteIndexInProof ≤ colLeSpan k x) → GeneralType k (adjoin k (range (finiteIndexInProof ∘ e))) →
    GeneralType (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
def CharZeroIsAlgClosedCondition_103 : Prop := BGtPrimePrimeSetoidData fun Ω F L _ _ _ _ _ _ => ∀ [CharZero Ω], IsAlgClosed F → MvPolynomialAevalCondition ℚ Ω → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ colLeSpan F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ colLeSpan F ξ ≤ colLeSpan F x ∧ P ∉ colLeSpan F x) → ∀ W : IntermediateField F L, GeneralType F W → W = ⊥
def GeneralPositionUniformCondition : Prop := GeneralTypeIsAlgebraicCondition → CharZeroIsAlgClosedCondition_103 → ElimAlgebraMapCondition → GeneralPosition.UniformImpl
def GeneralPositionCutOutInWeight : Prop := IsAlgClosedCharZeroCondition_5 fun k _ => ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ GeneralPosition.CutOutInWeight B Z
def GeneralPositionUniformCondition_2 : Prop := GeneralPositionCutOutInWeight → GeneralPosition.UniformImpl → GeneralPosition.UniformlyEncardCondition
def GeneralPositionCountCondition_2 : Prop := GeneralPosition.UniformlyEncardCondition → GeneralPosition.CountImpl
def GeneralPositionUniformCondition_3 : Prop := (GeneralPosition.UniformImpl → UniformImpl) ∧ (GeneralPosition.UniformlyEncardCondition → UniformlyEncardCondition) ∧ (GeneralPosition.CountImpl → CountImpl)
def GeneralPositionUniformBounds : Prop := MatrixIsHomogeneousCondition → GeneralTypeIsAlgebraicCondition → SubringContainsSpecialLinear_2 → MatrixLogAddSubgroupCondition → GeneralTypeCardCondition → GeneralTypeCardCondition_2 → ElimAlgebraMapCondition → GeneralPositionCutOutInWeight → GeneralPosition.MvPolynomialIdealCondition_2
theorem quantitativeGeneralPosition (g : GeneralTypeIntermediateField ∧ GeneralTypeIntermediateField_2) (uniformBounds : UpdateSubringCondition) (sub : GeneralTypeIsAlgebraicCondition) (totalDegreeIffEval : SubringContainsSpecialLinear_2) (l : SubringMatrixCondition_3) (prodEqZero : IsAlgClosedCharZeroCondition_19) (isFractionRingRingEquivOfRingEquiv : IsAlgClosedCharZeroCondition_14) (evalEqZero_3 : ValuationSubringIsTranscendence → ElimAlgebraMapCondition) (rangeIdentity_21 : CharZeroIsAlgClosedCondition_103) (filterEqOne : GeneralPositionUniformCondition)
    (comp : GeneralPositionCutOutInWeight) (evalEqFderiv : GeneralPositionUniformCondition_2) (logLeFinrank : GeneralPositionCountCondition_2) (q : GeneralPositionUniformCondition_3) (hyp : CountUniformBoundsCondition) (valuationBound_20 : GT.ForAllDataPolynomialCondition) : QuantitativeImpl ∧ GeneralPosition.QuantitativeImpl :=
  have k := prodEqZero uniformBounds sub totalDegreeIffEval l
  have u := filterEqOne sub rangeIdentity_21 (evalEqZero_3 k)
  have c := evalEqFderiv comp u
  ⟨⟨⟨g.1, g.2, isFractionRingRingEquivOfRingEquiv sub k⟩, q.1 u, q.2.1 c, q.2.2 (logLeFinrank c), hyp valuationBound_20 sub (q.2.2 (logLeFinrank c))⟩, u, c, logLeFinrank c⟩
end UniformBounds
