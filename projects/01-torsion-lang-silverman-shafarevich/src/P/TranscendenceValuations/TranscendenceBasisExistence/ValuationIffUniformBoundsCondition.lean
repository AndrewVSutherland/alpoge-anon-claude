import P.TranscendenceValuations.TaylorEmbeddings.ArtinLSeries
import P.TranscendenceValuations.TrdegIntermediateFields.IdealMvPolynomialBaseDenData

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set
open DynamicalSetting (AlgebraicClosureCarrier)
def IsAlgClosedMvPolynomialCondition_2 : Prop := UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => NumberFieldHeightOneSpectrum k K → LeadInlCarrier F j → ∀ (σ ι : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (z : σ → K) D (x : ι → K) m c g, IntermediateFieldCharZeroCondition k K →
  subringInProof_4 (k := F) (j ∘ z) D → TwoFamGenSymData D m (fun O => ht (j ∘ x) O ^ c) g → g ∈ span F (range j)
def ValuationSubringMvPolynomial_2 : Prop := UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => IntermediateFieldCharZeroCondition k K → IntermediateFieldCharZeroCondition k F → NumberFieldHeightOneSpectrum k K → LeadInlCarrier F j → ∀ (τ σ : Type) [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ]
  (valuationSubringRatFunc_4 : ValuationSubring F) (u : τ → F) i (z : σ → K), IsTranscendenceBasisValuation k valuationSubringRatFunc_4 u i → IooCarrierCondition valuationSubringRatFunc_4 (u i) → IsTranscendenceBasis k z → ∃ O : ValuationSubring L, O.comap (algebraMap F L) = valuationSubringRatFunc_4 ∧
    IsTranscendenceBasisValuation k O (Sum.elim (algebraMap F L ∘ u) (j ∘ z)) (.inl i) ∧ IooCarrierCondition O (algebraMap F L (u i)) ∧
    ∀ (ι : Type) [Fintype ι] (a : ι → F) (f : ι → K), LinearIndependent k f → O.valuation (∑ l, a l • j (f l)) = valueGroupInProof O (algebraMap F L ∘ a)
def IntermediateFieldGeneralType_3 : Prop := UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => ∀ [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → IntermediateFieldCharZeroCondition k F → NumberFieldHeightOneSpectrum k F → IntermediateFieldCharZeroCondition k K → NumberFieldHeightOneSpectrum k K → LeadInlCarrier F j →
  ∀ W : IntermediateField F L, GeneralType F W → ∃ C : IntermediateField k K, W = adjoin F (j '' C)
def SubmoduleIsAlgClosedCondition : Prop := MatrixIsHomogeneousCondition → RelativeInequalityAtValuation → RelativeInequalityAtCardCondition → MvPolynomialCardCondition → MatrixLogAddSubgroupCondition → NumberFieldSubfieldCondition → MvPolynomialEvalCondition_4 → IsAlgClosedMvPolynomialCondition_2 → ValuationSubringMvPolynomial_2 → submoduleInProof_70 → IntermediateFieldGeneralType_3
def IsAlgClosedCharZeroCondition_4 : Prop := UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → IntermediateFieldCharZeroCondition k K → LeadInlCarrier F j → ∀ W : IntermediateField F L, GeneralType F W → ∃ C : IntermediateField k K, W = adjoin F (j '' C)
def IsAlgClosedSubmoduleCondition_3 : Prop := MatrixLogAddSubgroupCondition → SubringContainsSpecialLinear_2 → IntermediateFieldGeneralType_3 → IsAlgClosedCharZeroCondition_4
def IsAlgClosedSubmoduleCondition : Prop := CharZeroCondition_5 fun k K _ _ _ => IsAlgClosed k → IntermediateFieldCharZeroCondition k K → ∃ V : Submodule k K, V.FG ∧ ∀ W : IntermediateField k K, GeneralType k W →
  ∃ E ≤ V, W = adjoin k {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'}
def GeneralPositionBoundedDegree_2 : Prop := MatrixIsHomogeneousCondition → MvPolynomialEvalCondition_4 → GeneralPosition.BoundedDegreeImpl → IsAlgClosedSubmoduleCondition
def IsAlgClosedGeneralTypeCondition : Prop := GeneralTypeIsAlgebraicCondition → MatrixLogAddSubgroupCondition → ElimAlgebraMapCondition → IsAlgClosedSubmoduleCondition → IsAlgClosedCharZeroCondition_4 → IntermediateFieldEncardCondition
def IsAlgClosedGeneralTypeCondition_2 : Prop := CharZeroCondition_5 fun k W _ _ _ => IsAlgClosed k → GeneralType k W → Finite (W ≃ₐ[k] W)
def ValuationIffUniformBoundsCondition_2 : Prop := MatrixIsHomogeneousCondition → GeneralTypeIsAlgebraicCondition → MatrixLogAddSubgroupCondition → MatrixDerivationCondition_2 → SubringIsAlgebraicCondition → IsAlgClosedGeneralTypeCondition_2
def ValuationIffUniformBoundsCondition : Prop := GeneralTypeIsAlgebraicCondition → IntermediateFieldEncardCondition → IsAlgClosedGeneralTypeCondition_2 → IdealMvPolynomialBaseDenData
theorem integrableOnGtRel (vEqZero : MatrixIsHomogeneousCondition) (valuationIff : RelativeInequalityAtValuation) (uniformBounds_2 : RelativeInequalityAtCardCondition) (rel : MvPolynomialCardCondition) (sub : GeneralTypeIsAlgebraicCondition) (evalEqSum : MatrixLogAddSubgroupCondition) (pow : NumberFieldSubfieldCondition) (fin : MvPolynomialEvalCondition_4) (totalDegreeIffEval : SubringContainsSpecialLinear_2) (vec : MatrixDerivationCondition_2) (colIdentity : submoduleInProof_70) (evalEqZero_3 : ElimAlgebraMapCondition) (uniformBounds_3 : SubringIsAlgebraicCondition) (b : GeneralPosition.BoundedDegreeImpl)
    (den : IsAlgClosedMvPolynomialCondition_2) (valuationBound_15 : ValuationSubringMvPolynomial_2) (tendstoGtAtTop : SubmoduleIsAlgClosedCondition) (r : IsAlgClosedSubmoduleCondition_3) (ambientImpl_2 : GeneralPositionBoundedDegree_2) (uniformBounds_18 : IsAlgClosedGeneralTypeCondition) (uniformBounds_36 : ValuationIffUniformBoundsCondition_2) (map : ValuationIffUniformBoundsCondition) : IntermediateFieldEncardCondition ∧ IdealMvPolynomialBaseDenData :=
  have s := uniformBounds_18 sub evalEqSum evalEqZero_3 (ambientImpl_2 vEqZero fin b) (r evalEqSum totalDegreeIffEval (tendstoGtAtTop vEqZero valuationIff uniformBounds_2 rel evalEqSum pow fin den valuationBound_15 colIdentity))
  ⟨s, map sub s (uniformBounds_36 vEqZero sub evalEqSum vec uniformBounds_3)⟩
end UniformBounds
