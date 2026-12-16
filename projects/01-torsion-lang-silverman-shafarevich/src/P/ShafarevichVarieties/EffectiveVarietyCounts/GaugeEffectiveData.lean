import P.ShafarevichVarieties.GeneralTypeCase.CharZeroIsAlgClosureCondition

noncomputable section

open MvPolynomial EffectiveDefinability.subalgebraInProof_5 SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E ProjectiveVarieties.B

namespace ProjectiveVarieties.C

def ProjectiveVarietiesCondition_40 : Prop := SubmoduleCharZeroCondition fun Γ _ _ _ _ G => ∀ n d m e, PrimrecPredEncCondition Γ n → PrimrecPredEncCondition Γ d → PrimrecPredEncCondition Γ m → PrimrecPredEncCondition Γ e →
  (MatrixPderivGtNotAndCases Γ fun z => TotalDegreeEvalCondition (e z) (G z)) ∧ MatrixPderivGtNotAndCases Γ fun z => IsHomogeneousEvalCondition_6 (n z) (d z) (m z) (e z) (G z)

def ProjectiveVarietiesCondition_49 : Prop := SubalgebraEndCondition fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), PrimrecPredEncCondition Γ E →
  PrimrecPredEncCondition Γ b → PrimrecPredEncCondition Γ p → MatrixMvPolynomialCondition Γ y → MatrixMvPolynomialCondition Γ τ → MatrixPderivGtNotAndCases Γ fun a => EffectiveFormCondition_3 (E a) (b a) (y a) (τ a)

def ProjectiveVarietiesCondition_27 : Prop := ValuationSubringIsTranscendenc fun Γ D k => ∀ (p : Γ.α → ℕ) (τ : ∀ z, Fin (p z) → ℂ), PrimrecPredEncCondition Γ p → MatrixMvPolynomialCondition Γ τ →
  MatrixPderivGtNotAndCases Γ fun z => SubalgebraEffectiveFormCondition (D z).n (k z) (D z).G (D z).y (τ z)

structure ConductorGenConditionEffectiveData : Prop extends RingsProductRootAdaptData, SizedSizedTransferSearchData where
  effectiveInProof_7 : InfiniteIdealCondition
  conductor : IntermediateFieldAdjoinCondition_5
  shafarevichVarietiesIffRoot : ProjectiveVarietiesCondition_6
  genCondition : GenCondition
  effectiveInProof_13 : IsHomogeneousSubringCondition
  effectiveInProof_12 : NumberFieldMatrixCondition_23
  effectiveInProof_14 : NumberFieldIdealCondition_5
  effectiveInProof_5 : ComputableMonotoneCondition_2
  effectiveInProof_10 : NumberFieldHeightCondition_4
  effectiveInProof_6 : CharZeroDerivationCondition_7
  effectiveInProof : CharZeroIsHomogeneousCondition_2
  effectiveInProof_2 : CharZeroInrBoundCondition
  idealIdentity_8 : CharZeroTrdegCondition
  effectiveInProof_11 : NumberFieldIsAlgClosureCondition_3
  injectiveMvPolynomial : ValuationMvPolynomialCondition_2
  effectiveInProof_8 : GenValuationSubringCondition
  traceDual : SmoothHypersurfaces.NumberFieldIsIntegralCondition
  hull : SmoothHypersurfaces.PlaceSubmoduleCondition
  level : UniformPoints.GeneralPositionImpl.BoundedDegreeImpl
  maps : UniformPoints.GeneralPositionImpl.IdealMvPolynomialBaseDenData

structure EffectiveData : Prop extends LogPairUnpairMoreSearchData where
  effectiveInProof_4 : MvPolynomialCoeffCondition
  effectiveInProof_3 : MatrixMvPolynomialCondition_4
  effectiveInProof_9 : ProjectiveVarietiesCondition_24

structure GaugeEffectiveData : Prop where
  gauge : ConductorGenConditionEffectiveData → ProjectiveVarietiesCondition_2
  hMap_87 : ConductorGenConditionEffectiveData → ProjectiveVarietiesCondition_2 → GeneralTypeCondition
  dualInProof_17 : ConductorGenConditionEffectiveData → GenElimCondition_2
  hMap_80 : ConductorGenConditionEffectiveData → ProjectiveVarietiesCondition_2 → GenElimCondition_2 → GenGeneralTypeCondition
  hMap_99 : ConductorGenConditionEffectiveData → GenIsPrimeCondition
  effectiveData_2 : EffectiveData → ProjectiveVarietiesCondition_40
  effectiveData_4 : EffectiveData → ProjectiveVarietiesCondition_49
  effectiveData : EffectiveData → ProjectiveVarietiesCondition_27
  effectiveData_7 : EffectiveData → ProjectiveVarietiesCondition_40 → ProjectiveVarietiesCondition_49 → ProjectiveVarietiesCondition_27 → ProjectiveVarietiesCondition_13 IsHomogeneousCondition_4
  hMap_160 : ConductorGenConditionEffectiveData → CharZeroAlgebraicIndependent_9 → CharZeroAdjoinCondition_7
  hMap_244 : ConductorGenConditionEffectiveData → ProjectiveVarietiesCondition_21
  hMap_192 : ConductorGenConditionEffectiveData → CharZeroAbsoluteValueCondition_9
  hMap_101 : ConductorGenConditionEffectiveData → CharZeroAlgebraicClosureCondition_4
  hMap_136 : ConductorGenConditionEffectiveData → NumberFieldFinrankCondition_84
  hMap_85 : ConductorGenConditionEffectiveData → ValuationSubringCondition_6
  hMap_200 : ConductorGenConditionEffectiveData → CharZeroAlgebraicClosureCondition_2 → GeneralTypeCondition → GenIsPrimeCondition → CharZeroAdjoinCondition_7 → ProjectiveVarietiesCondition_21 → CharZeroAlgebraicClosureCondition_4 → ValuationSubringCondition_6 → E.SubMonotoneRelRelMapData IsHomogeneousCondition_4
  computableCondition_61 : ConductorGenConditionEffectiveData → GenGeneralTypeCondition → GenIsPrimeCondition → ProjectiveVarietiesCondition_21 → ComputableNumberFieldCondition_14 → NumberFieldFinrankCondition_84 → ValuationSubringCondition_6 → ComputableCondition_4 IsHomogeneousCondition_4 → NumberFieldFinrankCondition_85
  hMap_100 : ConductorGenConditionEffectiveData → NumberFieldHeightOneSpectrum_13
  hMap_116 : ConductorGenConditionEffectiveData → NumberFieldFinrankCondition_85 → NumberFieldHeightOneSpectrum_13 → IdealBirationalCaseCondition
  hMap_125 : ConductorGenConditionEffectiveData → IdealBirationalCaseCondition → IdealCardCondition_2
  hMap_106 : ConductorGenConditionEffectiveData → IdealAlgebraicClosureCondition
  hMap_141 : ConductorGenConditionEffectiveData → NumberFieldIsAlgClosureCondition_4
  hMap_91 : ConductorGenConditionEffectiveData → CharZeroIsAlgClosureCondition
  effective : ConductorGenConditionEffectiveData → IdealBirationalCaseCondition → IdealCardCondition_2 → IdealAlgebraicClosureCondition → NumberFieldIsAlgClosureCondition_4 → CharZeroIsAlgClosureCondition → ComputableSizedCondition_2.ComputableNumberFieldCondition
  inst : ConductorGenConditionEffectiveData → ComputableSizedCondition_2.CharZeroIdealCondition_2

theorem schemeSettingTop (o : ConductorGenConditionEffectiveData) (f : EffectiveData) (q : GaugeEffectiveData) (starIdentity_2 : E.ComputableConditionCondition) (effectiveInProof_15 : CharZeroAlgebraicClosureCondition_2) (effectiveInProof_16 : CharZeroAlgebraicIndependent_9)
    (effectiveInProof_17 : ComputableNumberFieldCondition_14) : ComputableSizedCondition_2.ComputableNumberFieldCondition :=
  have hGaugeIdentity := q.gauge o
  have hEffective_12 := q.hMap_87 o hGaugeIdentity
  have hDualIdentity_10 := q.dualInProof_17 o
  have hEffective_3 := q.hMap_80 o hGaugeIdentity hDualIdentity_10
  have hEffective_13 := q.hMap_99 o
  have hEffectiveDataIdentity_3 := q.effectiveData_2 f
  have hEffectiveDataIdentity_2 := q.effectiveData_4 f
  have hEffectiveDataIdentity := q.effectiveData f
  have hEffectiveDataIdentity_4 := q.effectiveData_7 f hEffectiveDataIdentity_3 hEffectiveDataIdentity_2 hEffectiveDataIdentity
  have hEffective_9 := q.hMap_160 o effectiveInProof_16
  have hEffective_5 := q.hMap_244 o
  have hEffective_15 := q.hMap_101 o
  have hEffective := q.hMap_136 o
  have hEffective_11 := q.hMap_85 o
  have hEffective_14 := q.hMap_200 o effectiveInProof_15 hEffective_12 hEffective_13 hEffective_9 hEffective_5 hEffective_15 hEffective_11
  have hStarIdentityIdentity := starIdentity_2 _ hEffectiveDataIdentity_4 hEffective_14
  have hComputableConditionIdentity_2 := q.computableCondition_61 o hEffective_3 hEffective_13 hEffective_5 effectiveInProof_17 hEffective hEffective_11 hStarIdentityIdentity
  have hEffective_2 := q.hMap_100 o
  have hEffective_8 := q.hMap_116 o hComputableConditionIdentity_2 hEffective_2
  have hEffective_6 := q.hMap_125 o hEffective_8
  have hEffective_7 := q.hMap_106 o
  have hEffective_10 := q.hMap_141 o
  have hEffective_4 := q.hMap_91 o
  have hEffectiveIdentity_7 := q.effective o hEffective_8 hEffective_6 hEffective_7 hEffective_10 hEffective_4
  hEffectiveIdentity_7

end ProjectiveVarieties.C
