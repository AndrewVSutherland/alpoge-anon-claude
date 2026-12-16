import P.ShafarevichVarieties.ComputableSearch.DiscrComputable
import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.ComputableSearch.NumberFieldIsGaloisCondition
import P.ShafarevichVarieties.ComputableSearch.RingsPatchesGlobalData

noncomputable section

open MvPolynomial EffectiveDefinability.subalgebraInProof_5 SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl

namespace ProjectiveVarieties.E

abbrev TotalDegreeCondition (Γ : EncArrTopEncData) (Z : Γ.α → Set ℂ) : Prop := mvPolynomialInProof_2 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}

abbrev filterInProof (Γ : EncArrTopEncData) {J V : Γ.α → Type} [∀ a, subalgebraEnd_2 (J a)] [∀ a, subalgebraEnd_2 (V a)] (G : ∀ a, J a → MvPolynomial (V a) ℂ) : Prop :=
  TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2

def SubmoduleCharZeroCondition (Φ : ∀ (Γ : EncArrTopEncData) (J : Γ.α → Type) [∀ a, subalgebraEnd_2 (J a)] [∀ a, Fintype (J a)] (N : Γ.α → ℕ)
    (_ : ∀ a, J a → AddSubmonoidSubmoduleCarrier (N a) ℂ), Prop) : Prop := SubalgebraEndCondition fun Γ J _ _ => ∀ N G, PrimrecPredEncCondition Γ N → filterInProof Γ G → Φ Γ J N G

def MvPolynomialCoeffCondition : Prop := (SubalgebraEndCondition fun Γ V _ _ => (∀ y : ∀ a, V a → ℂ, MatrixMvPolynomialCondition Γ y → TotalDegreeCondition Γ fun a => existsNeZeroInjective (y a)) ∧
    ∀ Z (q : ∀ a, MvPolynomial (V a) ℂ) b, TotalDegreeCondition Γ Z → TotalDegreeMatrixCondition Γ q → PrimrecPredEncCondition Γ b → (MatrixPderivGtNotAndCases Γ fun a => ∀ α, (q a).coeff α ∈ Z a) ∧
      (MatrixPderivGtNotAndCases Γ fun a => subalgebraInProof (Z a) (b a) (q a)) ∧ (MatrixPderivGtNotAndCases Γ fun a => (q a).IsHomogeneous (b a)) ∧ MatrixPderivGtNotAndCases Γ fun a => q a = 0) ∧
  (SubmoduleCharZeroCondition fun Γ _ _ _ _ H => ∀ Z b f, TotalDegreeCondition Γ Z → PrimrecPredEncCondition Γ b → TotalDegreeMatrixCondition Γ f → MatrixPderivGtNotAndCases Γ fun a => SubalgebraCondition (Z a) (b a) (H a) (f a)) ∧
  SubalgebraEndCondition fun Γ J _ _ => ∀ (N b : Γ.α → ℕ) (P : ∀ a, (J a → AddSubmonoidSubmoduleCarrier (N a) ℂ) → Prop), PrimrecPredEncCondition Γ N → PrimrecPredEncCondition Γ b →
    (∀ Δ σ (q : ∀ z, J (σ z) → AddSubmonoidSubmoduleCarrier (N (σ z)) ℂ), EncPrimrecCondition Γ Δ σ → filterInProof Δ q → MatrixPderivGtNotAndCases Δ fun z => P (σ z) (q z)) →
      MatrixPderivGtNotAndCases Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q

def MatrixMvPolynomialCondition_4 : Prop := (SubalgebraEndCondition fun Γ V _ _ => (∀ i : ∀ a, V a, Dt Γ i → TotalDegreeMatrixCondition Γ fun a => X (i a)) ∧
    (∀ t, matrixInProof_24 Γ t → TotalDegreeMatrixCondition Γ fun a => (C (t a) : MvPolynomial (V a) ℂ)) ∧ (∀ f g : ∀ a, MvPolynomial (V a) ℂ, TotalDegreeMatrixCondition Γ f → TotalDegreeMatrixCondition Γ g →
      (TotalDegreeMatrixCondition Γ fun a => f a + g a) ∧ (TotalDegreeMatrixCondition Γ fun a => f a * g a) ∧ (TotalDegreeMatrixCondition Γ fun a => f a - g a) ∧
        (∀ k, PrimrecPredEncCondition Γ k → TotalDegreeMatrixCondition Γ fun a => f a ^ k a) ∧ ∀ x, MatrixMvPolynomialCondition Γ x → matrixInProof_24 Γ fun a => eval (x a) (f a)) ∧
    (∀ (p : Γ.α → ℕ) (M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ), PrimrecPredEncCondition Γ p → filterInProof Γ M →
      TotalDegreeMatrixCondition Γ fun a => (Matrix.of fun i j => M a (i, j)).det) ∧
    ∀ (J : Γ.α → Type) [∀ a, subalgebraEnd_2 (J a)] [∀ a, Fintype (J a)] (G : ∀ a, J a → MvPolynomial (V a) ℂ), PrimrecPrimrecRelCondition Γ J → filterInProof Γ G →
      (TotalDegreeMatrixCondition Γ fun a => ∑ j, G a j) ∧ (TotalDegreeMatrixCondition Γ fun a => ∏ j, G a j) ∧ (∀ f, TotalDegreeMatrixCondition Γ f → TotalDegreeMatrixCondition Γ fun a => aeval (G a) (f a)) ∧
      ∀ (J' : Γ.α → Type) [∀ a, subalgebraEnd_2 (J' a)] (G' : ∀ a, J' a → MvPolynomial (V a) ℂ), filterInProof Γ G' →
        filterInProof Γ fun a => Sum.elim (G a) (G' a)) ∧
  SubmoduleCharZeroCondition fun Γ _ _ _ _ G => (mvPolynomialInProof_2 Γ fun a => {x | Pt (G a) x}) ∧ ∀ c, PrimrecPredEncCondition Γ c → filterInProof Γ fun a => elimInProof_7 (c a) (G a)

def FilterInrGtCondition : Prop := ∀ (Γ : EncArrTopEncData) (s N : Γ.α → ℕ), PrimrecPredEncCondition Γ s → PrimrecPredEncCondition Γ N →
  (∀ G : ∀ a, Fin (s a + 1) → AddSubmonoidSubmoduleCarrier (N a) ℂ, filterInProof Γ G → TotalDegreeMatrixCondition Γ fun a => inrGt_2 (G a)) ∧ ∀ F : ∀ a, LieSubmoduleSubmoduleCondition_2 (s a) (N a) ℂ, TotalDegreeMatrixCondition Γ F →
    (∀ g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ, (MatrixMvPolynomialCondition Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2) →
      (TotalDegreeMatrixCondition Γ fun a => aevalInProof (g a) (F a)) ∧ TotalDegreeMatrixCondition Γ fun a => instMulActionInProof (g a) (F a)) ∧
    (∀ z, MatrixMvPolynomialCondition Γ z → TotalDegreeMatrixCondition Γ fun a => evalEqUniv (F a) (z a)) ∧ MatrixPderivGtNotAndCases Γ fun a => ∀ Y, instMulActionInProof Y (F a) = 0 → Y = 0

def ProjectiveVarietiesCondition_43 : Prop := SubmoduleCharZeroCondition fun Γ _ _ _ _ G => ∀ n a b e, PrimrecPredEncCondition Γ n → PrimrecPredEncCondition Γ a → PrimrecPredEncCondition Γ b → PrimrecPredEncCondition Γ e →
  MatrixPderivGtNotAndCases Γ fun z => IsHomogeneousEvalCondition_8 (n z) (a z) (b z) (e z) (G z)

def ProjectiveVarietiesCondition_24 : Prop := SubmoduleCharZeroCondition fun Γ _ _ _ _ G => ∀ c d e, PrimrecPredEncCondition Γ c → PrimrecPredEncCondition Γ d → PrimrecPredEncCondition Γ e →
  (MatrixPderivGtNotAndCases Γ fun z => EvalSubalgebraConditionCondition (c z) (d z) (e z) (G z)) ∧ MatrixPderivGtNotAndCases Γ fun z => IsHomogeneousEvalCondition_7 (d z) (e z) (G z)

def ProjectiveVarietiesCondition_48 : Prop := SubmoduleCharZeroCondition fun Γ _ _ _ _ G => ∀ Z n a b e e', TotalDegreeCondition Γ Z → PrimrecPredEncCondition Γ n → PrimrecPredEncCondition Γ a → PrimrecPredEncCondition Γ b → PrimrecPredEncCondition Γ e → PrimrecPredEncCondition Γ e' →
  MatrixPderivGtNotAndCases Γ fun z => ∃ γ, IsHomogeneousSubalgebraCondition_2 (Z z) (n z) (a z) (b z) (e z) (e' z) (G z) γ

def ProjectiveVarietiesCondition_41 : Prop := SubalgebraEndCondition fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), PrimrecPredEncCondition Γ E →
  PrimrecPredEncCondition Γ b → PrimrecPredEncCondition Γ p → MatrixMvPolynomialCondition Γ y → MatrixMvPolynomialCondition Γ τ → MatrixPderivGtNotAndCases Γ fun a => EffectiveFormInjectiveCondition_2 (E a) (b a) (y a) (τ a)

def ValuationSubringIsTranscendenc (Φ : ∀ (Γ : EncArrTopEncData) (_ : Γ.α → CardSubMembershipCondition) (_ : Γ.α → ℕ), Prop) : Prop := ∀ (Γ : EncArrTopEncData) (D : Γ.α → CardSubMembershipCondition) (k : Γ.α → ℕ),
  (PrimrecPredEncCondition Γ fun z => (D z).s) → (PrimrecPredEncCondition Γ fun z => (D z).N) → (PrimrecPredEncCondition Γ fun z => (D z).n) → (PrimrecPredEncCondition Γ fun z => (D z).d) →
  (PrimrecPredEncCondition Γ fun z => (D z).a) → (PrimrecPredEncCondition Γ fun z => (D z).b) → (PrimrecPredEncCondition Γ fun z => (D z).e) → (PrimrecPredEncCondition Γ fun z => (D z).T) → PrimrecPredEncCondition Γ k →
  (filterInProof Γ fun z => (D z).G) → (MatrixMvPolynomialCondition Γ fun z => (D z).y) →
  (MatrixMvPolynomialCondition Γ fun z (u : Fin (D z).N × Fin (D z).N) => (D z).g u.1 u.2) → Φ Γ D k

def ProjectiveVarietiesCondition_13 (P : CardSubMembershipCondition → ℕ → ℕ → Prop) : Prop := ValuationSubringIsTranscendenc fun Γ D k => ∀ E, PrimrecPredEncCondition Γ E → MatrixPderivGtNotAndCases Γ fun z => P (D z) (k z) (E z)

def ProjectiveVarietiesCondition_23 : Prop := ValuationSubringIsTranscendenc fun Γ D k => MatrixPderivGtNotAndCases Γ fun z => (D z).MatrixMvPolynomialMatrixZeroLocus (k z)

def InrGtCondition_5 : Prop := ValuationSubringIsTranscendenc fun Γ D k => MatrixPderivGtNotAndCases Γ fun z => CoeffMatrixCondition (existsNeZeroInjective (D z).y) (k z) (D z).e (inrGt_2 (D z).G)

def InrGtCondition_4 : Prop := ValuationSubringIsTranscendenc fun Γ D k => ∀ (p : Γ.α → ℕ) (τ : ∀ z, Fin (p z) → ℂ), PrimrecPredEncCondition Γ p → MatrixMvPolynomialCondition Γ τ →
  MatrixPderivGtNotAndCases Γ fun z => MatrixAlgCondition (k z) (inrGt_2 (D z).G) (D z).y (τ z)

def ComputableConditionCondition : Prop := ∀ P, ProjectiveVarietiesCondition_13 P → SubMonotoneRelRelMapData P → ComputableCondition_4 P

def ProjectiveVarietiesCondition_42 : Prop := (∀ a, 0 < a → ProjectiveVarietiesCondition_4 a 0) ∧ AddSubmonoidEtaleCoordinates ∧ ProjectiveVarieties.MvPolynomialIsHomogeneousCondition_6 ∧ CharZeroIntermediateFieldCondition_17

structure SizedSizedTransferSearchData : Prop where
  searchInProof : PrimrecFactorialCondition
  searchInProof_4 : MvPolynomialTotalDegreeCondition_9
  sized : SizedImpl
  transfer : HeightTransferImpl
  searchInProof_5 : CharZeroAbsoluteValueCondition_3
  searchInProof_6 : CharZeroValuationSubringCondition_20
  searchInProof_2 : SmoothHypersurfacesEffectiveForm
  cardMemIdeal : MvPolynomialIsHomogeneousCondition_41
  searchInProof_9 : NumberFieldAlgCondition
  searchInProof_13 : FreeNormedAddCommGroupCondition
  searchInProof_12 : NumberFieldIsGaloisCondition_26
  searchInProof_11 : NumberFieldHeightOneSpectrum_24
  searchInProof_8 : NumberFieldCardCondition_9

structure LogPairUnpairMoreSearchData : Prop extends SchemeBranchSmoothCurveIntegralData where
  log : EncArrCondition
  pairUnpair : PrimrecTopCondition
  more : GroundNumberFieldCondition_2
  searchInProof_3 : MatrixValCondition
  matrixCondition_39 : MatrixCondition_20
  searchInProof_10 : SubalgebraEndCondition_4
  searchInProof_7 : SmoothHypersurfacesEffectiveForm_2

structure ConductorLevelGenConditionSearchData : Prop where
  effectiveInProof_7 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → InfiniteIdealCondition
  hMap_84 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → CharZeroIntermediateFieldCondition_31
  conductor : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → InfiniteIdealCondition → CharZeroIntermediateFieldCondition_31 → IntermediateFieldAdjoinCondition_5
  level : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IntermediateFieldAdjoinCondition_5 → GenElimCondition
  shafarevichVarietiesIffRoot : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ProjectiveVarietiesCondition_6
  hMap_113 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → GenIsHomogeneousCondition
  genCondition : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → GenCondition
  irredGenCondition : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IrredImpl → GenElimCondition → ProjectiveVarietiesCondition_6 → GenIsHomogeneousCondition → GenCondition → IsHomogeneousCondition_2
  effectiveInProof_13 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → InfiniteIdealCondition → IsHomogeneousSubringCondition
  hMap_151 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ValuationSubringCondition_7
  hMap_142 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → InjectiveRangeCondition_5
  hMap_140 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → AtTopCondition_5
  effectiveInProof_4 : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition
  effectiveInProof_3 : LogPairUnpairMoreSearchData → MatrixMvPolynomialCondition_4
  hMap_147 : LogPairUnpairMoreSearchData → MatrixMvPolynomialCondition_4 → FilterInrGtCondition
  hMap_108 : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → ProjectiveVarietiesCondition_43
  effectiveInProof_9 : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → ProjectiveVarietiesCondition_24
  hMap_120 : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → FilterInrGtCondition → ProjectiveVarietiesCondition_43 → ProjectiveVarietiesCondition_24 → ProjectiveVarietiesCondition_23
  hMap_130 : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → FilterInrGtCondition → InrGtCondition_5
  hMap_131 : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → ProjectiveVarietiesCondition_48
  hMap_145 : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → FilterInrGtCondition → InrGtCondition_4
  hMap_165 : LogPairUnpairMoreSearchData → ProjectiveVarietiesCondition_41
  search : LogPairUnpairMoreSearchData → ComputableConditionCondition
  hMap_122 : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → FilterInrGtCondition → ProjectiveVarietiesCondition_13 DetInrGtCondition
  subalgebraCondition_4 : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → ProjectiveVarietiesCondition_23 → ProjectiveVarietiesCondition_48 → ProjectiveVarietiesCondition_13 SubalgebraCondition_7
  searchInProof_7 : LogPairUnpairMoreSearchData → ProjectiveVarietiesCondition_23 → InrGtCondition_5 → InrGtCondition_4 → ProjectiveVarietiesCondition_13 InrGtCondition_2 ∧ (ProjectiveVarietiesCondition_41 → ProjectiveVarietiesCondition_13 InrGtCondition_3)
  effectiveInProof_5 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ComputableMonotoneCondition_2
  hMap_172 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → SpaceAnalyticAtCondition → CharZeroIntermediateFieldCondition_29
  hMap_197 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ProjectiveVarietiesCondition_15
  hMap_164 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → CharZeroAbsoluteValueCondition_11
  effectiveInProof_10 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → NumberFieldHeightCondition_4
  hMap_107 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → SubMonotoneRelRelMapData DetInrGtCondition
  subalgebraCondition_3 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsHomogeneousCondition_2 → AtTopCondition_5 → SubMonotoneRelRelMapData SubalgebraCondition_7
  hMap_235 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsHomogeneousCondition_2 → ValuationSubringCondition_7 → ProjectiveVarietiesCondition_42 → SubMonotoneRelRelMapData InrGtCondition_2
  hMap_199 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsHomogeneousCondition_2 → ValuationSubringCondition_7 → CharZeroIntermediateFieldCondition_29 → ProjectiveVarietiesCondition_15 → CharZeroValuationSubringCondition_4 → SubMonotoneRelRelMapData InrGtCondition_3
  effectiveInProof_14 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → NumberFieldIdealCondition_5
  effectiveInProof_12 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → NumberFieldIdealCondition_5 → NumberFieldMatrixCondition_23
  normLePow : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → TendstoFinsetSumCondition
  hMap_115 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsHomogeneousSubringCondition → NumberFieldMatrixCondition_23 → TendstoFinsetSumCondition → CoeffFinrankCondition
  finrankCondition_3 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → FinrankCondition_2
  finrankConditionComputable_3 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsHomogeneousCondition_2 → CoeffFinrankCondition → FinrankCondition_2 → PrimrecNumberFieldCondition → ComputableCondition_4 InrGtCondition_2 → FinrankDiscrCondition_2
  finrankConditionComputable_2 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ComputableMonotoneCondition_2 → IsHomogeneousCondition_2 → CoeffFinrankCondition → FinrankCondition_2 → ProjectiveVarietiesCondition_15 → ComputableNumberFieldCondition_10 → ComputableCondition_4 InrGtCondition_3 → ComputableFinrankCondition
  detCondition_3 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsAlgClosedMatrixCondition → DetCondition_7
  detCondition_4 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → CharZeroValuationSubringCondition_14 → DetCondition_7 → ProjectiveVarietiesCondition_17
  computableCondition_14 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ComputableCondition_4 DetInrGtCondition → CoeffAevalCondition
  computableConditionSubalgebra : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IsHomogeneousCondition_2 → ComputableCondition_4 SubalgebraCondition_7 → CoeffFinrankCondition_2
  hMap_112 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → InjectiveRangeCondition_5 → CoeffFinrankCondition_2 → CoeffFinrankCondition_4
  hMap_81 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → InjectiveRangeCondition_5 → CoeffFinrankCondition_2 → CoeffFinrankCondition_3
  hMap_104 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → MatrixCoeffCondition
  hMap_134 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → CoeffAevalCondition → CoeffFinrankCondition_4 → MatrixCoeffCondition → FinrankDiscrCondition_4
  hMap_158 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ValuationSubringCondition_9 → ValuationSubringIdealCondition_4 → CoeffFinrankCondition_3 → AevalCoeffCondition_2
  hMap_188 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → NumberFieldIdealCondition_5 → NumberFieldFinrankCondition_121
  hMap_179 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ComputableMonotoneCondition_2 → MatrixCoeffCondition → FinrankDiscrCondition_4 → AevalCoeffCondition_2 → NumberFieldFinrankCondition_121 → ComputableFinrankCondition_2
  hValueEqZero_11 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ProjectiveVarietiesCondition_17 → FinrankDiscrCondition_2 → FinrankDiscrCondition_4 → FinrankDiscrCondition fun b _ _ => b = 0
  hLe_44 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ComputableMonotoneCondition_2 → ProjectiveVarietiesCondition_17 → MatrixCoeffCondition → ComputableFinrankCondition → ComputableFinrankCondition_2 → FinrankDiscrCondition fun b r σ => 0 < b ∧ r ≤ σ
  hMap_111 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → HeightOneSpectrumGoodReduction
  monotoneInProof_31 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → HeightOneSpectrumGoodReduction → ∀ ok, (∀ b r, Monotone (ok b r)) → FinrankDiscrCondition ok → NumberFieldHeightOneSpectrum_21 ok
  hMap_114 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → NumberFieldIdealCondition_10
  szpiroCount : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → NumberFieldIdealCondition_10 → ((NumberFieldHeightOneSpectrum_21 fun b _ _ => b = 0) → EffectiveCaseImpl.TorsionImpl) ∧ ((NumberFieldHeightOneSpectrum_21 fun b r σ => 0 < b ∧ r ≤ σ) → EffectiveCaseImpl.ProjectiveVarietiesCondition_9)

theorem torsionInProof (o : CramerGeneratesSolutionsGlobalData) (e : SizedSizedTransferSearchData) (f : LogPairUnpairMoreSearchData) (q : ConductorLevelGenConditionSearchData) (irredInProof_7 : IrredImpl) (searchInProof_15 : IsAlgClosedMatrixCondition)
    (searchInProof_16 : CharZeroValuationSubringCondition_14) (searchInProof_20 : ProjectiveVarietiesCondition_42) (searchInProof_19 : PrimrecNumberFieldCondition) : EffectiveCaseImpl.TorsionImpl :=
  have residueInProof := q.effectiveInProof_7 o e
  have hSearch_23 := q.hMap_84 o e
  have hConductorIdentity := q.conductor o e residueInProof hSearch_23
  have powLePowRight_3 := q.level o e hConductorIdentity
  have hSearch_17 := q.shafarevichVarietiesIffRoot o e
  have hSearch_18 := q.hMap_113 o e
  have hGenConditionIdentity := q.genCondition o e
  have hSearch_22 := q.irredGenCondition o e irredInProof_7 powLePowRight_3 hSearch_17 hSearch_18 hGenConditionIdentity
  have hEffectiveIdentity_3 := q.effectiveInProof_13 o e residueInProof
  have hSearch_4 := q.hMap_151 o e
  have hSearch := q.hMap_142 o e
  have hSearch_9 := q.hMap_140 o e
  have hEffectiveIdentity := q.effectiveInProof_4 f
  have hEffectiveIdentity_6 := q.effectiveInProof_3 f
  have hSearch_19 := q.hMap_147 f hEffectiveIdentity_6
  have hSearch_13 := q.hMap_108 f hEffectiveIdentity hEffectiveIdentity_6
  have hEffectiveIdentity_4 := q.effectiveInProof_9 f hEffectiveIdentity hEffectiveIdentity_6
  have hSearch_5 := q.hMap_120 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_19 hSearch_13 hEffectiveIdentity_4
  have hSearch_3 := q.hMap_130 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_19
  have hSearch_6 := q.hMap_131 f hEffectiveIdentity hEffectiveIdentity_6
  have hSearch_20 := q.hMap_145 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_19
  have hSearchIdentity := q.search f
  have hSearch_24 := q.hMap_122 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_19
  have hSubalgebraConditionIdentity := q.subalgebraCondition_4 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_5 hSearch_6
  have hSearchIdentity_2 := q.searchInProof_7 f hSearch_5 hSearch_3 hSearch_20
  have hSearch_8 := q.hMap_107 o e
  have hSubalgebraConditionIdentity_2 := q.subalgebraCondition_3 o e hSearch_22 hSearch_9
  have hSearch_10 := hSearchIdentity _ hSearch_24 hSearch_8
  have hSearch_21 := hSearchIdentity _ hSubalgebraConditionIdentity hSubalgebraConditionIdentity_2
  have hEffectiveIdentity_5 := q.effectiveInProof_14 o e
  have hEffectiveIdentity_2 := q.effectiveInProof_12 o e hEffectiveIdentity_5
  have supportedInProof_2 := q.normLePow o e
  have hSearch_11 := q.hMap_115 o e hEffectiveIdentity_3 hEffectiveIdentity_2 supportedInProof_2
  have hFinrankConditionIdentity := q.finrankCondition_3 o e
  have hDetConditionIdentity_2 := q.detCondition_3 o e searchInProof_15
  have hDetConditionIdentity := q.detCondition_4 o e searchInProof_16 hDetConditionIdentity_2
  have hComputableConditionIdentity := q.computableCondition_14 o e hSearch_10
  have hSearch_14 := q.computableConditionSubalgebra o e hSearch_22 hSearch_21
  have hSearch_16 := q.hMap_112 o e hSearch hSearch_14
  have hSearch_7 := q.hMap_104 o e
  have hSearch_2 := q.hMap_134 o e hComputableConditionIdentity hSearch_16 hSearch_7
  have hSearch_15 := q.hMap_111 o e
  have hMonotoneIdentity_4 := q.monotoneInProof_31 o e hSearch_15
  have hSearch_12 := q.hMap_114 o e
  have hCompInProof_14 := q.szpiroCount o e hSearch_12
  have hSearch_35 := q.hMap_235 o e hSearch_22 hSearch_4 searchInProof_20
  have hSearch_39 := hSearchIdentity _ hSearchIdentity_2.1 hSearch_35
  have hSearch_29 := q.finrankConditionComputable_3 o e hSearch_22 hSearch_11 hFinrankConditionIdentity searchInProof_19 hSearch_39
  have hSearch_32 := q.hValueEqZero_11 o e hDetConditionIdentity hSearch_29 hSearch_2
  hCompInProof_14.1 (hMonotoneIdentity_4 _ (fun _ _ _ _ _ h => h) hSearch_32)

theorem reduceInProof_2 (o : CramerGeneratesSolutionsGlobalData) (e : SizedSizedTransferSearchData) (f : LogPairUnpairMoreSearchData) (q : ConductorLevelGenConditionSearchData) (irredInProof_7 : IrredImpl) (searchInProof_15 : IsAlgClosedMatrixCondition)
    (searchInProof_16 : CharZeroValuationSubringCondition_14) (searchInProof_14 : SpaceAnalyticAtCondition) (globalInProof_19 : CharZeroValuationSubringCondition_4) (searchInProof_17 : ValuationSubringCondition_9) (searchInProof_18 : ValuationSubringIdealCondition_4)
    (searchInProof_21 : ComputableNumberFieldCondition_10) : EffectiveCaseImpl.ProjectiveVarietiesCondition_9 :=
  have residueInProof := q.effectiveInProof_7 o e
  have hSearch_23 := q.hMap_84 o e
  have hConductorIdentity := q.conductor o e residueInProof hSearch_23
  have powLePowRight_3 := q.level o e hConductorIdentity
  have hSearch_17 := q.shafarevichVarietiesIffRoot o e
  have hSearch_18 := q.hMap_113 o e
  have hGenConditionIdentity := q.genCondition o e
  have hSearch_22 := q.irredGenCondition o e irredInProof_7 powLePowRight_3 hSearch_17 hSearch_18 hGenConditionIdentity
  have hEffectiveIdentity_3 := q.effectiveInProof_13 o e residueInProof
  have hSearch_4 := q.hMap_151 o e
  have hSearch := q.hMap_142 o e
  have hSearch_9 := q.hMap_140 o e
  have hEffectiveIdentity := q.effectiveInProof_4 f
  have hEffectiveIdentity_6 := q.effectiveInProof_3 f
  have hSearch_19 := q.hMap_147 f hEffectiveIdentity_6
  have hSearch_13 := q.hMap_108 f hEffectiveIdentity hEffectiveIdentity_6
  have hEffectiveIdentity_4 := q.effectiveInProof_9 f hEffectiveIdentity hEffectiveIdentity_6
  have hSearch_5 := q.hMap_120 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_19 hSearch_13 hEffectiveIdentity_4
  have hSearch_3 := q.hMap_130 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_19
  have hSearch_6 := q.hMap_131 f hEffectiveIdentity hEffectiveIdentity_6
  have hSearch_20 := q.hMap_145 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_19
  have hSearchIdentity := q.search f
  have hSearch_24 := q.hMap_122 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_19
  have hSubalgebraConditionIdentity := q.subalgebraCondition_4 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_5 hSearch_6
  have hSearchIdentity_2 := q.searchInProof_7 f hSearch_5 hSearch_3 hSearch_20
  have hSearch_8 := q.hMap_107 o e
  have hSubalgebraConditionIdentity_2 := q.subalgebraCondition_3 o e hSearch_22 hSearch_9
  have hSearch_10 := hSearchIdentity _ hSearch_24 hSearch_8
  have hSearch_21 := hSearchIdentity _ hSubalgebraConditionIdentity hSubalgebraConditionIdentity_2
  have hEffectiveIdentity_5 := q.effectiveInProof_14 o e
  have hEffectiveIdentity_2 := q.effectiveInProof_12 o e hEffectiveIdentity_5
  have supportedInProof_2 := q.normLePow o e
  have hSearch_11 := q.hMap_115 o e hEffectiveIdentity_3 hEffectiveIdentity_2 supportedInProof_2
  have hFinrankConditionIdentity := q.finrankCondition_3 o e
  have hDetConditionIdentity_2 := q.detCondition_3 o e searchInProof_15
  have hDetConditionIdentity := q.detCondition_4 o e searchInProof_16 hDetConditionIdentity_2
  have hComputableConditionIdentity := q.computableCondition_14 o e hSearch_10
  have hSearch_14 := q.computableConditionSubalgebra o e hSearch_22 hSearch_21
  have hSearch_16 := q.hMap_112 o e hSearch hSearch_14
  have hSearch_7 := q.hMap_104 o e
  have hSearch_2 := q.hMap_134 o e hComputableConditionIdentity hSearch_16 hSearch_7
  have hSearch_15 := q.hMap_111 o e
  have hMonotoneIdentity_4 := q.monotoneInProof_31 o e hSearch_15
  have hSearch_12 := q.hMap_114 o e
  have hCompInProof_14 := q.szpiroCount o e hSearch_12
  have hSearch_30 := q.hMap_165 f
  have residueInProof_3 := q.effectiveInProof_5 o e
  have hSearch_25 := q.hMap_172 o e searchInProof_14
  have hSearch_38 := q.hMap_197 o e
  have hSearch_27 := q.hMap_199 o e hSearch_22 hSearch_4 hSearch_25 hSearch_38 globalInProof_19
  have hSearch_37 := hSearchIdentity _ (hSearchIdentity_2.2 hSearch_30) hSearch_27
  have hSearch_28 := q.finrankConditionComputable_2 o e residueInProof_3 hSearch_22 hSearch_11 hFinrankConditionIdentity hSearch_38 searchInProof_21 hSearch_37
  have hSearch_31 := q.hMap_81 o e hSearch hSearch_14
  have hSearch_33 := q.hMap_158 o e searchInProof_17 searchInProof_18 hSearch_31
  have hSearch_36 := q.hMap_188 o e hEffectiveIdentity_5
  have hSearch_34 := q.hMap_179 o e residueInProof_3 hSearch_7 hSearch_2 hSearch_33 hSearch_36
  have hSearch_26 := q.hLe_44 o e residueInProof_3 hDetConditionIdentity hSearch_7 hSearch_28 hSearch_34
  hCompInProof_14.2 (hMonotoneIdentity_4 _ (fun _ _ _ _ l h => ⟨h.1, h.2.trans l⟩) hSearch_26)

end ProjectiveVarieties.E
