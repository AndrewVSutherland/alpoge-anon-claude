import P.ArithmeticHyperbolicity.GeneralTypeModels.HeightTransfer

open Arithmetic.V.SchemeSetting

namespace Arithmetic.GeneralTypeModels

def SmoothEtaleChartCondition_5 : Prop := SmoothEtaleChart → CharZeroSubalgebraCondition_4 → UnitIsUnitPosEuclideanDomainData → MvPolynomialPrimeCondition

def SmoothEtaleChartCondition : Prop := SmoothEtaleChart → CharZeroSubalgebraCondition_6 → CharZeroSubalgebraCondition_4 → IsDomainIsNoetherianRingCondition

def NumberFieldTopFormModelCondition_6 : Prop := UnitIsUnitPosEuclideanDomainData → ModelValuationCondition_3

def ArithmeticGenusCondition_4 : Prop := SmoothEtaleChart → CharZeroSubalgebraCondition_4 → InrInlCarrier → FiniteTypeIsAdmissibleCondition

def ArithmeticCondition_514 : Prop := MvPolynomialPrimeCondition → CharZeroModelCondition_30

def ArithmeticCondition_396 : Prop := CharZeroModelCondition_12 → ModelHasTrdegCondition_2 → AlgebraMapCondition_3 → MvPolynomialPrimeCondition → ModelValuationCondition_3 → ModelOnBaseAlgebraMapRedData → OpensIsAffineOpenCondition → FiniteTypeIsAdmissibleCondition →
    CharZeroModelCondition_30 → CharZeroModelCondition_2

def LiftEtaleCoordinatesCondition_3 : Prop := MvPolynomialPosHomogeneousTrueData → GenerateImpl → EtaleCoordinates_2

def ArithmeticSmoothCurveCondition : Prop := MvPolynomialPosHomogeneousTrueData → MvPolynomialReflMoveIntegerCases

def ArithmeticCondition_464 : Prop := MvPolynomialPosHomogeneousTrueData → CharZeroIntermediateFieldCondition_23

def ArithmeticCondition_428 : Prop := MvPolynomialPosHomogeneousTrueData → MvPolynomialReflMoveIntegerCases → CharZeroIntermediateFieldCondition_52

def OrderCondition_6 : Prop := InrInlCarrier → Order

def ArithmeticCondition_358 : Prop := UnitIsUnitPosEuclideanDomainData → CharZeroModelCondition_26

def EtaleCoordinatesOrderCondition : Prop := UnitIsUnitPosEuclideanDomainData → IsDomainIsNoetherianRingCondition → EtaleCoordinates_2 → ValuationSubringValuationIdentity_2 → CharZeroIntermediateFieldCondition_52 → Order → CharZeroModelCondition_26 →
    CharZeroModelCondition_15

def ArithmeticCondition_541 : Prop := CharZeroModelCondition_14 → UnitIsUnitPosEuclideanDomainData → MvPolynomialReflMoveIntegerCases → CharZeroMvPolynomialCondition_7 → CharZeroModelCondition_10

def ArithmeticCondition_387 : Prop := CharZeroModelCondition_14 → IntermediateFieldModelCondition_2 → FractionRingSubalgebraOpensCarrier

def ArithmeticCondition_459 : Prop := CharZeroModelCondition_12 → AlgebraMapCondition_3 → OpensIsAffineOpenCondition → CharZeroModelCondition_23

def ArithmeticCondition_532 : Prop := AlgebraMapCondition_3 → CharZeroModelCondition_2 → CharZeroModelCondition_15 → ModelPrimeSpectrumCondition → CharZeroModelCondition_10 → FractionRingSubalgebraOpensCarrier → CharZeroModelCondition_5

def ArithmeticCondition_483 : Prop := MvPolynomialPosHomogeneousTrueData → CharZeroModelCondition_14 → CharZeroModelCondition_2 → CharZeroIntermediateFieldCondition_23 → CharZeroModelCondition_15 → CharZeroModelCondition_10 →
    FractionRingSubalgebraOpensCarrier → CharZeroModelCondition_5 → CharZeroModelCondition_7

def ArithmeticCondition_375 : Prop := CharZeroModelCondition_12 → DepthSizeDepthCondition → ModelHasTrdegCondition_2 → CharZeroIntermediateFieldCondition_23 → CharZeroModelCondition_10 → FractionRingSubalgebraOpensCarrier →
    CharZeroModelCondition_23 → CharZeroModelCondition_5 → CharZeroModelCondition_7 → CharZeroModelCondition_13

def ArithmeticCondition_436 : Prop := MvPolynomialPosHomogeneousTrueData → UnitIsUnitPosEuclideanDomainData → CharZeroTranscendentalCondition_16

def LiftCountCondition_5 : Prop := DepthSizeDepthCondition → ChartAlgebraMapCondition → SubmoduleColIdentityCondition

def EtaleCoordinatesCondition_16 : Prop := EtaleCoordinates_2 → CharZeroIsNoetherianRingCondition → ChartAlgebraMapCondition → CharZeroModelCondition_19

def ArithmeticCondition_502 : Prop := ModelHasTrdegCondition_2 → SubmoduleColIdentityCondition → CharZeroModelCondition_19 → RangeAlgebraMapCondition_2 → CharZeroModelCondition_28

def ArithmeticCondition_343 : Prop := CharZeroModelCondition_28 → FlatIntermediateFieldCondition → ModelIntermediateFieldCondition_2 → CharZeroModelCondition_17

def ArithmeticCondition_86 : Prop := CharZeroModelCondition_7 → CharZeroModelCondition_5 → CharZeroModelCondition_28 → FlatIntermediateFieldCondition → ModelIntermediateFieldCondition_2 → NumberFieldFinitePlaceCondition_23 →
    NumberFieldFinrankCondition_40

def ArithmeticCondition_569 : Prop := CharZeroModelCondition_7 → CharZeroModelCondition_5 → ModelLevelCondition

structure SectionsConesFramesSeparatesData : Prop where
  baseFieldInProof_4 : CharZeroModelCondition_12
  smoothEtaleChart : SmoothEtaleChart
  parameters : DepthSizeDepthCondition
  generate : GenerateImpl
  baseFieldInProof_5 : CharZeroSubalgebraCondition_4
  baseFieldInProof_2 : CharZeroSubalgebraCondition_6
  baseFieldInProof_10 : CharZeroModelCondition_14
  differentials : MvPolynomialPosHomogeneousTrueData

structure BirationalData : Prop where
  trdeg : ModelHasTrdegCondition_2
  centre : AlgebraMapCondition_3
  discrete : UnitIsUnitPosEuclideanDomainData
  explicitInequalities_2 : SmoothEtaleChartCondition_5
  qMemAlgebraMap : SmoothEtaleChartCondition
  finiteSupport : NumberFieldTopFormModelCondition_6
  restriction : ModelOnBaseAlgebraMapRedData
  refine : OpensIsAffineOpenCondition
  dependent : InrInlCarrier
  cellsInProof_3 : ArithmeticGenusCondition_4
  arithmeticCondition_46 : ArithmeticCondition_514
  detNePow : ArithmeticCondition_396
  valueIdentity : LiftEtaleCoordinatesCondition_3
  expand : ValuationSubringValuationIdentity_2
  chain : ArithmeticSmoothCurveCondition
  insertDistinct_2 : ArithmeticCondition_464
  arithmeticCondition_97 : ArithmeticCondition_428
  order : OrderCondition_6
  arithmeticCondition_88 : ArithmeticCondition_358
  baseFieldInProof_3 : EtaleCoordinatesOrderCondition
  implicitInProof : ModelPrimeSpectrumCondition
  langInProof : CharZeroMvPolynomialCondition_7
  arithmeticCondition_57 : ArithmeticCondition_541
  baseFieldInProof_7 : IntermediateFieldModelCondition_2
  baseField : ArithmeticCondition_387
  arithmeticCondition_101 : ArithmeticCondition_459
  integralExistsLift_2 : ArithmeticCondition_532
  integralExistsLift_3 : ArithmeticCondition_483
  integralExistsLift_4 : ArithmeticCondition_375
  integralExistsLift_12 : ArithmeticCondition_436
  baseFieldInProof_9 : CharZeroIsNoetherianRingCondition
  idealEqZero : ChartAlgebraMapCondition
  simple : LiftCountCondition_5
  baseFieldInProof_6 : EtaleCoordinatesCondition_16
  definition : RangeAlgebraMapCondition_2
  arithmeticCondition_71 : ArithmeticCondition_502
  constants : FlatIntermediateFieldCondition
  opensInProof : ModelIntermediateFieldCondition_2
  baseFieldInProof_8 : NumberFieldFinitePlaceCondition_23
  baseFieldInProof : ModelIntermediateFieldCondition
  transfer : HeightTransferImpl
  arithmeticCondition_118 : ArithmeticCondition_343
  integralExistsLift : ArithmeticCondition_86
  integralExistsLift_9 : ArithmeticCondition_569

theorem emptyInProof_3 (h : DepthSizeDepthCondition) {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]
    {X : Model L K} {n : ℕ} (hn : HasTrdeg L K n) (hX : SmoothChartCondition X) :
    HasTrdegWeightCondition (ModelCountSizeEqnData.empty X) n :=
  ⟨hn, hX, fun j => j.elim0, fun b q hq => (h L K X n b q hn hX hq).elim fun z hz =>
    ⟨z, fun j => j.elim0, hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem emptyEqAlgebraMap {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] (X : Model L K) :
    {y : Fin (X.M + 1) → F | AlgebraMapCountCondition (ModelCountSizeEqnData.empty X) ∅ y} =
      {y | AdditiveToMulCondition X (algebraMap F L ∘ y)} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun j => j.elim0, fun j => j.elim0, fun _ _ j => j.elim0⟩⟩

theorem intermediateFieldInProof_74 (F : Type) [Field F] [NumberField F] : (⊤ : IntermediateField ℚ F).FG :=
  IntermediateField.fg_of_noetherian ⊤

theorem integralInProof_4 (i : SectionsConesFramesSeparatesData) (s : BirationalData) : NumberFieldFunctionFieldCondition ∧ CharZeroModelCondition_18 ∧ CharZeroModelCondition_24 ∧ CharZeroModelCondition_21 ∧
    NumberFieldFinrankCondition_40 ∧ CharZeroModelCondition_7 ∧ CharZeroModelCondition_13 ∧ ModelLevelCondition ∧ CharZeroTranscendentalCondition_16 ∧ CharZeroModelCondition_5 := by
  have trdeg : ModelHasTrdegCondition_2 := s.trdeg
  have centre : AlgebraMapCondition_3 := s.centre
  have discrete : UnitIsUnitPosEuclideanDomainData := s.discrete
  have explicitInequalities_2 : MvPolynomialPrimeCondition := s.explicitInequalities_2 i.smoothEtaleChart i.baseFieldInProof_5 discrete
  have qMemAlgebraMap : IsDomainIsNoetherianRingCondition := s.qMemAlgebraMap i.smoothEtaleChart i.baseFieldInProof_2 i.baseFieldInProof_5
  have finiteSupport : ModelValuationCondition_3 := s.finiteSupport discrete
  have restriction : ModelOnBaseAlgebraMapRedData := s.restriction
  have refine : OpensIsAffineOpenCondition := s.refine
  have dependent : InrInlCarrier := s.dependent
  have cellsInProof_3 : FiniteTypeIsAdmissibleCondition := s.cellsInProof_3 i.smoothEtaleChart i.baseFieldInProof_5 dependent
  have arithmeticCondition_46 : CharZeroModelCondition_30 := s.arithmeticCondition_46 explicitInequalities_2
  have detNePow : CharZeroModelCondition_2 := s.detNePow i.baseFieldInProof_4 trdeg centre explicitInequalities_2 finiteSupport restriction refine cellsInProof_3
    arithmeticCondition_46
  have valueIdentity : EtaleCoordinates_2 := s.valueIdentity i.differentials i.generate
  have expand : ValuationSubringValuationIdentity_2 := s.expand
  have chain : MvPolynomialReflMoveIntegerCases := s.chain i.differentials
  have insertDistinct_2 : CharZeroIntermediateFieldCondition_23 := s.insertDistinct_2 i.differentials
  have arithmeticCondition_97 : CharZeroIntermediateFieldCondition_52 := s.arithmeticCondition_97 i.differentials chain
  have order : Order := s.order dependent
  have arithmeticCondition_88 : CharZeroModelCondition_26 := s.arithmeticCondition_88 discrete
  have baseFieldInProof_3 : CharZeroModelCondition_15 := s.baseFieldInProof_3 discrete qMemAlgebraMap valueIdentity expand arithmeticCondition_97 order
    arithmeticCondition_88
  have implicitInProof : ModelPrimeSpectrumCondition := s.implicitInProof
  have langInProof : CharZeroMvPolynomialCondition_7 := s.langInProof
  have arithmeticCondition_57 : CharZeroModelCondition_10 := s.arithmeticCondition_57 i.baseFieldInProof_10 discrete chain langInProof
  have baseFieldInProof_7 : IntermediateFieldModelCondition_2 := s.baseFieldInProof_7
  have baseField : FractionRingSubalgebraOpensCarrier := s.baseField i.baseFieldInProof_10 baseFieldInProof_7
  have arithmeticCondition_101 : CharZeroModelCondition_23 := s.arithmeticCondition_101 i.baseFieldInProof_4 centre refine
  have integralExistsLift_2 : CharZeroModelCondition_5 := s.integralExistsLift_2 centre detNePow baseFieldInProof_3 implicitInProof arithmeticCondition_57 baseField
  have integralExistsLift_3 : CharZeroModelCondition_7 := s.integralExistsLift_3 i.differentials i.baseFieldInProof_10 detNePow insertDistinct_2 baseFieldInProof_3
    arithmeticCondition_57 baseField integralExistsLift_2
  have integralExistsLift_4 : CharZeroModelCondition_13 := s.integralExistsLift_4 i.baseFieldInProof_4 i.parameters trdeg insertDistinct_2
    arithmeticCondition_57 baseField arithmeticCondition_101 integralExistsLift_2 integralExistsLift_3
  have integralExistsLift_12 : CharZeroTranscendentalCondition_16 := s.integralExistsLift_12 i.differentials discrete
  have baseFieldInProof_9 : CharZeroIsNoetherianRingCondition := s.baseFieldInProof_9
  have idealEqZero : ChartAlgebraMapCondition := s.idealEqZero
  have simple : SubmoduleColIdentityCondition := s.simple i.parameters idealEqZero
  have baseFieldInProof_6 : CharZeroModelCondition_19 := s.baseFieldInProof_6 valueIdentity baseFieldInProof_9 idealEqZero
  have definition : RangeAlgebraMapCondition_2 := s.definition
  have arithmeticCondition_71 : CharZeroModelCondition_28 := s.arithmeticCondition_71 trdeg simple baseFieldInProof_6 definition
  have constants : FlatIntermediateFieldCondition := s.constants
  have opensInProof : ModelIntermediateFieldCondition_2 := s.opensInProof
  have baseFieldInProof_8 : NumberFieldFinitePlaceCondition_23 := s.baseFieldInProof_8
  have baseFieldInProof : ModelIntermediateFieldCondition := s.baseFieldInProof
  have transfer : HeightTransferImpl := s.transfer
  have arithmeticCondition_118 : CharZeroModelCondition_17 := s.arithmeticCondition_118 arithmeticCondition_71 constants opensInProof
  have integralExistsLift : NumberFieldFinrankCondition_40 := s.integralExistsLift integralExistsLift_3 integralExistsLift_2 arithmeticCondition_71 constants opensInProof baseFieldInProof_8
  have integralExistsLift_9 : ModelLevelCondition := s.integralExistsLift_9 integralExistsLift_3 integralExistsLift_2
  have submoduleInProof_155 : CharZeroModelCondition_21 := by
    intro L K _ _ _ _ X Δ n E Y hΔ hE
    obtain ⟨-, p, -, hp, -⟩ := id hE
    obtain ⟨-, h₃⟩ := integralExistsLift_3 L K X Δ n hΔ
    obtain ⟨m, τ, f, hf⟩ := (h₃ E p ⟨Y⟩ hp).1 hE
    obtain ⟨G, g, hG, evalAlgebraMapInProof_5, hfin⟩ :=
      arithmeticCondition_118 L K X Δ p m E Y τ f hΔ.2.1 hp ((integralExistsLift_2 L K X Δ n p m _ _ hΔ).1 hf)
    refine ⟨G, g, hG, evalAlgebraMapInProof_5, fun F _ _ _ S => ?_, hfin⟩
    obtain ⟨T, -, hT⟩ := baseFieldInProof_8 F S
    exact (hfin F T (intermediateFieldInProof_74 F)).subset fun Q ⟨hQ, y, hy, hyQ⟩ => ⟨hQ, y, hT L K X Δ y hy, hyQ⟩
  have dense : CharZeroModelCondition_24 := by
    intro L K _ _ _ _ X Δ n hΔ
    constructor
    · intro F _ _ _ S hd E _ hE
      obtain ⟨⟨Y⟩, p, hp0, hp, -⟩ := id hE
      obtain ⟨G, g, hG, evalAlgebraMapInProof_5, hfin, -⟩ := submoduleInProof_155 L K X Δ n E Y hΔ hE
      exact baseFieldInProof L K X E Y p g G F _ hp0 hp hG evalAlgebraMapInProof_5 (hfin F S) hd
    · intro F _ _ _ T hF hd E _ hE
      obtain ⟨⟨Y⟩, p, hp0, hp, -⟩ := id hE
      obtain ⟨G, g, hG, evalAlgebraMapInProof_5, -, hfin⟩ := submoduleInProof_155 L K X Δ n E Y hΔ hE
      exact baseFieldInProof L K X E Y p g G F _ hp0 hp hG evalAlgebraMapInProof_5 (hfin F T hF) hd
  refine ⟨?_, ?_, dense, submoduleInProof_155, integralExistsLift, integralExistsLift_3, integralExistsLift_4, integralExistsLift_9, integralExistsLift_12, integralExistsLift_2⟩
  · intro L K _ _ _ _ X F _ _ _ hF hd E hc hE
    obtain ⟨X', hX', -⟩ := i.baseFieldInProof_4 L K X
    obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
    obtain ⟨F', hF', hd'⟩ := transfer L K X X' F hF hd
    rw [← emptyEqAlgebraMap] at hd'
    exact (dense L K X' _ n (emptyInProof_3 i.parameters hn hX')).2 F' ∅ hF' hd' E hc (arithmeticCondition_101 L K X' E hE)
  · intro L K _ _ _ _ X E Y hX hE
    obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
    obtain ⟨G, g, hG, evalAlgebraMapInProof_5, -, hfin⟩ :=
      submoduleInProof_155 L K X _ n E Y (emptyInProof_3 i.parameters hn hX) (arithmeticCondition_101 L K X E hE)
    exact ⟨G, g, hG, evalAlgebraMapInProof_5, fun F _ _ _ hF => emptyEqAlgebraMap (F := F) X ▸ hfin F ∅ hF⟩

end Arithmetic.GeneralTypeModels
