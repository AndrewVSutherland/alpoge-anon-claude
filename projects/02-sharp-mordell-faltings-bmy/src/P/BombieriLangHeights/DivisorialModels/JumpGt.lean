import P.BombieriLangHeights.DivisorialModels.BoundCondition
import P.EffectiveVojtaInequality.SizeCalculusRules.LiftConditionHmonoHG
import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition2
import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition12
import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition8
import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition10
import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition4
import P.EffectiveVojtaInequality.FunctionFieldDerivations.Arithmetic2
import P.EffectiveVojtaInequality.FunctionFieldDerivations.Derivation
import P.EffectiveVojtaInequality.UltrafilterFrames.StrictValuation
import P.EffectiveVojtaInequality.UltrafilterFrames.ValuationMapMul
import P.EffectiveVojtaInequality.UltrafilterFrames.DerivationEqn
import P.EffectiveVojtaInequality.UltrafilterFrames.FormallyEtaleAlgebraicClosure
import P.EffectiveVojtaInequality.UltrafilterFrames.SimpleMatrix
import P.EffectiveVojtaInequality.FunctionFieldDerivations.LiftCondition
import P.EffectiveVojtaInequality.SizedFunctionFields.RingHomKer
import P.EffectiveVojtaInequality.SizedFunctionFields.AevalIff
import P.EffectiveVojtaInequality.UltrafilterFrames.FinrankIdentityFinitePlace
import P.BombieriLangHeights.IdealSheafHeights.LocalResolutionDataNeZero
import P.BombieriLangHeights.IdealSheafHeights.GCondition
import P.BombieriLangHeights.IdealSheafHeights.CharZeroValuationSubringCondition24Inclusion
import P.BombieriLangHeights.DivisorialModels.SchemeSetting
import P.BombieriLangHeights.DivisorialModels.SupportCoeff
import P.BombieriLangHeights.DivisorialModels.EvalIdentityAeval
import P.BombieriLangHeights.DivisorialModels.HcompHdense
import P.BombieriLangHeights.DivisorialModels.Sublattice
import P.BombieriLangHeights.DivisorialModels.EqRatCastIsUnit
import P.BombieriLangHeights.DivisorialModels.LtIffLeAndNeOneLeValIff
import P.BombieriLangHeights.DivisorialModels.MvPolynomial
import P.BombieriLangHeights.DivisorialModels.NeZeroEqOrNe
import P.BombieriLangHeights.DivisorialModels.OptionEquivLeftAeval
import P.BombieriLangHeights.DivisorialModels.UpdateIdentity
import P.BombieriLangHeights.DivisorialModels.HspanHz
import P.BombieriLangHeights.DivisorialModels.EmptySumEmpty
import P.BombieriLangHeights.DivisorialModels.ModMonomialCoeffModMonomialOfLe
import P.BombieriLangHeights.DivisorialModels.TrailingCoeffUpdateApply

namespace Arithmetic.MilnorWood.TupleHeightInequality
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.DivisorialModels

theorem denNum {G : ℕ → ℕ} (h₀ : ValuationCondition G) (bGt : ChainLiftValidData G^[99 ^ 0] SizeCalculus.ModelCondition) : BallEtaleSizedIteratesData (jump G) := by
  have h₁ := h₀.jumpImpl
  have l := CharZeroIntermediateFieldCondition_4.filterInProof_2
  have lb := hliftHO (SpaceAnalyticAtCondition.simpleMatrix SpaceAnalyticAtCondition.strictValuation SpaceAnalyticAtCondition.valuationMapMul SpaceAnalyticAtCondition.derivationEqn)
    SpaceAnalyticAtCondition.formallyEtaleAlgebraicClosure
  have un := neZeroEqOrNe schemeSetting_4 evalIdentityAeval hcompHdense lb topInjMap
  have valuationIdentity_7 := l.pole (l.finite DerivationCharZeroTheory.injectiveAeval l.place)
  have ce := h₀.liftInProof_3 0 fun _ h => HeightTransferImpl.liftCondition_24 _ _ h
  have toPArithmeticAction := h₀.liftInProof_3 0 fun _ h => HeightTransferImpl.liftCondition_14 _ _ h (bGt.at h₀ 0)
  have auxTerm := h₀.liftInProof_3 0 fun _ h => HeightTransferImpl.liftCondition_37 _ _ h (bGt.at h₀ 0)
  have fa := h₀.liftInProof_3 1 fun _ h => HeightTransferImpl.liftCondition_39 _ _ h (bGt.at h₀ 1) (toPArithmeticAction.at h₀ 1)
  have al := h₀.liftInProof_3 1 fun _ h => l.isAlgebraicAdjoin valuationIdentity_7 _ _ h (bGt.at h₀ 1) (ce.at h₀ 1) (auxTerm.at h₀ 1)
  have siImpl := h₀.liftInProof_3 2 fun _ h => l.simple _ _ h (bGt.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have finsuppAntidiagIffDegree := h₀.liftInProof_3 0 fun _ h => Field.liftCondition_3 _ _ h (bGt.at h₀ 0)
  have re := h₀.liftInProof_3 0 fun _ h => hspanHz schemeSetting_4 _ _ h (bGt.at h₀ 0)
  have ge := h₀.liftInProof_3 1 fun _ h =>
    dualHmonic schemeSetting_4 DerivationCharZeroTheory.dualCondition _ _ h (bGt.at h₀ 1) (finsuppAntidiagIffDegree.at h₀ 1)
  have mulBoundInProof := h₀.liftInProof_3 2 fun _ h => hspanHstar schemeSetting_4 factorialVars evalIdentityAeval hcompHdense
    sizeBoundDownMap eqRatCastIsUnit un optionEquivLeftAeval _ _ h (bGt.at h₀ 2) (ge.at h₀ 2)
  have st := h₀.liftInProof_3 3 fun _ h =>
    hcomapEqHspan factorialVars updateIdentity_6 _ _ h (bGt.at h₀ 3) (re.at h₀ 3) (mulBoundInProof.at h₀ 3)
  exact ⟨h₁, DerivationCharZeroTheory.injectiveAeval, DerivationCharZeroTheory.mvPolynomialAeval, DerivationCharZeroTheory.intermediateFieldAdjoin,
    CompleteVarieties.IdealSheafHeights.gCondition DerivationCharZeroTheory.injectiveAeval l.place CompleteVarieties.IdealSheafHeights.comapAlgebraMap_4,
    eqRatCastIsUnit, lb, updateIdentity_6, factorialVars, topInjMap, Field.ringHomKer,
    Field.aevalIff_11, PairForm.finrankIdentityFinitePlace, bGt.next h₀, ce.next h₀,
    h₀.effectiveFormJump fun _ h => SizeCalculus.hspanHsize _ _ h (bGt.at h₀ 0).1 (bGt.at h₀ 0).2.2.2.1,
    ge.next h₀, re.next h₀, st.next h₀,
    h₁.effectiveFormJump fun _ h => HeightTransferImpl.liftCondition_40 SpaceAnalyticAtCondition.strictValuation SpaceAnalyticAtCondition.valuationMapMul SpaceAnalyticAtCondition.derivationEqn _ _ h
      ((bGt.next h₀).at h₁ 0) ((toPArithmeticAction.next h₀).at h₁ 0) ((auxTerm.next h₀).at h₁ 0),
    h₁.effectiveFormJump fun _ h => l.model _ _ h ((bGt.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((siImpl.next h₀).at h₁ 0)⟩

theorem jumpGt (p : TupleHeightInequality.BirationalData) (s : BoundCondition) (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) (stepBoundInProof_2 : CurvesImpl.NumberFieldInjectiveCondition_2)
    (lower : CurvesImpl.NumberFieldInjectiveCondition_4) (formsImpl : BasisDerivationCondition) {G₀ G : ℕ → ℕ} (h₀ : ValuationCondition G) (hLe_70 : ∀ b, G₀ b ≤ G b) :
    (DivisorialModels.PairMvPolynomialCondition G₀ → ChainLiftValidData (jump^[11] G) (ArithmeticCondition_3 ArithmeticCondition_179)) ∧
      (LogCondition_18 G₀ → ChainLiftValidData (jump^[11] G) (ArithmeticCondition_3 fun d _ => NumberFieldInjectiveCondition_5 d)) := by
  have t := denNum (h₀.valuationConditionEffectiveForm 3) fun _ h => liftConditionHmonoHG _ _ ⟨h₀, h⟩
  have le := fun b => ((hLe_70 b).trans (h₀.jumpLeRoot 0 3 b)).trans ((h₀.valuationConditionEffectiveForm 3).xLeJump b)
  have hPowIdentity_259 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [hPowIdentity_259]
  generalize jump (jump^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.jumpImpl.jumpImpl.jumpImpl.jumpImpl
  have up := fun b => (((h₄.xLeJump b).trans (h₄.jumpImpl.xLeJump b)).trans (h₄.jumpImpl.jumpImpl.xLeJump b)).trans
    (h₄.jumpImpl.jumpImpl.jumpImpl.xLeJump b)
  have evalIdentity_4 := jumpGt_4 t p sumsImpl h₈ (fun b => (le b).trans (up b)) up (jumpInProof_17 t p formsImpl)
  exact ⟨fun v => jumpInProof_27 s stepBoundInProof_2 lower h₈.jumpImpl.jumpImpl (evalIdentity_4.1 v),
    fun v _ h => evalIdentity_4.2 v _ fun b => (h₈.jumpImpl.jumpImpl.powLeJump (by norm_num) b).trans (h b)⟩

end Arithmetic.MilnorWood.TupleHeightInequality
