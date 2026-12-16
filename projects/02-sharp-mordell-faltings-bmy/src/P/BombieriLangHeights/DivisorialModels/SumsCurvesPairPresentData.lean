import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.BombieriLangHeights.DivisorialModels.BoundCondition

namespace Arithmetic.MilnorWood.Cone
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives TupleHeightInequality

def LiftHeightTransferCondition_9 : Prop := CharZeroIntermediateFieldCondition_15 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CompleteVarieties.IdealSheafHeights.CharZeroMvPolynomialCondition_7 →
  ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → HeightTransferImpl.IsAlgClosedValuationSubringCondition G → CharZeroIntermediateFieldCondition_4.IsAlgClosedValuationSubringCondition_2 G → SubmoduleFamCondition_6 G'
def LiftCondition_209 : Prop := CharZeroIntermediateFieldCondition_15 → NumberFieldPlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G →
  CompleteVarieties.IdealSheafHeights.PairAlgOfSizeCondition_2 G → DivisorialModels.PairNumberFieldCondition_5 G → SubmoduleNumberFieldCondition_4 G'
def ArithmeticConditionCondition_79 : Prop := ∀ G, CompleteVarieties.ArithmeticCondition_139 G → SubmoduleGenCondition_2 G

structure BirationalData : Prop where
  present : CharZeroIntermediateFieldCondition_15
  maps : LogConditionLiftCondition
  divisors : LogConditionLiftCondition_2
  power : LogConditionLiftCondition_3
  normLeEval : LiftCutOutInWeightCondition
  clear : AvoidsCentersCondition
  subfield : LiftSubmoduleConditionCondition
  space : LiftAvoidsCentersCondition_3
  liftCondition_214 : LiftCondition_158
  round : LiftCondition_152
  presentInProof : LiftLogConditionCondition
  step : ArithmeticFixedDegreeCondition_4
  steps : LogConditionLiftCondition_4
  small : LogConditionLiftCondition_5
  mvPolynomialEqLam : SubmoduleConditionConeCondition_4
  algebraicIndependentIdentity : ConeCondition_2
  hoverSubmodule : NumberFieldFinitePlaceCondition_2
  frames : SubmoduleConditionConeCondition_3
  towerFactorial : SubmoduleConditionConeCondition
  localFrameInProof_7 : SubmoduleValuationSubringCondition_2
  laurent : TranscendentalSubfieldCondition
  scale : ScaleAlgebraMapCondition
  cone : SubmoduleConditionConeCondition_2
  slice : SubmoduleConditionConeCondition_5
  restrict : SubringMatrixCondition_2
  strictValuation : LiftAvoidsCentersCondition
  sqrtLeAdd : CurvesLiftCondition
  values : FilterConditionCondition_2
  rangeMemNonunits : LiftAvoidsCentersCondition_2
  liftCondition_154 : LiftCondition_71
  integral : LiftCondition_188
  liftCondition_198 : LiftCondition_133
  liftCondition_203 : LiftCondition_148
  score : LiftCondition_171
  impArithmeticGt : LiftCondition_207
  presentInProof_4 : ValuationConditionJumpCondition_5
  presentInProof_3 : ValuationConditionJumpCondition_6
  heightOneSpectrum_26 : CharZeroIsAlgClosedCondition_7
  free : ValuationConditionJumpCondition_4
  field : LiftCondition_192
  solutions : LiftCondition_155
  formsImpl : LiftCondition_170
  model : ArithmeticCondition_22
  root : LiftCondition_187
  liftCondition_204 : LiftCondition_147
  choice : LiftValuationConditionCondition
  presentInProof_2 : LiftValuationConditionCondition_2
  height : ValuationConditionCondition_27
  tagInProof_2 : LiftHeightTransferCondition_9
  valuationSmooth : LiftCondition_209
  infinitePlaceMult : ArithmeticConditionCondition_79

structure SumsCurvesPairPresentData (G : ℕ → ℕ) : Prop where
  maximalIdealEqLog : NumberFieldPlaceCondition
  sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition
  mvPolynomialNorm : CoversAndRothBounds.NumberFieldIsGaloisCondition_22
  curvesInProof : CurvesImpl.NumberFieldFinitePlaceCondition_19
  pair : ChainLiftValidData G^[99 ^ 0] CompleteVarieties.IdealSheafHeights.PairAlgOfSizeCondition_2
  regular : ChainLiftValidData G^[99 ^ 0] DivisorialModels.PairNumberFieldCondition_5
  infinitePlaceMult : ChainLiftValidData G^[99 ^ 0] CompleteVarieties.ArithmeticCondition_139

variable {G : ℕ → ℕ}

theorem jumpInProof_7 (t : BallEtaleSizedIteratesData G) (e : TupleHeightInequality.BirationalData) (p : BirationalData) :
    ChainLiftValidData (jump (jump (jump (jump G))))^[99 ^ 1] AlgOfSizeCondition_2 := by
  have h₀ := t.good
  have h₁ := h₀.jumpImpl
  have h₂ := h₁.jumpImpl
  have h₃ := h₂.jumpImpl
  have h₄ := h₃.jumpImpl
  have measureInProof_2 := p.maps t.dual t.ext
  have detMatrix := p.divisors p.present (e.liftCondition_59 t.langInProof_3 t.generatorInProof t.langInProof_2)
    (e.liftCondition_62 t.generatorInProof t.dual t.ext)
  have ul := h₀.liftInProof_3 0 fun _ h => e.liftCondition_68 t.conductor _ _ h (t.bGt.at h₀ 0) (t.generator.at h₀ 0)
  have psImpl := h₀.liftInProof_3 0 fun _ h => e.submoduleInProof_58 t.pole _ _ h (t.bGt.at h₀ 0) (t.generator.at h₀ 0)
  have isUnitComap := h₀.liftInProof_3 0 fun _ h => e.cut _ _ h (t.bGt.at h₀ 0)
  have cl := h₀.liftInProof_3 0 fun _ h => p.clear _ _ h
  have optionEquivLeftInProof_2 := h₀.liftInProof_3 1 fun _ h => p.normLeEval p.present _ _ h (ul.at h₀ 1) (psImpl.at h₀ 1)
    (e.generatorInProof_2 t.pole _ (t.finiteDimensionalIffFg.at h₀ 1)) (isUnitComap.at h₀ 1)
  have sp := h₀.liftInProof_3 2 fun _ h => p.space t.pole measureInProof_2 detMatrix _ _ h (t.bGt.at h₀ 2) (optionEquivLeftInProof_2.at h₀ 2) (cl.at h₀ 2)
  have toPArithmeticAction := h₀.liftInProof_3 0 fun _ h => p.round t.langInProof_2 (e.liftCondition_148 t.langInProof_4) _ _ h (t.bGt.at h₀ 0)
    (t.isTranscendenceBasisInProof.at h₀ 0) (t.intermediateFieldAlgebraicNumbers.at h₀ 0)
  have l₁ := t.bGt.next h₀
  have fr := h₁.liftInProof_3 0 fun _ h => p.tagInProof_2 p.present t.dual t.ext t.langInProof _ _ h (l₁.at h₁ 0)
    ((t.hcardToFinset.next h₀).at h₁ 0) (t.isAlgebraicAdjoin.at h₁ 0) (t.model.at h₁ 0)
  have leCiSupBddAboveRangeLe := h₁.liftInProof_3 1 fun _ h => p.liftCondition_214 _ _ h (l₁.at h₁ 1) ((t.hcardToFinset.next h₀).at h₁ 1)
    ((optionEquivLeftInProof_2.next h₀).at h₁ 1) (fr.at h₁ 1)
  have submoduleInProof_2 := h₁.effectiveFormJump fun _ h => p.presentInProof _ _ h ((toPArithmeticAction.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.liftInProof_3 0 fun _ h => p.step measureInProof_2 _ _ h (l₂.at h₂ 0) (((optionEquivLeftInProof_2.next h₀).next h₁).at h₂ 0)
    ((leCiSupBddAboveRangeLe.next h₁).at h₂ 0) (submoduleInProof_2.at h₂ 0)
  have al := h₃.effectiveFormJump fun _ h => p.steps _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.liftInProof_3 0 fun _ h => p.small measureInProof_2 (p.power detMatrix) _ _ h (((l₂.next h₂).next h₃).at h₄ 0)
    (((((cl.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (((((sp.next h₀).next h₁).next h₂).next h₃).at h₄ 0)
    (al.at h₄ 0)

theorem jumpInProof_16 (t : BallEtaleSizedIteratesData G) (p : BirationalData) {H : ℕ → ℕ} (h₀ : ValuationCondition H) (le : ∀ b, G b ≤ H b)
    (q : SumsCurvesPairPresentData H) (small : ChainLiftValidData H^[99 ^ 1] AlgOfSizeCondition_2) : ChainLiftValidData (jump (jump H)) SystemCondition := by
  have up : ∀ {P}, ChainLiftValidData G^[99 ^ 0] P → ChainLiftValidData H^[99 ^ 0] P := fun f _ h => f _ fun b => (le b).trans (h b)
  have la := up t.bGt
  have ce := up t.hcardToFinset
  have ge := up t.generator
  have measureInProof_2 := p.maps t.dual t.ext
  have sr := p.strictValuation p.restrict
  have sl := p.slice measureInProof_2 (p.mvPolynomialEqLam t.dual t.ext) p.algebraicIndependentIdentity (p.towerFactorial measureInProof_2 (p.frames t.generatorInProof t.dual p.hoverSubmodule))
    p.localFrameInProof_7 p.laurent p.scale (p.cone t.dual t.ext p.scale)
  have va := h₀.liftInProof_3 0 fun _ h => p.values _ _ h (la.at h₀ 0)
  have cl := h₀.liftInProof_3 0 fun _ h => p.clear _ _ h
  have injectiveIdentity := h₀.liftInProof_3 0 fun _ h => p.subfield measureInProof_2 _ _ h (la.at h₀ 0) (ge.at h₀ 0)
  have topIdentity_2 := h₀.liftInProof_3 0 fun _ h => p.solutions _ _ h (la.at h₀ 0)
  have toPArithmeticAction := h₀.liftInProof_3 0 fun _ h => p.root _ _ h (la.at h₀ 0)
  have evalIdentity_4 := h₀.liftInProof_3 1 fun _ h => p.rangeMemNonunits q.maximalIdealEqLog _ _ h (cl.at h₀ 1) (va.at h₀ 1)
  have im := h₀.liftInProof_3 1 fun _ h => p.liftCondition_154 t.langInProof_2 _ _ h (la.at h₀ 1) (va.at h₀ 1)
  have algebraicIndependentElim := h₀.liftInProof_3 1 fun _ h => p.integral sr _ _ h (la.at h₀ 1) (ge.at h₀ 1) (va.at h₀ 1)
  have fa := h₀.liftInProof_3 1 fun _ h => p.valuationSmooth p.present q.maximalIdealEqLog _ _ h (la.at h₀ 1) (va.at h₀ 1) (q.pair.at h₀ 1)
    (q.regular.at h₀ 1)
  have singleMembership := h₀.liftInProof_3 1 fun _ h => p.field t.dual t.ext p.heightOneSpectrum_26 _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1)
  have arrGt := h₀.liftInProof_3 1 fun _ h => p.formsImpl _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1) (topIdentity_2.at h₀ 1)
  have starIdentity_2 := h₀.liftInProof_3 1 fun _ h => p.liftCondition_204 measureInProof_2 p.scale sl _ _ h (la.at h₀ 1) (injectiveIdentity.at h₀ 1) (toPArithmeticAction.at h₀ 1)
    (small.at h₀ 1)
  have ch := h₀.liftInProof_3 1 fun _ h => p.choice measureInProof_2 _ _ h (la.at h₀ 1) (va.at h₀ 1) (toPArithmeticAction.at h₀ 1)
  have finsuppAntidiagIffDegree := h₀.liftInProof_3 2 fun _ h => p.model p.scale _ _ h (la.at h₀ 2) (va.at h₀ 2) (singleMembership.at h₀ 2) (arrGt.at h₀ 2)
  have sf := h₀.liftInProof_3 2 fun _ h => p.liftCondition_198 measureInProof_2 p.restrict _ _ h (la.at h₀ 2) (va.at h₀ 2) (fa.at h₀ 2)
  have sc := h₀.liftInProof_3 2 fun _ h => p.score q.maximalIdealEqLog p.present _ _ h (va.at h₀ 2) (evalIdentity_4.at h₀ 2)
    (p.infinitePlaceMult _ (q.infinitePlaceMult.at h₀ 2))
  have gp := h₀.liftInProof_3 3 fun _ h => p.liftCondition_203 q.maximalIdealEqLog _ _ h (la.at h₀ 3) (va.at h₀ 3) (im.at h₀ 3) (algebraicIndependentElim.at h₀ 3)
    (sf.at h₀ 3)
  have existsAnalyticAtMulPos := h₀.liftInProof_3 4 fun _ h => p.impArithmeticGt q.maximalIdealEqLog measureInProof_2 (p.sqrtLeAdd q.sumsImpl q.mvPolynomialNorm q.curvesInProof p.restrict) _ _ h
    (evalIdentity_4.at h₀ 4) (fa.at h₀ 4) (gp.at h₀ 4) (sc.at h₀ 4)
  have heightLeExp := h₀.liftInProof_3 5 fun _ h => p.presentInProof_2 q.maximalIdealEqLog q.sumsImpl _ _ h (la.at h₀ 5) (ce.at h₀ 5) (va.at h₀ 5)
    (starIdentity_2.at h₀ 5) (ch.at h₀ 5) (existsAnalyticAtMulPos.at h₀ 5)
  intro G' h
  refine p.height q.sumsImpl (p.presentInProof_4 q.sumsImpl p.scale p.restrict sr) (p.presentInProof_3 q.maximalIdealEqLog q.sumsImpl p.scale p.restrict)
    _ _ h₀.jumpImpl (fun g N F _ _ y hN => ?_) (finsuppAntidiagIffDegree _ (h₀.powLeJump (by norm_num))) (heightLeExp _ (h₀.powLeJump (by norm_num)))
  obtain ⟨s, n, T, a, b, c, d⟩ := p.free _ h₀.jumpImpl g N F y hN
  exact ⟨s, n, T, a, b, c.trans (h g), d⟩

end Arithmetic.MilnorWood.Cone
