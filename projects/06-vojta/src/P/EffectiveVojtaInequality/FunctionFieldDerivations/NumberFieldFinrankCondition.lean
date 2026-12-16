import P.EffectiveVojtaInequality.FunctionFieldDerivations.GateEtale
import P.EffectiveVojtaInequality.FunctionFieldDerivations.VojtaBound

namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open Arithmetic.V
open Arithmetic.V.EffectiveForm (ValuationCondition jump Lift ClosedConditionDimCondition ChainLiftValidData NumberFieldCardCondition_2 LiftCardConditionCondition_2 LiftCardConditionCondition_3)

def CardConditionCondition_3 : Prop := ∀ G G', ClosedConditionDimCondition 3 G G' → HouseConditionCondition G → ModelIdealCondition_2 G'
def ModelConditionCondition_6 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → ChainLiftValidData G EffectiveForm.SizeCalculus.ModelCondition → ChainLiftValidData G ModelIdealCondition_2 → MvPolynomialCardCondition_22 G'
def ModelConditionCondition_8 : Prop := ∀ G G', ClosedConditionDimCondition 2 G G' → NumberFieldCardCondition_2 G → MvPolynomialCardCondition_22 G → MvPolynomialCardCondition_25 G'
def ModelConditionCondition_4 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → ChainLiftValidData G EffectiveForm.SizeCalculus.ModelCondition → ChainLiftValidData G MvPolynomialCardCondition_25 → ArithmeticAllDegreesFormCondition_8 G'

structure NumberFieldFinrankCondition_20 : Prop where
  logInProof : NumberFieldLogFinrankCondition
  remainder : NumberFieldInfinitePlaceCondition
  denominator : NumberFieldAbcStatementCondition
  cancel : NumberFieldCondition_5
  mvPolynomialNorm : NumberFieldTraceCondition_2
  idealInProof_30 : NumberFieldInfinitePlaceCondition_5
  isSchemeTheoreticallyDominantSpec : NumberFieldCardCondition_10
  place : NumberFieldUnivCondition
  choice : ModelNumberFieldCondition

open EffectiveForm.ModelProximityRelations in
theorem jumpLift_2 (f : NumberFieldFinrankCondition_20) (hGGIndepHspanHsize : WittVectorMethod.RationalPointInProof.BallEtaleSizedIteratesData) (specIdentity : UniformlyEncardCondition.PrimeWittVectorCondition) (fixed : WittTaylorExpansion.PrimeMvPolynomialCondition)
    (natDegreeInProof : WittTaylorExpansion.PolynomialMonicCondition_2) (clear : WittTaylorExpansion.PrimeCharPCondition_8) (gateInProof_2 : FinitePlaceCoreTheory.ModelIdealCondition_5)
    (primeSubmoduleMatrix : ∀ (p : ℕ) [Fact p.Prime], WittVectorMethod.BlowupSubstitution.WittVectorCardCondition p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (height : LiftCardConditionCondition_2)
    (formallySmoothIsLocalRing : LiftSubmoduleMatrixCondition) (numBoundInProof : LiftCondition_84) (matrixCard : LiftCondition_125)
    (input : LiftCondition_72) (matrixNeZero : LiftCondition_78) (trace : LiftCondition_83) (weights : LiftCondition_57)
    (base : LiftCondition_55) (descendsImpl : LiftCondition_60) (wittVector_9 : LiftCondition_95) (taylor : LiftCondition_93)
    (arithmeticEffectiveForm_2 : LiftFacCondition) (family : LiftPrimeCondition_4) (existsMvPolynomialAeval_3 : LiftPrimeCondition_2)
    (classes : LiftPrimeCondition_3) (count : LiftPrimeCondition) (formsImpl : PrimeSubmoduleMatrixCondition) (wide : EffectiveFormLiftCondition_8)
    (short : EffectiveFormLiftCondition_5) (algebra : ExplicitInequalitiesImpl.EffectiveFormLiftCondition_6) (filterInProof_2 : ExplicitInequalitiesImpl.EffectiveFormLiftCondition_7)
    (trueGt : EffectiveFormLiftCondition_3) (merge : ExplicitInequalitiesImpl.EffectiveFormLiftCondition_2) (sumNeClosedBall : ExplicitInequalitiesImpl.EffectiveFormLiftCondition)
    (lifts : ExplicitInequalitiesImpl.IdealMvPolynomialCondition_9) (cover : ExplicitInequalitiesImpl.LiftCondition_8) (formula : ExplicitInequalitiesImpl.LiftCondition_31)
    (gate : EffectiveFormLiftCondition_9) : CardConditionCondition_3 := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.jumpImpl
  have h₂ := h₁.jumpImpl
  have wi := h₀.liftInProof_3 0 fun _ h => wide f.logInProof _ _ h hc
  have al := h₀.liftInProof_3 0 fun _ h => algebra hGGIndepHspanHsize _ _ h
  have sp := h₀.liftInProof_3 0 fun _ h => formallySmoothIsLocalRing _ _ h
  have sh := h₀.liftInProof_3 0 fun _ h => short f.mvPolynomialNorm f.remainder _ _ h
  have st := h₀.liftInProof_3 1 fun _ h => filterInProof_2 f.logInProof f.cancel _ _ h (wi.at h₀ 1) (al.at h₀ 1) (sh.at h₀ 1) (sp.at h₀ 1)
  replace st := (st.next h₀).next h₁
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.effectiveFormJump fun _ h => matrixNeZero _ _ h
  have ws := h₁.effectiveFormJump fun _ h => weights _ _ h
  have el := h₁.effectiveFormJump fun _ h => arithmeticEffectiveForm_2 clear _ _ h
  have he := h₂.liftInProof_3 0 fun _ h => height _ _ h
  have condInrFilterGt := h₂.liftInProof_3 0 fun _ h => numBoundInProof hGGIndepHspanHsize _ _ h
  have measureInProof_2 := h₂.liftInProof_3 1 fun _ h => trueGt f.logInProof _ _ h (condInrFilterGt.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have toSubmoduleInProof_2 := h₂.liftInProof_3 0 fun _ h => merge f.idealInProof_30 f.isSchemeTheoreticallyDominantSpec f.place _ _ h
  have subIsSymm := h₂.liftInProof_3 0 fun _ h => matrixCard _ _ h
  have matrixInProof := h₂.liftInProof_3 0 fun _ h => input hGGIndepHspanHsize _ _ h (sp.at h₂ 0)
  have aevalMemSubmodule := h₂.liftInProof_3 2 fun _ h =>
    sumNeClosedBall f.logInProof f.denominator _ _ h (measureInProof_2.at h₂ 2) (toSubmoduleInProof_2.at h₂ 2) (subIsSymm.at h₂ 2) (matrixInProof.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.liftInProof_3 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have boundedDegreePolynomial := h₂.liftInProof_3 0 fun _ h => base _ _ h
  have fd := h₂.liftInProof_3 1 fun _ h => descendsImpl specIdentity _ _ h (tr.at h₂ 1)
  have pf := h₂.liftInProof_3 3 fun _ h => cover f.logInProof lifts _ _ h (ws.at h₂ 3) (boundedDegreePolynomial.at h₂ 3) (fd.at h₂ 3) (aevalMemSubmodule.at h₂ 3)
  have differentiableOnGtEval := h₂.liftInProof_3 0 fun _ h => wittVector_9 fixed natDegreeInProof _ _ h
  have ta := h₂.liftInProof_3 1 fun _ h => taylor clear _ _ h (differentiableOnGtEval.at h₂ 1)
  have fa := h₂.liftInProof_3 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.liftInProof_3 0 fun _ h => existsMvPolynomialAeval_3 _ _ h
  have cc := h₂.liftInProof_3 0 fun _ h => classes _ _ h
  have cn := h₂.liftInProof_3 0 fun _ h => count _ _ h
  have arrGt := h₂.liftInProof_3 1 fun _ h => formsImpl gateInProof_2 primeSubmoduleMatrix _ _ h (un.at h₂ 1)
  have cf := h₂.liftInProof_3 4 fun _ h => formula f.logInProof _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.liftInProof_3 5 fun _ h => gate f.logInProof f.choice _ _ h (arrGt.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open EffectiveForm.Field in
theorem liftHeight_2 (bGt : NumberFieldLogCondition) (logInProof : NumberFieldLogFinrankCondition) (dual : DualCondition_2) (mulIdentity_31 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5)
    (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (arithmeticCondition_172 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_22) (minor : DerivationCharZeroTheory.CharZeroDerivationCondition_11)
    (matrixInProof_75 : MvPolynomialPolynomialRootClsData.MatrixDetCondition_12) (free : MvPolynomialPolynomialRootClsData.CharZeroIntermediateFieldCondition_8) (covers : MvPolynomialPolynomialRootClsData.MvPolynomialPolynomialCondition)
    (identities : MvPolynomialPolynomialRootClsData.ModelAevalConditionCondition) (compare : CharZeroCondition.NumberFieldAbsoluteValueCondition_2) (height : LiftCardConditionCondition_2)
    (tangent : LiftCardConditionCondition_3) (lift : CharZeroMvPolynomialCondition_5) (etale : MvPolynomialSpecialisesCondition) (intermediateFieldAdjoin_5 : DualConditionLiftCondition_5)
    (basis : DualConditionLiftCondition_4) (point : LiftCondition_33) (mvPolynomialDistinct : LiftCondition_52) (deriv : LiftCondition_77)
    (generator : LiftCondition_29) (exchange : LiftCondition_89) (tree : LiftCondition_74)
    (model : LiftCondition_61) (choice : LiftCondition_59) (root : LiftCondition_92) (contraction : LiftCondition_56)
    (gate : ExplicitInequalitiesImpl.LiftEffectiveFormCondition) (relation : ExplicitInequalitiesImpl.LiftEffectiveFormCondition_2) (step : ExplicitInequalitiesImpl.EffectiveFormLiftCondition_4) : ModelConditionCondition_6 := by
  intro G G' hG (la : ChainLiftValidData G^[99 ^ 0] _) (lamBinEntropy : ChainLiftValidData G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.liftInProof_3 0 fun _ h => height _ _ h
  have ta := h₀.liftInProof_3 0 fun _ h => tangent _ _ h
  have singleMembership := h₀.liftInProof_3 0 fun _ h => intermediateFieldAdjoin_5 dual lift etale _ _ h (la.at h₀ 0)
  have evalIdentity_4 := h₀.liftInProof_3 0 fun _ h => point _ _ h (la.at h₀ 0)
  have comapInProof_2 := h₀.liftInProof_3 1 fun _ h => mvPolynomialDistinct _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.liftInProof_3 0 fun _ h => deriv _ _ h (la.at h₀ 0)
  have ge := h₀.liftInProof_3 0 fun _ h => generator _ _ h (la.at h₀ 0)
  have ex := h₀.liftInProof_3 0 fun _ h => exchange _ _ h (la.at h₀ 0)
  have finsuppAntidiagIffDegree := h₀.liftInProof_3 1 fun _ h =>
    model free covers identities (tree matrixInProof_75) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.liftInProof_3 2 fun _ h => gate logInProof _ _ h (la.at h₀ 2) (finsuppAntidiagIffDegree.at h₀ 2) (lamBinEntropy.at h₀ 2)
  have toPArithmeticAction := h₀.liftInProof_3 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.liftInProof_3 1 fun _ h =>
    contraction (choice mulIdentity_31 ext) arithmeticCondition_172 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (toPArithmeticAction.at h₀ 1)
  have sr := h₀.liftInProof_3 3 fun _ h => relation bGt compare _ _ h (la.at h₀ 3) (comapInProof_2.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.liftInProof_3 4 fun _ h => step bGt (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (singleMembership.at h₀ 4) (evalIdentity_4.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

theorem stepFinal (bGt : NumberFieldLogCondition) (normLeEval : EffectiveForm.ValuationConditionJumpCondition) (level : AbcStatementRelativeInequalityAt_2) (final : LiftConditionLiftCondition) :
    ModelConditionCondition_8 := fun G _ h next step =>
  final bGt _ _ ((normLeEval G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2 (level bGt G _ ⟨h.1, fun _ => le_rfl⟩ next step)

theorem liftHeight (bGt : NumberFieldLogCondition) (dual : DualCondition_2) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (le : CharZeroCondition.NumberFieldInfinitePlaceCondition_2)
    (euler : valuationInProof.SystemOrderReductionHypotheses) (sum : PairForm.NumberFieldFinitePlaceCondition_3) (count : PairForm.PairNumberFieldCondition)
    (height : LiftCardConditionCondition_2) (tangent : LiftCardConditionCondition_3) (point : EffectiveForm.Field.LiftCondition_33)
    (mvPolynomialDistinct : EffectiveForm.Field.LiftCondition_52) (maximalIdealEqLog : EffectiveForm.HeightBounds.LiftCondition_34)
    (mvPolynomialInProof_49 : EffectiveForm.HeightBounds.LiftCondition_46) (zero : EffectiveForm.HeightBounds.LiftCondition_44) (formsImpl : EffectiveForm.HeightBounds.LiftCondition_48)
    (normLeEval : EffectiveForm.HeightBounds.LiftDualConditionCondition_3) (frames : LiftCondition_13) (quot : LiftCondition_26) (normal : LiftCondition_23)
    (algebraicIndependentIdentity : LiftCondition_27) (algebraMapIff : LiftCondition_22) (hypersurfaceImpl : LiftCondition_28) (field : LiftDualConditionCondition_2)
    (expansionInProof_3 : LiftDualConditionCondition) (impArithmeticGt : DualConditionCondition) : ModelConditionCondition_4 := by
  intro G G' hG (la : ChainLiftValidData G^[99 ^ 0] _) (normedFieldEqNorm : ChainLiftValidData G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.liftInProof_3 0 fun _ h => height _ _ h
  have ta := h₀.liftInProof_3 0 fun _ h => tangent _ _ h
  have evalIdentity_4 := h₀.liftInProof_3 0 fun _ h => point _ _ h (la.at h₀ 0)
  have comapInProof_2 := h₀.liftInProof_3 1 fun _ h => mvPolynomialDistinct _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.liftInProof_3 1 fun _ h => frames bGt le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (normedFieldEqNorm.at h₀ 1)
  have matrixInProof_17 := h₀.liftInProof_3 2 fun _ h => quot bGt _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.liftInProof_3 0 fun _ h => maximalIdealEqLog _ _ h
  have ho := h₀.liftInProof_3 0 fun _ h => mvPolynomialInProof_49 _ _ h
  have nb := h₀.liftInProof_3 3 fun _ h => normal bGt euler _ _ h (matrixInProof_17.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.liftInProof_3 4 fun _ h => algebraicIndependentIdentity bGt _ _ h (nb.at h₀ 4)
  have mapMulMulNeZeroEq := h₀.liftInProof_3 3 fun _ h => algebraMapIff bGt _ _ h (matrixInProof_17.at h₀ 3)
  have nz := h₀.liftInProof_3 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have baseSuppIdentity := h₀.liftInProof_3 1 fun _ h => formsImpl _ _ h (nz.at h₀ 1)
  have hy := h₀.liftInProof_3 5 fun _ h => hypersurfaceImpl bGt _ _ h (baseSuppIdentity.at h₀ 5) (ga.at h₀ 5)
  have rangeIdentity_3 := h₀.liftInProof_3 2 fun _ h => field bGt _ _ h (la.at h₀ 2) (comapInProof_2.at h₀ 2) (fr.at h₀ 2)
  have toAffinePoint := h₀.liftInProof_3 0 fun _ h => normLeEval _ _ h (la.at h₀ 0)
  have vandermondeEqProd := h₀.liftInProof_3 3 fun _ h =>
    expansionInProof_3 bGt sum count _ _ h (la.at h₀ 3) (evalIdentity_4.at h₀ 3) (toAffinePoint.at h₀ 3) (rangeIdentity_3.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (mapMulMulNeZeroEq.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    impArithmeticGt dual ext _ ((vandermondeEqProd.next h₀) _ hG.2)⟩

theorem vojtaBoundBlockSize (bGt : NumberFieldLogCondition) (normLeEval : EffectiveForm.ValuationConditionJumpCondition) (base : ValuationConditionBaseBoundCondition) (next : EffectiveForm.LiftCardConditionCondition)
    (size : EffectiveForm.CardConditionCondition_4) (gate : CardConditionCondition_3) (step : ModelConditionCondition_6) (algebraicIndependentGtIdeal : ModelConditionCondition_8) (szpiroCount : ModelConditionCondition_4) {B : ℕ → ℕ}
    (maxInProof_9 : HouseConditionCondition B) : ArithmeticAllDegreesFormCondition_8 (vojtaBoundImpl B) := by
  obtain ⟨h₀, hc⟩ := base bGt B maxInProof_9
  unfold vojtaBoundImpl
  generalize baseBoundImpl B = G at h₀ hc
  have up : ∀ i j, ClosedConditionDimCondition i G (jump^[i + j] G) := (normLeEval _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, ValuationCondition (jump^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (normLeEval _ ih).2.2.1
  have mid : ∀ i j, ClosedConditionDimCondition j (jump^[i] G) (jump^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : MvPolynomialCardCondition_22 (jump^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : NumberFieldCardCondition_2 (jump^[4] G) := next _ _ ((normLeEval _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact szpiroCount _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => algebraicIndependentGtIdeal _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
