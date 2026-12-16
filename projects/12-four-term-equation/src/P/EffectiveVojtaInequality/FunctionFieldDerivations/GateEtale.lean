module
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition

@[expose] public section

namespace Arithmetic.V.EffectiveForm
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem ChainLiftValidData.at {i : ℕ} (h : ChainLiftValidData G^[99 ^ i] P) (hG : ValuationCondition G) (j : ℕ) (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.factorialBound_2 hij)

theorem ChainLiftValidData.next {i : ℕ} (h : ChainLiftValidData G^[99 ^ i] P) (hG : ValuationCondition G) (hi : i ≤ 99 := by norm_num) :
    ChainLiftValidData (jump G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.powLeJump hi b).trans (h' b)

theorem ValuationCondition.liftInProof_3 (hG : ValuationCondition G) (i : ℕ) (h : ∀ G', Lift G^[99 ^ i] G' → P G') : ChainLiftValidData G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.liftInProof_6 i h')

theorem ValuationCondition.effectiveFormJump (hG : ValuationCondition G) (h : ∀ G', ClosedConditionDimCondition 1 G^[99 ^ 0] G' → P G') : ChainLiftValidData (EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

open SizeCalculus in
theorem countDependent : LiftConditionCondition_5 := by
  intro algOfSizeNatAbs mvPolynomialDistinct count dependent relative root base cramer above quot span simple deriv norm relation readyInProof etale
    normal minpoly integral residueNeEval G G' hG
  have h₀ := hG.1
  have h₁ := h₀.jumpImpl
  have h₂ := h₁.jumpImpl
  have am := h₀.liftInProof_3 0 fun _ h => algOfSizeNatAbs _ _ h
  have co := h₀.liftInProof_3 0 fun _ h => count _ _ h
  have de := h₀.liftInProof_3 1 fun _ h => dependent _ _ h (am.at h₀ 1) (co.at h₀ 1)
  have pMemIdeal := h₀.liftInProof_3 2 fun _ h => relative _ _ h (de.at h₀ 2)
  have aevalMemSubmodule := h₁.effectiveFormJump fun _ h => mvPolynomialDistinct _ _ h ((am.next h₀).at h₁ 0)
  have no := h₁.effectiveFormJump fun _ h => normal _ _ h ((am.next h₀).at h₁ 0) ((pMemIdeal.next h₀).at h₁ 0)
  replace am := (am.next h₀).next h₁
  replace co := (co.next h₀).next h₁
  replace de := (de.next h₀).next h₁
  replace pMemIdeal := (pMemIdeal.next h₀).next h₁
  have toPArithmeticAction := h₂.liftInProof_3 0 fun _ h => root _ _ h
  have boundedDegreePolynomial := h₂.liftInProof_3 1 fun _ h => base _ _ h (toPArithmeticAction.at h₂ 1)
  have cr := h₂.liftInProof_3 0 fun _ h => cramer _ _ h (am.at h₂ 0) (aevalMemSubmodule.at h₂ 0)
  have differentiableOnIdentity := h₂.liftInProof_3 1 fun _ h => above _ _ h (am.at h₂ 1) (cr.at h₂ 1)
  have aLePow := h₂.liftInProof_3 2 fun _ h => quot _ _ h (aevalMemSubmodule.at h₂ 2) (de.at h₂ 2) (boundedDegreePolynomial.at h₂ 2) (differentiableOnIdentity.at h₂ 2)
  have sp := h₂.liftInProof_3 3 fun _ h =>
    span _ _ h (am.at h₂ 3) (aevalMemSubmodule.at h₂ 3) (de.at h₂ 3) (cr.at h₂ 3) (differentiableOnIdentity.at h₂ 3) (aLePow.at h₂ 3)
  have siImpl := h₂.liftInProof_3 0 fun _ h => simple _ _ h
  have natDegreeBound := h₂.liftInProof_3 1 fun _ h => deriv _ _ h (am.at h₂ 1) (aevalMemSubmodule.at h₂ 1) (siImpl.at h₂ 1)
  have nm := h₂.liftInProof_3 0 fun _ h => norm _ _ h (aevalMemSubmodule.at h₂ 0)
  have re := h₂.liftInProof_3 0 fun _ h => relation _ _ h (co.at h₂ 0)
  have etaleLam := h₂.liftInProof_3 1 fun _ h => etale _ _ h readyInProof (re.at h₂ 1)
  have it := h₂.liftInProof_3 4 fun _ h => integral _ _ h minpoly (aevalMemSubmodule.at h₂ 4) (pMemIdeal.at h₂ 4) (sp.at h₂ 4) (no.at h₂ 4)
  have pr := h₂.liftInProof_3 0 fun _ h => residueNeEval _ _ h (aevalMemSubmodule.at h₂ 0) (pMemIdeal.at h₂ 0)
  exact ⟨(am.next h₂) _ hG.2, (aevalMemSubmodule.next h₂) _ hG.2, (de.next h₂) _ hG.2, (pMemIdeal.next h₂) _ hG.2, (aLePow.next h₂) _ hG.2,
    (sp.next h₂) _ hG.2, (siImpl.next h₂) _ hG.2, (natDegreeBound.next h₂) _ hG.2, (nm.next h₂) _ hG.2, (etaleLam.next h₂) _ hG.2,
    (it.next h₂) _ hG.2, (pr.next h₂) _ hG.2⟩

open ModelProximityRelations in
theorem jumpLift_2 (hGGIndepHspanHsize : WittVectorMethod.RationalPointInProof.BallEtaleSizedIteratesData) (lattice : WittVectorMethod.Core.AddSubgroupMatrixCondition_5)
    (finrankCastPos : DegreeOneTransfer.NumberFieldIdealCondition) (denominator : DegreeOneTransfer.NumberFieldLogCondition_2) (specIdentity : UniformlyEncardCondition.PrimeWittVectorCondition)
    (fixed : WittTaylorExpansion.PrimeMvPolynomialCondition) (natDegreeInProof : WittTaylorExpansion.PolynomialMonicCondition_2) (clear : WittTaylorExpansion.PrimeCharPCondition_8) (gateInProof_2 : FinitePlaceCoreTheory.ModelIdealCondition_5)
    (primeSubmoduleMatrix : ∀ (p : ℕ) [Fact p.Prime], WittVectorMethod.BlowupSubstitution.WittVectorCardCondition p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (choice : FinitePlaceCoreTheory.ModelNumberFieldCondition)
    (height : LiftCardConditionCondition_2) (wide : LiftSubmoduleMatrixCondition_2) (algebraicIndependentGtIdeal : LiftSubmoduleMatrixCondition_3) (algebra : EffectiveFormLiftCondition_6)
    (formallySmoothIsLocalRing : LiftSubmoduleMatrixCondition) (flowInProof_2 : SubmoduleMatrixCoreCondition_4) (filterInProof_2 : EffectiveFormLiftCondition_7)
    (numBoundInProof : LiftCondition_84) (trueGt : LiftCondition_15) (merge : EffectiveFormLiftCondition_2) (matrixCard : LiftCondition_125)
    (input : LiftCondition_72) (sumNeClosedBall : EffectiveFormLiftCondition) (matrixNeZero : LiftCondition_78) (trace : LiftCondition_83)
    (weights : LiftCondition_57) (base : LiftCondition_55) (descendsImpl : LiftCondition_60) (lifts : IdealMvPolynomialCondition_9)
    (cover : LiftCondition_8) (wittVector_9 : LiftCondition_95) (taylor : LiftCondition_93)
    (arithmeticEffectiveForm_2 : LiftFacCondition) (family : LiftPrimeCondition_4) (existsMvPolynomialAeval_3 : LiftPrimeCondition_2)
    (classes : LiftPrimeCondition_3) (count : LiftPrimeCondition) (formsImpl : PrimeSubmoduleMatrixCondition) (formula : LiftCondition_31)
    (gate : LiftCondition_197) : CardConditionCondition_3 := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.jumpImpl
  have h₂ := h₁.jumpImpl
  have wi := h₀.liftInProof_3 0 fun _ h => wide _ _ h hc
  have morSubalgebraEndGt := h₀.liftInProof_3 0 fun _ h => algebraicIndependentGtIdeal _ _ h
  have al := h₀.liftInProof_3 1 fun _ h => algebra hGGIndepHspanHsize _ _ h (morSubalgebraEndGt.at h₀ 1)
  have sp := h₀.liftInProof_3 0 fun _ h => formallySmoothIsLocalRing _ _ h
  have sh := h₀.liftInProof_3 0 fun _ h => (flowInProof_2 lattice _ _ h).2
  have st := h₁.effectiveFormJump fun _ h => filterInProof_2 finrankCastPos _ _ h ((wi.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0)
    ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.effectiveFormJump fun _ h => matrixNeZero _ _ h
  have ws := h₁.effectiveFormJump fun _ h => weights _ _ h
  have el := h₁.effectiveFormJump fun _ h => arithmeticEffectiveForm_2 clear _ _ h
  have he := h₂.liftInProof_3 0 fun _ h => height _ _ h
  have re := h₂.liftInProof_3 0 fun _ h => (flowInProof_2 lattice _ _ h).1
  have condInrFilterGt := h₂.liftInProof_3 0 fun _ h => numBoundInProof hGGIndepHspanHsize _ _ h
  have measureInProof_2 := h₂.liftInProof_3 1 fun _ h => trueGt _ _ h (condInrFilterGt.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have toSubmoduleInProof_2 := h₂.liftInProof_3 1 fun _ h => merge finrankCastPos denominator _ _ h (re.at h₂ 1)
  have subIsSymm := h₂.liftInProof_3 0 fun _ h => matrixCard _ _ h
  have matrixInProof := h₂.liftInProof_3 0 fun _ h => input hGGIndepHspanHsize _ _ h (sp.at h₂ 0)
  have aevalMemSubmodule := h₂.liftInProof_3 2 fun _ h => sumNeClosedBall denominator _ _ h (measureInProof_2.at h₂ 2) (toSubmoduleInProof_2.at h₂ 2) (subIsSymm.at h₂ 2) (matrixInProof.at h₂ 2)
    (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.liftInProof_3 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have boundedDegreePolynomial := h₂.liftInProof_3 0 fun _ h => base _ _ h
  have fd := h₂.liftInProof_3 1 fun _ h => descendsImpl specIdentity _ _ h (tr.at h₂ 1)
  have pf := h₂.liftInProof_3 3 fun _ h => cover lifts _ _ h (ws.at h₂ 3) (boundedDegreePolynomial.at h₂ 3) (fd.at h₂ 3) (aevalMemSubmodule.at h₂ 3)
  have differentiableOnGtEval := h₂.liftInProof_3 0 fun _ h => wittVector_9 fixed natDegreeInProof _ _ h
  have ta := h₂.liftInProof_3 1 fun _ h => taylor clear _ _ h (differentiableOnGtEval.at h₂ 1)
  have fa := h₂.liftInProof_3 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.liftInProof_3 0 fun _ h => existsMvPolynomialAeval_3 _ _ h
  have cc := h₂.liftInProof_3 0 fun _ h => classes _ _ h
  have cn := h₂.liftInProof_3 0 fun _ h => count _ _ h
  have arrGt := h₂.liftInProof_3 1 fun _ h => formsImpl gateInProof_2 primeSubmoduleMatrix _ _ h (un.at h₂ 1)
  have cf := h₂.liftInProof_3 4 fun _ h => formula _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.liftInProof_3 5 fun _ h => gate choice _ _ h (arrGt.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open Field in
theorem liftHeight_2 (dual : DualCondition_2) (mulIdentity_31 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3)
    (arithmeticCondition_172 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_22) (minor : DerivationCharZeroTheory.CharZeroDerivationCondition_11) (matrixInProof_75 : MvPolynomialPolynomialRootClsData.MatrixDetCondition_12)
    (free : MvPolynomialPolynomialRootClsData.CharZeroIntermediateFieldCondition_8) (covers : MvPolynomialPolynomialRootClsData.MvPolynomialPolynomialCondition)
    (identities : MvPolynomialPolynomialRootClsData.ModelAevalConditionCondition) (compare : CharZeroCondition.NumberFieldAbsoluteValueCondition_2) (height : LiftCardConditionCondition_2)
    (tangent : LiftCardConditionCondition_3) (lift : CharZeroMvPolynomialCondition_5) (etale : MvPolynomialSpecialisesCondition) (intermediateFieldAdjoin_5 : DualConditionLiftCondition_5)
    (basis : DualConditionLiftCondition_4) (point : LiftCondition_33) (mvPolynomialDistinct : LiftCondition_52) (deriv : LiftCondition_77)
    (generator : LiftCondition_29) (exchange : LiftCondition_89) (tree : LiftCondition_74)
    (model : LiftCondition_61) (gate : LiftEffectiveFormCondition) (choice : LiftCondition_59) (root : LiftCondition_92)
    (contraction : LiftCondition_56) (relation : LiftEffectiveFormCondition_2) (step : EffectiveFormLiftCondition_4) : ModelConditionCondition_6 := by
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
  have ga := h₀.liftInProof_3 2 fun _ h => gate _ _ h (la.at h₀ 2) (finsuppAntidiagIffDegree.at h₀ 2) (lamBinEntropy.at h₀ 2)
  have toPArithmeticAction := h₀.liftInProof_3 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.liftInProof_3 1 fun _ h =>
    contraction (choice mulIdentity_31 ext) arithmeticCondition_172 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (toPArithmeticAction.at h₀ 1)
  have sr := h₀.liftInProof_3 3 fun _ h => relation compare _ _ h (la.at h₀ 3) (comapInProof_2.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.liftInProof_3 4 fun _ h => step (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (singleMembership.at h₀ 4) (evalIdentity_4.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

open HeightBounds in
theorem liftHeight (dual : DualCondition_2) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (le : CharZeroCondition.NumberFieldInfinitePlaceCondition_2)
    (euler : valuationInProof.SystemOrderReductionHypotheses) (sum : PairForm.NumberFieldFinitePlaceCondition_3) (count : PairForm.PairNumberFieldCondition)
    (height : LiftCardConditionCondition_2) (tangent : LiftCardConditionCondition_3) (point : Field.LiftCondition_33)
    (mvPolynomialDistinct : Field.LiftCondition_52) (frames : LiftCondition_13) (quot : LiftCondition_26)
    (maximalIdealEqLog : LiftCondition_34) (mvPolynomialInProof_49 : LiftCondition_46) (normal : LiftCondition_23) (comapBound : SystemLeadCondition_6)
    (algebraicIndependentIdentity : LiftCondition_27) (algebraMapIff : LiftCondition_22) (integers : LiftCondition_94) (zero : LiftCondition_44)
    (formsImpl : LiftCondition_48) (hypersurfaceImpl : LiftCondition_28) (field : LiftDualConditionCondition_2)
    (normLeEval : LiftDualConditionCondition_3) (expansionInProof_3 : LiftDualConditionCondition) (impArithmeticGt : DualConditionCondition) : ModelConditionCondition_4 := by
  intro G G' hG (la : ChainLiftValidData G^[99 ^ 0] _) (normedFieldEqNorm : ChainLiftValidData G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.liftInProof_3 0 fun _ h => height _ _ h
  have ta := h₀.liftInProof_3 0 fun _ h => tangent _ _ h
  have evalIdentity_4 := h₀.liftInProof_3 0 fun _ h => point _ _ h (la.at h₀ 0)
  have comapInProof_2 := h₀.liftInProof_3 1 fun _ h => mvPolynomialDistinct _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.liftInProof_3 1 fun _ h => frames le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (normedFieldEqNorm.at h₀ 1)
  have matrixInProof_17 := h₀.liftInProof_3 2 fun _ h => quot _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.liftInProof_3 0 fun _ h => maximalIdealEqLog _ _ h
  have ho := h₀.liftInProof_3 0 fun _ h => mvPolynomialInProof_49 _ _ h
  have nb := h₀.liftInProof_3 3 fun _ h => normal euler _ _ h (matrixInProof_17.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.liftInProof_3 4 fun _ h => algebraicIndependentIdentity comapBound _ _ h (nb.at h₀ 4)
  have mapMulMulNeZeroEq := h₀.liftInProof_3 3 fun _ h => algebraMapIff _ _ h (matrixInProof_17.at h₀ 3)
  have it := h₀.liftInProof_3 4 fun _ h => integers _ _ h (mapMulMulNeZeroEq.at h₀ 4)
  have nz := h₀.liftInProof_3 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have baseSuppIdentity := h₀.liftInProof_3 1 fun _ h => formsImpl _ _ h (nz.at h₀ 1)
  have hy := h₀.liftInProof_3 5 fun _ h => hypersurfaceImpl _ _ h (baseSuppIdentity.at h₀ 5) (ga.at h₀ 5)
  have rangeIdentity_3 := h₀.liftInProof_3 2 fun _ h => field _ _ h (la.at h₀ 2) (comapInProof_2.at h₀ 2) (fr.at h₀ 2)
  have toAffinePoint := h₀.liftInProof_3 0 fun _ h => normLeEval _ _ h (la.at h₀ 0)
  have vandermondeEqProd := h₀.liftInProof_3 3 fun _ h => expansionInProof_3 sum count _ _ h (la.at h₀ 3) (evalIdentity_4.at h₀ 3) (toAffinePoint.at h₀ 3) (rangeIdentity_3.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (mapMulMulNeZeroEq.next h₀) _ hG.2, (it.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    impArithmeticGt dual ext _ ((vandermondeEqProd.next h₀) _ hG.2)⟩

end Arithmetic.V.EffectiveForm
