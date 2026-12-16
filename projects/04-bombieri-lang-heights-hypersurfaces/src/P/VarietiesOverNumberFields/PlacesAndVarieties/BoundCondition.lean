module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.GateEtale

@[expose] public section

namespace Arithmetic.CompleteVarieties
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting

structure DualDualConditionExpansionData : Prop where
  wedge : KaehlerDifferentialAlgebraMap
  evaluation : NumberFieldCharZeroCondition
  basis : NumberFieldCharZeroCondition_9
  residueNeEval : NumberFieldIntermediateField_5
  dual : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5
  hcardToFinset : HeightTransferImpl.LiftCondition_25
  transfer : HeightTransferImpl.LiftCondition_30
  sections : LangImpl.LangCondition_6
  computablePredGtPrime : ComputableJumpCondition

structure BoundCondition : Prop where
  weakInProof_7 : LinearOrderedCommGroupWithZeroInProof_2
  weakInProof_12 : FormallySmoothDerivationCondition
  weakInProof_10 : IdealDerivationCondition
  weakInProof_11 : IsLocalRingFlatCondition
  weakInProof_6 : IsLocalRingDerivationCondition
  localFrame : ArithmeticCondition_119
  centre : ValuationSubringAlgebraMapCondition_7
  addSubgroupInProof_8 : IsDomainIsFractionRingCondition
  valueIdentity : AffineOpensCondition
  weakInProof_4 : AffineOpensValuationSubringCondition_2
  arithmeticCondition_21 : ArithmeticCondition_202
  parameters : NumberFieldIsClosedCondition
  rank : RankDimCondition
  arithmeticCondition_54 : ArithmeticCondition_248
  arithmeticCondition_42 : ArithmeticCondition_233
  maximalIdealEqLog : NumberFieldPlaceCondition
  langCondition_8 : LangCondition_2
  infinitePlaceMult : LiftLangConditionCondition
  langCondition_19 : LangCondition_3
  weakInProof_8 : LiftLangCondition_3
  weakInProof_9 : LangErrCondition
  genericPoint : LiftCondition_184
  liftCondition_128 : LiftCondition_21
  dualBasis : LiftCondition_24
  weakInProof_13 : TowerConditionArithmeticCondition
  errGt : LiftCondition_4
  weakInProof_5 : IsTranscendenceBasisMvPolynomial
  weakInProof_3 : AlgebraicIndependentMvPolynomial
  arithmeticCondition_33 : ArithmeticCondition_82
  atlas : ArithmeticCondition_15
  arithmeticCondition_29 : ArithmeticCondition_34
  arithmeticInProof_102 : ArithmeticCondition_175
  weakInProof : AffineOpensOpensCondition
  arithmeticInProof_95 : ArithmeticCondition_33
  arithmeticCondition_40 : ArithmeticCondition_147
  weakInProof_2 : ClosedsSupportIdentityCondition
  placesOver : ArithmeticCondition_307
  arithmeticCondition_37 : ArithmeticCondition_9
  adjoinRange_6 : ArithmeticCondition_57

theorem jumpInProof_8 (k : DualDualConditionExpansionData) (s : BoundCondition) {G : ℕ → ℕ} (h₀ : ValuationCondition G) (hGGIndepHspanHsize : ChainLiftValidData G ExistsLiftAllPowGtLangData) :
    NumberFieldPointCondition (jump (jump G)) ∧ NumberFieldPointCondition_5 (jump (jump G)) ∧
      (ChainLiftValidData G mvPolynomialMatrix.PairCardCondition_2 → NumberFieldPointCondition_2 (jump (jump G))) := by
  have basis := s.arithmeticCondition_21 s.addSubgroupInProof_8
  have frame := s.arithmeticCondition_54 (s.localFrame s.weakInProof_7 s.weakInProof_12 s.weakInProof_10
    s.weakInProof_11 s.weakInProof_6) s.weakInProof_4 basis s.parameters s.rank k.wedge
  have cr : ChainLiftValidData (jump G)^[99 ^ 0] NumberFieldBasisCondition_9 := h₀.effectiveFormJump fun _ h =>
    s.liftCondition_128 frame s.rank k.evaluation _ _ h (hGGIndepHspanHsize _ fun _ => le_rfl).existsLift.1
  have up : ∀ {P}, ChainLiftValidData G P → ChainLiftValidData (jump G)^[99 ^ 0] P := fun h _ h' => h _ fun b => (h₀.xLeJump b).trans (h' b)
  have tendstoGtCoeff := up hGGIndepHspanHsize
  have h₁ := h₀.jumpImpl
  generalize jump G = H at cr up tendstoGtCoeff h₁
  have bGt : ∀ i, SizeCalculus.ModelCondition H^[99 ^ i] := fun i => (tendstoGtCoeff.at h₁ i (Nat.zero_le i)).existsLift.1
  have ce := h₁.liftInProof_3 0 fun _ h => k.hcardToFinset _ _ h
  have wittVector_6 := h₁.liftInProof_3 0 fun _ h => k.transfer _ _ h (bGt 0) (tendstoGtCoeff.at h₁ 0).existsLift.2.2.2.2.2.2.1
  have hs := h₁.liftInProof_3 0 fun _ h =>
    k.sections _ _ h (bGt 0) (tendstoGtCoeff.at h₁ 0).existsLift.2.2.2.2.2.2.2.1 (tendstoGtCoeff.at h₁ 0).encardInProof
  have gp := h₁.liftInProof_3 0 fun _ h => s.genericPoint _ _ h (bGt 0)
  have pt := h₁.liftInProof_3 1 fun _ h => s.langCondition_8 s.maximalIdealEqLog _ _ h (bGt 1) (wittVector_6.at h₁ 1)
  have submoduleInProof_37 := h₁.liftInProof_3 1 fun _ h => (s.infinitePlaceMult s.maximalIdealEqLog _ _ h (bGt 1) (ce.at h₁ 1)).2 (tendstoGtCoeff.at h₁ 1).vojtaConstArithmetic
  have fa := h₁.liftInProof_3 2 fun _ h => s.langCondition_19 s.maximalIdealEqLog _ _ h (bGt 2) (ce.at h₁ 2) (pt.at h₁ 2)
  have arithmeticActionDistBound := h₁.liftInProof_3 2 fun _ h => s.weakInProof_8 s.maximalIdealEqLog _ _ h (bGt 2) (pt.at h₁ 2)
  have hb := h₁.liftInProof_3 2 fun _ h => s.weakInProof_9 s.maximalIdealEqLog _ _ h (bGt 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have toAffinePoint := h₁.liftInProof_3 2 fun _ h => s.weakInProof_13 s.maximalIdealEqLog s.centre _ _ h (bGt 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := s.errGt s.maximalIdealEqLog (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.arithmeticCondition_42 s.weakInProof_4 basis k.wedge) _ _ (h₁.liftInProof_6 3 (h₁.powLeJump (by norm_num))) (bGt 3)
    (gp.at h₁ 3) (toAffinePoint.at h₁ 3) (cr.at h₁ 3) (fa.at h₁ 3) (arithmeticActionDistBound.at h₁ 3) (hb.at h₁ 3)
  refine ⟨toAffinePoint _ (h₁.powLeJump (by norm_num)), top.2 (submoduleInProof_37.at h₁ 3), fun elimInProof_3 => top.1 ?_⟩
  exact (h₁.liftInProof_3 1 fun _ h => (s.infinitePlaceMult s.maximalIdealEqLog _ _ h (bGt 1) (ce.at h₁ 1)).1 ((up elimInProof_3).at h₁ 1)).at h₁ 3

theorem explicitInequalities (k : DualDualConditionExpansionData) (s : BoundCondition) (w : ValuationConditionAckCondition) (e : ValuationConditionJumpAckCondition) : ExplicitInequalitiesImpl := by
  have two : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[2] G = f (f G) := fun _ _ => rfl
  have a := jumpInProof_8 k s w.1 w.2.2
  have b := jumpInProof_8 k s e.1 fun _ h => (e.2.2 _ h).weak
  unfold ExplicitInequalitiesImpl finrankBound_6 ackInProof
  rw [two, two]
  exact ⟨⟨k.computablePredGtPrime _ (k.computablePredGtPrime _ e.2.1), b.2.2 fun _ h => (e.2.2 _ h).vojtaConstArithmetic⟩,
    k.computablePredGtPrime _ (k.computablePredGtPrime _ w.2.1), a.2.1, a.1⟩

theorem atlasValueIdentity (k : DualDualConditionExpansionData) (s : BoundCondition) (h : ExplicitInequalitiesImpl) :
    NumberFieldClosedsCondition ∧ NumberFieldClosedsCondition_4 ∧ NumberFieldClosedsCondition_3 ∧ NumberFieldClosedsCondition_2 ∧ NumberFieldClosedsCondition_5 := by
  have atlas := s.atlas k.residueNeEval s.valueIdentity s.addSubgroupInProof_8 (s.arithmeticCondition_21 s.addSubgroupInProof_8)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.arithmeticInProof_102 s.maximalIdealEqLog
  have of := s.arithmeticCondition_37 s.maximalIdealEqLog atlas
    (s.arithmeticCondition_29 (s.arithmeticCondition_33 s.weakInProof_5 s.weakInProof_3) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.arithmeticInProof_95 s.maximalIdealEqLog poly s.weakInProof) s.weakInProof_2 _ h.2.2.2
  have pr := s.adjoinRange_6 s.maximalIdealEqLog (s.arithmeticCondition_40 s.maximalIdealEqLog) s.weakInProof_2 (s.placesOver s.maximalIdealEqLog)
  have elimInProof_3 := (of _).1 h.1.2
  have weak := (of _).2 h.2.2.1
  exact ⟨elimInProof_3, weak, (pr.1 elimInProof_3).1, (pr.1 elimInProof_3).2, pr.2 weak⟩

end Arithmetic.CompleteVarieties
