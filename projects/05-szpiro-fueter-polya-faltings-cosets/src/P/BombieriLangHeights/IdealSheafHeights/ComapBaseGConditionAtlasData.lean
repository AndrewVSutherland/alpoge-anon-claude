module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition
public import P.VarietiesOverNumberFields.PlacesAndVarieties.BoundCondition

@[expose] public section

namespace Arithmetic.CompleteVarieties.IdealSheafHeights
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting

structure ComapBaseGConditionAtlasData : Prop where
  atlasInProof_3 : AffineOpensValuationSubringCondition
  comap : CharZeroValuationSubringCondition_24
  base : NumberFieldCharZeroCondition_5
  langInProof : GCondition_8
  liftCondition_86 : LiftCondition_154
  generators : IdealSheafDataSupportCondition
  arithmeticInProof_95 : ArithmeticCondition_33
  tagInProof_2 : LiftLiftConditionCondition
  atlasInProof : LiftLiftConditionCondition_10
  errGt : LiftCondition_4
  atlasInProof_2 : ArithmeticConditionCondition_14
  mvPolynomialLeCard : IsCMConditionCardConditionCondition

theorem jumpInProof_14 (k : CharZeroIntermediateFieldCondition_4.DualDualConditionExpansionData) (l : CharZeroIntermediateFieldCondition_4.BirationalData) (p : ComapBaseGConditionAtlasData) {G : ℕ → ℕ} (h₀ : ValuationCondition G)
    (bGt : ChainLiftValidData G SizeCalculus.ModelCondition) : ChainLiftValidData (jump (jump G))^[99 ^ 1] PairAlgOfSizeCondition_3 := by
  replace bGt : ChainLiftValidData G^[99 ^ 0] SizeCalculus.ModelCondition := bGt
  have h₁ := h₀.jumpImpl
  have h₂ := h₁.jumpImpl
  have valuationIdentity_7 := l.pole (l.finite k.pole l.place)
  have ce := h₀.liftInProof_3 0 fun _ h => k.hcardToFinset _ _ h
  have toPArithmeticAction := h₀.liftInProof_3 0 fun _ h => k.root _ _ h (bGt.at h₀ 0)
  have auxTerm := h₀.liftInProof_3 0 fun _ h => k.minpoly _ _ h (bGt.at h₀ 0)
  have fa := h₀.liftInProof_3 1 fun _ h => k.factor _ _ h (bGt.at h₀ 1) (toPArithmeticAction.at h₀ 1)
  have al := h₀.liftInProof_3 1 fun _ h => l.isAlgebraicAdjoin valuationIdentity_7 _ _ h (bGt.at h₀ 1) (ce.at h₀ 1) (auxTerm.at h₀ 1)
  have siImpl := h₀.liftInProof_3 2 fun _ h => l.simple _ _ h (bGt.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have finsuppAntidiagIffDegree := h₁.effectiveFormJump fun _ h => l.model _ _ h ((bGt.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((siImpl.next h₀).at h₁ 0)
  have differentiableOnIdentity := h₁.effectiveFormJump fun _ h => k.isAlgebraicAdjoin _ _ h ((bGt.next h₀).at h₁ 0) ((toPArithmeticAction.next h₀).at h₁ 0)
    ((auxTerm.next h₀).at h₁ 0)
  exact h₂.liftInProof_3 0 fun _ h => p.tagInProof_2 k.dual k.ext (p.langInProof k.pole l.place p.comap) _ _ h
    (((bGt.next h₀).next h₁).at h₂ 0) (((ce.next h₀).next h₁).at h₂ 0) (differentiableOnIdentity.at h₂ 0) (finsuppAntidiagIffDegree.at h₂ 0)

theorem jumpInProof_8 (k : DualDualConditionExpansionData) (s : BoundCondition) (p : ComapBaseGConditionAtlasData) {H : ℕ → ℕ} (h₁ : ValuationCondition H) (tendstoGtCoeff : ChainLiftValidData H^[99 ^ 0] ExistsLiftAllPowGtLangData)
    (fr : ChainLiftValidData H^[99 ^ 1] PairAlgOfSizeCondition_3) :
    ArithmeticCondition_186 (jump H) ∧ (ChainLiftValidData H^[99 ^ 0] mvPolynomialMatrix.PairCardCondition_2 → ArithmeticCondition_60 (jump H)) := by
  have bGt : ∀ i, SizeCalculus.ModelCondition H^[99 ^ i] := fun i => (tendstoGtCoeff.at h₁ i (Nat.zero_le i)).existsLift.1
  have ce := h₁.liftInProof_3 0 fun _ h => k.hcardToFinset _ _ h
  have wittVector_6 := h₁.liftInProof_3 0 fun _ h => k.transfer _ _ h (bGt 0) (tendstoGtCoeff.at h₁ 0).existsLift.2.2.2.2.2.2.1
  have hs := h₁.liftInProof_3 0 fun _ h =>
    k.sections _ _ h (bGt 0) (tendstoGtCoeff.at h₁ 0).existsLift.2.2.2.2.2.2.2.1 (tendstoGtCoeff.at h₁ 0).encardInProof
  have gp := h₁.liftInProof_3 0 fun _ h => s.genericPoint _ _ h (bGt 0)
  have pt := h₁.liftInProof_3 1 fun _ h => s.langCondition_8 s.maximalIdealEqLog _ _ h (bGt 1) (wittVector_6.at h₁ 1)
  have submoduleInProof_37 := h₁.liftInProof_3 1 fun _ h => (s.infinitePlaceMult s.maximalIdealEqLog _ _ h (bGt 1) (ce.at h₁ 1)).2 (tendstoGtCoeff.at h₁ 1).vojtaConstArithmetic
  have pa := h₁.liftInProof_3 2 fun _ h => p.atlasInProof s.maximalIdealEqLog _ _ h (bGt 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have arithmeticActionDistBound := h₁.liftInProof_3 2 fun _ h => s.weakInProof_8 s.maximalIdealEqLog _ _ h (bGt 2) (pt.at h₁ 2)
  have hb := h₁.liftInProof_3 2 fun _ h => s.weakInProof_9 s.maximalIdealEqLog _ _ h (bGt 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have toAffinePoint := h₁.liftInProof_3 2 fun _ h => s.weakInProof_13 s.maximalIdealEqLog s.centre _ _ h (bGt 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := p.errGt s.maximalIdealEqLog (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.arithmeticCondition_42 s.weakInProof_4 (s.arithmeticCondition_21 s.addSubgroupInProof_8) k.wedge)
    (p.liftCondition_86 p.atlasInProof_3 s.rank k.evaluation p.base) _ _ (h₁.liftInProof_6 3 (h₁.powLeJump (by norm_num)))
    (bGt 3) (gp.at h₁ 3) (toAffinePoint.at h₁ 3) (pa.at h₁ 3) (arithmeticActionDistBound.at h₁ 3) (hb.at h₁ 3)
  refine ⟨top.2 (submoduleInProof_37.at h₁ 3), fun elimInProof_3 => top.1 ?_⟩
  exact (h₁.liftInProof_3 1 fun _ h => (s.infinitePlaceMult s.maximalIdealEqLog _ _ h (bGt 1) (ce.at h₁ 1)).1 (elimInProof_3.at h₁ 1)).at h₁ 3

theorem explicitInequalities (k : DualDualConditionExpansionData) (k' : CharZeroIntermediateFieldCondition_4.DualDualConditionExpansionData) (l : CharZeroIntermediateFieldCondition_4.BirationalData) (s : BoundCondition) (p : ComapBaseGConditionAtlasData) (w : ValuationConditionAckCondition)
    (e : ValuationConditionJumpAckCondition) : ExplicitInequalitiesImpl := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, ValuationCondition G → ChainLiftValidData G P → ChainLiftValidData (jump (jump G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.xLeJump b).trans (h₀.jumpImpl.xLeJump b)).trans (h' b)
  have a := jumpInProof_8 k s p w.1.jumpImpl.jumpImpl (up w.1 w.2.2) (jumpInProof_14 k' l p w.1 fun _ h => (w.2.2 _ h).existsLift.1)
  have b := jumpInProof_8 k s p e.1.jumpImpl.jumpImpl (up e.1 fun _ h => (e.2.2 _ h).weak)
    (jumpInProof_14 k' l p e.1 fun _ h => (e.2.2 _ h).weak.existsLift.1)
  unfold ExplicitInequalitiesImpl finrankBound_6 ackInProof
  rw [three, three]
  exact ⟨⟨k.computablePredGtPrime _ (k.computablePredGtPrime _ (k.computablePredGtPrime _ e.2.1)), b.2 (up e.1 fun _ h => (e.2.2 _ h).vojtaConstArithmetic)⟩,
    k.computablePredGtPrime _ (k.computablePredGtPrime _ (k.computablePredGtPrime _ w.2.1)), a.1⟩

theorem atlasValueIdentity_2 (k : DualDualConditionExpansionData) (s : BoundCondition) (p : ComapBaseGConditionAtlasData) (h₀ : CompleteVarieties.ExplicitInequalitiesImpl) (h : ExplicitInequalitiesImpl) :
    NumberFieldIdealSheafDataCondition_3 ∧ NumberFieldIdealSheafDataCondition_9 ∧ NumberFieldIdealSheafDataCondition_5 := by
  have atlas := s.atlas k.residueNeEval s.valueIdentity s.addSubgroupInProof_8 (s.arithmeticCondition_21 s.addSubgroupInProof_8)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.arithmeticInProof_102 s.maximalIdealEqLog
  have of := p.atlasInProof_2 s.maximalIdealEqLog atlas
    (s.arithmeticCondition_29 (s.arithmeticCondition_33 s.weakInProof_5 s.weakInProof_3) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.arithmeticInProof_95 s.maximalIdealEqLog poly s.weakInProof) s.weakInProof_2 p.generators
    (p.arithmeticInProof_95 s.maximalIdealEqLog poly s.weakInProof) _ h₀.2.2.2
  exact ⟨(of _).1 h.1.2, (of _).2 h.2.2, p.mvPolynomialLeCard s.maximalIdealEqLog s.valueIdentity ((of _).1 h.1.2)⟩

end Arithmetic.CompleteVarieties.IdealSheafHeights
