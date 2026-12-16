module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
public import P.BombieriLangHeights.IdealSheafHeights.ComapBaseGConditionAtlasData

@[expose] public section

namespace Arithmetic.DivisorialModels
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties

structure DomIntegralIdentityFinFaceData : Prop where
  isAlgebraicAdjoin : SpaceAnalyticAtCondition.CharZeroIsAlgClosedCondition_13
  closure : SpaceAnalyticAtCondition.CharZeroDerivationCondition_2
  dual : DualCondition_2
  monic : Field.LiftCondition_29
  count : PairForm.PairNumberFieldCondition
  trdeg : NumberFieldCharZeroCondition_4
  basis : CharZeroHasTrdegCondition_2
  evaluation : NumberFieldCharZeroCondition_2

structure BirationalData : Prop where
  sizes : PairFilterLogUpdateCommData
  langInProof_4 : CharZeroValuationSubringCondition_8
  fraction : CharZeroValuationSubringCondition_13
  cardIffValuationIdentity : FiniteDimensionalSubalgebraCondition
  descend : CharZeroTrdegCondition_2
  langInProof_3 : CharZeroValuationSubringCondition_12
  generatorInProof : LiftDualConditionCondition_8
  conductor : IntermediateFieldAdjoinCondition_5
  formallyUnramifiedLocalization : CountingFieldsCondition
  langInProof_5 : CharZeroDerivationCondition_13
  langInProof_2 : EtaleCoordinatesAlgOfSizeCondition
  isTranscendenceBasisInProof : DerivationConditionCondition
  generator : ArithmeticCondition_10
  liftCondition_211 : LiftCondition_39
  intermediateFieldAlgebraicNumbers : ArithmeticAbelianHeightsCondition_19
  liftCondition_190 : LiftCondition_32
  shadow : LiftCondition_108
  round : LiftLiftConditionCondition_2
  inlStrictBound : LiftCondition_47
  liftCondition_209 : LiftCondition_36
  liftCondition_212 : LiftCondition_35
  specIdentity : LiftCondition_138
  liftCondition_205 : LiftCondition_38
  weakInProof_14 : LiftLangCondition_4
  impArithmeticGt : LiftLangCondition
  lang : LiftLangCondition_2
  schemeSetting_3 : LiftSchemeSettingCondition

theorem jumpGt_7 (k : CompleteVarieties.DualDualConditionExpansionData) (s : BoundCondition) (a : DomIntegralIdentityFinFaceData) (p : BirationalData) {G : ℕ → ℕ} (h₀ : ValuationCondition G)
    (tendstoGtCoeff : ChainLiftValidData G ExistsLiftAllPowGtLangData) : ChainLiftValidData (jump (jump G))^[99 ^ 0] fun H => EquivPermCondition_3 H fun _ => True := by
  replace tendstoGtCoeff : ChainLiftValidData G^[99 ^ 0] ExistsLiftAllPowGtLangData := tendstoGtCoeff
  have bGt : ∀ i, SizeCalculus.ModelCondition G^[99 ^ i] := fun i => (tendstoGtCoeff.at h₀ i (Nat.zero_le i)).existsLift.1
  have un := p.formallyUnramifiedLocalization p.sizes p.fraction p.cardIffValuationIdentity (p.generatorInProof a.isAlgebraicAdjoin a.closure) p.conductor
  have ce := h₀.liftInProof_3 0 fun _ h => k.hcardToFinset _ _ h
  have wittVector_6 := h₀.liftInProof_3 0 fun _ h => k.transfer _ _ h (bGt 0) (tendstoGtCoeff.at h₀ 0).existsLift.2.2.2.2.2.2.1
  have finsuppAntidiagIffDegree := h₀.liftInProof_3 0 fun _ h => a.monic _ _ h (bGt 0)
  have re := h₀.liftInProof_3 0 fun _ h => p.isTranscendenceBasisInProof p.sizes _ _ h (bGt 0)
  have pt := h₀.liftInProof_3 1 fun _ h => s.langCondition_8 s.maximalIdealEqLog _ _ h (bGt 1) (wittVector_6.at h₀ 1)
  have ge := h₀.liftInProof_3 1 fun _ h => p.generator p.sizes a.dual _ _ h (bGt 1) (finsuppAntidiagIffDegree.at h₀ 1)
  have sh := h₀.liftInProof_3 2 fun _ h => p.shadow _ _ h (bGt 2) (ce.at h₀ 2) (pt.at h₀ 2)
  have mulBoundInProof := h₀.liftInProof_3 2 fun _ h => p.liftCondition_211 p.sizes p.langInProof_4 p.fraction p.cardIffValuationIdentity p.descend
    p.langInProof_3 un p.langInProof_5 _ _ h (bGt 2) (ge.at h₀ 2)
  have st := h₀.liftInProof_3 3 fun _ h => p.intermediateFieldAlgebraicNumbers p.langInProof_4 p.langInProof_2 _ _ h (bGt 3) (re.at h₀ 3) (mulBoundInProof.at h₀ 3)
  have algebraMapInProof_10 := h₀.liftInProof_3 4 fun _ h => p.liftCondition_190 p.langInProof_2 _ _ h (bGt 4) (re.at h₀ 4) (st.at h₀ 4)
  have toPArithmeticAction := h₀.liftInProof_3 (P := fun H => EquivPermCondition_3 H (· = 1)) 5 fun _ h =>
    p.round _ _ h (bGt 5) (sh.at h₀ 5) (algebraMapInProof_10.at h₀ 5)
  exact h₀.jumpImpl.effectiveFormJump fun _ h => p.inlStrictBound s.maximalIdealEqLog _ _ h ((toPArithmeticAction.next h₀).at h₀.jumpImpl 0)

theorem jumpInProof_8 (k : CompleteVarieties.DualDualConditionExpansionData) (s : BoundCondition) (q : IdealSheafHeights.ComapBaseGConditionAtlasData) (a : DomIntegralIdentityFinFaceData) (p : BirationalData) {H : ℕ → ℕ} (h₁ : ValuationCondition H)
    (tendstoGtCoeff : ChainLiftValidData H^[99 ^ 0] ExistsLiftAllPowGtLangData) (fr : ChainLiftValidData H^[99 ^ 1] IdealSheafHeights.PairAlgOfSizeCondition_3)
    (toPArithmeticAction : ChainLiftValidData H^[99 ^ 0] fun H => EquivPermCondition_3 H fun _ => True) :
    (RegularConditionCondition (jump H) ∧ LangVojtaWith (jump H) ∧ SchemeSetting.BombieriLangWith (jump H)) ∧
      (ChainLiftValidData H^[99 ^ 0] mvPolynomialMatrix.PairCardCondition_2 → DivisorialModels.PairMvPolynomialCondition (jump H) ∧ RegularPairCondition (jump H)) := by
  have bGt : ∀ i, SizeCalculus.ModelCondition H^[99 ^ i] := fun i => (tendstoGtCoeff.at h₁ i (Nat.zero_le i)).existsLift.1
  have ce := h₁.liftInProof_3 0 fun _ h => k.hcardToFinset _ _ h
  have wittVector_6 := h₁.liftInProof_3 0 fun _ h => k.transfer _ _ h (bGt 0) (tendstoGtCoeff.at h₁ 0).existsLift.2.2.2.2.2.2.1
  have hs := h₁.liftInProof_3 0 fun _ h =>
    k.sections _ _ h (bGt 0) (tendstoGtCoeff.at h₁ 0).existsLift.2.2.2.2.2.2.2.1 (tendstoGtCoeff.at h₁ 0).encardInProof
  have psImpl := h₁.liftInProof_3 0 fun _ h => p.liftCondition_205 s.maximalIdealEqLog _ _ h (bGt 0) (tendstoGtCoeff.at h₁ 0).existsLift.2.2.1
  have pt := h₁.liftInProof_3 1 fun _ h => s.langCondition_8 s.maximalIdealEqLog _ _ h (bGt 1) (wittVector_6.at h₁ 1)
  have gp := h₁.liftInProof_3 1 fun _ h => p.specIdentity _ _ h (bGt 1) (ce.at h₁ 1) (tendstoGtCoeff.at h₁ 1).existsLift.2.2.2.2.2.2.2.1
  have submoduleInProof_37 := h₁.liftInProof_3 1 fun _ h => (s.infinitePlaceMult s.maximalIdealEqLog _ _ h (bGt 1) (ce.at h₁ 1)).2 (tendstoGtCoeff.at h₁ 1).vojtaConstArithmetic
  have pa := h₁.liftInProof_3 2 fun _ h => q.atlasInProof s.maximalIdealEqLog _ _ h (bGt 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have aevalMemSubmodule := h₁.liftInProof_3 3 fun _ h => p.liftCondition_209 s.maximalIdealEqLog _ _ h (bGt 3) (pa.at h₁ 3) (toPArithmeticAction.at h₁ 3)
  have fa := h₁.liftInProof_3 4 fun _ h => p.liftCondition_212 s.maximalIdealEqLog _ _ h (bGt 4) (psImpl.at h₁ 4) (pa.at h₁ 4) (aevalMemSubmodule.at h₁ 4)
  have hg := h₁.liftInProof_3 5 fun _ h => p.weakInProof_14 s.maximalIdealEqLog a.count _ _ h (bGt 5) (psImpl.at h₁ 5) (fa.at h₁ 5)
  have sumLeIsNonarchimedean := h₁.liftInProof_3 6 fun _ h => (p.impArithmeticGt _ _ h (bGt 6) (psImpl.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).1 (submoduleInProof_37.at h₁ 6)
  have lv := h₁.liftInProof_3 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).1 (sumLeIsNonarchimedean.at h₁ 7)
  have fromBlocksIdentity := h₁.liftInProof_3 8 fun _ h => p.schemeSetting_3 a.trdeg a.basis a.evaluation q.base _ _ h (bGt 8) (lv.at h₁ 8)
  have top : ∀ {i P}, i ≤ 99 → ChainLiftValidData H^[99 ^ i] P → P (jump H) := fun hi h => h _ (h₁.powLeJump hi)
  refine ⟨⟨top (by norm_num) sumLeIsNonarchimedean, top (by norm_num) lv, top (by norm_num) fromBlocksIdentity⟩, fun elimInProof_3 => ?_⟩
  have fs := h₁.liftInProof_3 1 fun _ h => (s.infinitePlaceMult s.maximalIdealEqLog _ _ h (bGt 1) (ce.at h₁ 1)).1 (elimInProof_3.at h₁ 1)
  have wittVector_6 := h₁.liftInProof_3 6 fun _ h => (p.impArithmeticGt _ _ h (bGt 6) (psImpl.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).2 (fs.at h₁ 6)
  have lt := h₁.liftInProof_3 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).2 (wittVector_6.at h₁ 7)
  exact ⟨top (by norm_num) wittVector_6, top (by norm_num) lt⟩

theorem explicitInequalities (k : CompleteVarieties.DualDualConditionExpansionData) (k' : CharZeroIntermediateFieldCondition_4.DualDualConditionExpansionData) (l : CharZeroIntermediateFieldCondition_4.BirationalData) (s : BoundCondition) (q : IdealSheafHeights.ComapBaseGConditionAtlasData)
    (a : DomIntegralIdentityFinFaceData) (p : BirationalData) (w : ValuationConditionAckCondition) (e : ValuationConditionJumpAckCondition) : ExplicitInequalitiesImpl := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, ValuationCondition G → ChainLiftValidData G P → ChainLiftValidData (jump (jump G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.xLeJump b).trans (h₀.jumpImpl.xLeJump b)).trans (h' b)
  have weak := jumpInProof_8 k s q a p w.1.jumpImpl.jumpImpl (up w.1 w.2.2)
    (IdealSheafHeights.jumpInProof_14 k' l q w.1 fun _ h => (w.2.2 _ h).existsLift.1) (jumpGt_7 k s a p w.1 w.2.2)
  have elimInProof_3 := jumpInProof_8 k s q a p e.1.jumpImpl.jumpImpl (up e.1 fun _ h => (e.2.2 _ h).weak)
    (IdealSheafHeights.jumpInProof_14 k' l q e.1 fun _ h => (e.2.2 _ h).weak.existsLift.1)
    (jumpGt_7 k s a p e.1 fun _ h => (e.2.2 _ h).weak)
  unfold ExplicitInequalitiesImpl DivisorialModels.finrankBound_6 DivisorialModels.ackInProof
  rw [three, three]
  exact ⟨⟨k.computablePredGtPrime _ (k.computablePredGtPrime _ (k.computablePredGtPrime _ w.2.1)), weak.1⟩,
    k.computablePredGtPrime _ (k.computablePredGtPrime _ (k.computablePredGtPrime _ e.2.1)), elimInProof_3.2 (up e.1 fun _ h => (e.2.2 _ h).vojtaConstArithmetic)⟩

end Arithmetic.DivisorialModels
