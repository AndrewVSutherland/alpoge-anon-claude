module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.GateEtale
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCondition

@[expose] public section

namespace Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveForm.HeightBounds TopologicalSpaceENNRealCondition HeightTransferImpl PlaceDeterminants IteratedDerivatives mvPolynomialMatrix
variable {G : ℕ → ℕ}

def SectionsConesFramesSeparatesData (G : ℕ → ℕ) : Prop := SizeCalculus.ModelCondition G ∧ SizeCalculus.MatrixMvPolynomialCondition_2 G ∧ NumberFieldQuotOfSizeCondition G ∧ MvPolynomialCardCondition_9 G ∧ SizedCardCondition G ∧
  SizedCharZeroCondition G ∧ FamAlgOfSizeCondition G ∧ FamGenCondition G ∧ FamGenCondition_2 G ∧ PairQuotOfSizeCondition G

def CardConditionCondition_18 : Prop := ∀ G G', ClosedConditionDimCondition 4 G G' → CardCondition_16 G → SectionsConesFramesSeparatesData G'

def LocalImpl (G : ℕ → ℕ) : Prop := SectionsConesFramesSeparatesData G ∧ DerivationValuationCondition G ∧ EtaleCoordinatesCardCondition_3 G ∧ EtaleCoordinatesCardCondition_4 G ∧ EtaleCoordinatesDerivationCondition G ∧
  EtaleCoordinatesPrimesCondition_4 G ∧ EtaleCoordinatesDerivationCondition_10 G ∧ EtaleCoordinatesPrimesCondition_8 G ∧ EtaleCoordinatesPrimesCondition_5 G ∧ SubmoduleCondition_12 G ∧
  DerivationLamCondition G ∧ DerivationCondition_2 G ∧ EtaleCoordinatesCharZeroCondition G ∧ EtaleCoordinatesCharZeroCondition_2 G ∧ EtaleCoordinatesCharZeroCondition_3 G ∧ NumberFieldMatrixCondition_33 G

def ArithmeticCondition_20 (G : ℕ → ℕ) : Prop := MvPolynomialCardCondition_7 G G ∧ NumberFieldFinrankCondition_79 G G ∧ PairMvPolynomialCondition G G

structure DualDualConditionExpansionData : Prop where
  dual : DualCondition_2
  mulIdentity_31 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5
  ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3
  expansion : UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition.CharZeroIntermediateFieldCondition_6
  expansionInProof_4 : UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition.CharZeroInfinitePlaceCondition
  idealNeZero : UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition.FinitePlacePrimesCondition
  maximalIdealEqLog : UltrafilterLogDerivatives.PlaceDeterminants.NumberFieldPlaceCondition
  bracket : UltrafilterLogDerivatives.CharZeroDerivationCondition_3
  matrixCard : UltrafilterLogDerivatives.CharZeroSubmoduleCondition_3
  short : UltrafilterLogDerivatives.PrimesMatrixCondition_4
  wronskian : UltrafilterLogDerivatives.SubmoduleMatrixFrameData.CharZeroDerivationCondition_8
  simple : SpaceAnalyticAtCondition.CharZeroValuationSubringCondition_2
  matrixInProof_15 : SpaceAnalyticAtCondition.ValuationSubringMultisetCondition
  isOpenMemTarget : SpaceAnalyticAtCondition.CharZeroIsAlgClosedCondition_40
  closure : SpaceAnalyticAtCondition.CharZeroDerivationCondition_2
  above : UltrafilterLogDerivatives.mvPolynomialMatrix.NumberFieldFinitePlaceCondition_4
  rankOne : UltrafilterLogDerivatives.mvPolynomialMatrix.AbsoluteValueMatrixCondition_2
  compare : CharZeroCondition.NumberFieldAbsoluteValueCondition_2
  le : CharZeroCondition.NumberFieldInfinitePlaceCondition_2
  sum : PairForm.NumberFieldFinitePlaceCondition_3
  count : PairForm.PairNumberFieldCondition
  etale : MvPolynomialSpecialisesCondition
  tangent : ArithmeticRelativeFormCondition_2

structure MonoValuesLiftExpansionData : Prop where
  mono : EtaleCoordinatesValuationCondition
  values : FilterConditionCondition_2
  lift : CharZeroPointCondition
  cut : CharZeroMvPolynomialCondition_8
  chartImpl : DualConditionLiftCondition_3
  next : LiftCondition_82
  kernel : LiftCondition_12
  relative : LiftCondition_6
  push : LiftCondition_64
  hcardToFinset : LiftCondition_25
  root : LiftCondition_7
  minpoly : LiftCondition_67
  isAlgebraicAdjoin : LiftCondition_106
  factor : LiftCondition_75
  simple : LiftCondition_123
  extend : LiftProCondition_2
  transfer : LiftCondition_30
  powMemO : AbsoluteValueUpdateCondition
  residueNeEval : LiftCondition_124
  expansion : LiftCondition_90
  pivot : LiftCondition_110
  normLeEval : LiftCondition_104
  liftCondition_22 : LiftCondition_53
  expansionInProof : LiftLifCondition
  liftCondition_4 : LiftCondition_107
  integralIdentityCoeffIdentity : LiftCondition_54
  matrixCard : LiftBoundConditionCondition_3
  mvPolynomialInProof_4 : LiftBoundConditionCondition_2
  level : LogCardCondition_2
  dichotomy : LiftBoundConditionCondition
  commuting : LiftProCondition
  wronskian : LiftCondition_117
  uniformMordellCountSharpEqRoot : LiftCondition_112
  liftCondition_79 : LiftCondition_122
  degree : LiftCondition_99
  pNeEval : LiftCondition_19
  liftCondition_70 : LiftCondition_111
  rangeMemNonunits : LiftCondition_49
  leading : CharZeroPointCondition_5
  order : LiftCondition_102
  cardMembership : LiftCondition_45
  mulIdentity_31 : LiftHeightTransferCondition_3
  split : LiftHeightTransferCondition_2
  gate : LiftHeightTransferCondition_4
  quotient : LiftHeightTransferCondition_5
  space : LiftCondition_10
  towerImpl : DualConditionLiftCondition
  expansionInProof_2 : DualConditionLiftCondition_2
  sum : LiftCondition_116

structure LevelAdjoinHeightExpansionData : Prop where
  level : LiftCondition_58
  adjoin : LiftCondition_9
  schemeInProof_4 : LiftCondition_16
  height : BoundConditionDerivationCondition
  mono : DerivationConditionLiftCondition
  step : BoundConditionCondition
  integralIdentityCoeffIdentity : LiftConditionSubmoduleCondition_2
  free : LiftConditionSubmoduleCondition
  lLeSubring : ValuationConditionJumpCondition_2
  pole : LiftCondition_43
  towerImpl : AbcStatementTowerCondition
  base : EtaleCoordinatesCondition_7
  minpoly : NumberFieldMinpolyCondition
  liftCondition_34 : LiftCondition_66
  frames : LiftCondition_115
  quot : LiftCondition_105
  algebraMapIff : LiftDualConditionCondition_5
  field : LiftDualConditionCondition_6
  expansionInProof_3 : LiftDualConditionCondition_4
  impArithmeticGt : DualConditionCondition_5

theorem jumpLocal (k : DualDualConditionExpansionData) (s : MonoValuesLiftExpansionData) (h₀ : ValuationCondition G) (polyInProof_5 : ChainLiftValidData G^[99 ^ 0] SectionsConesFramesSeparatesData) :
    ChainLiftValidData (jump^[4] G) LocalImpl := by
  have h₁ := h₀.jumpImpl
  have h₂ := h₁.jumpImpl
  have h₃ := h₂.jumpImpl
  have injectiveIdentity := s.liftCondition_22 k.maximalIdealEqLog
  have wr := s.wronskian k.wronskian
  have va := h₀.liftInProof_3 0 fun _ h => s.values _ _ h (polyInProof_5.at h₀ 0).1 (polyInProof_5.at h₀ 0).2.2.1
  have ch := h₀.liftInProof_3 0 fun _ h => s.chartImpl k.dual s.lift k.etale _ _ h (polyInProof_5.at h₀ 0).1
  have casesZero := h₀.liftInProof_3 0 fun _ h => s.next s.cut _ _ h (polyInProof_5.at h₀ 0).2.2.1
  have ke := h₀.liftInProof_3 0 fun _ h => s.kernel _ _ h (polyInProof_5.at h₀ 0).2.2.1
  have erImpl := h₀.liftInProof_3 1 fun _ h => s.relative _ _ h (ke.at h₀ 1)
  have pu := h₀.liftInProof_3 2 fun _ h => s.push k.mulIdentity_31 k.expansion _ _ h (polyInProof_5.at h₀ 2).1 (va.at h₀ 2) (erImpl.at h₀ 2)
  have ce := h₀.liftInProof_3 0 fun _ h => s.hcardToFinset _ _ h
  have toPArithmeticAction := h₀.liftInProof_3 0 fun _ h => s.root _ _ h (polyInProof_5.at h₀ 0).1
  have mp := h₀.liftInProof_3 0 fun _ h => s.minpoly _ _ h (polyInProof_5.at h₀ 0).1
  have fa := h₀.liftInProof_3 1 fun _ h => s.factor _ _ h (polyInProof_5.at h₀ 1).1 (toPArithmeticAction.at h₀ 1)
  have starIdentity_2 := h₀.liftInProof_3 2 fun _ h => s.simple k.mulIdentity_31 _ _ h (polyInProof_5.at h₀ 2).1 (ce.at h₀ 2) (toPArithmeticAction.at h₀ 2) (fa.at h₀ 2)
  have wittVector_6 := h₀.liftInProof_3 0 fun _ h => s.transfer _ _ h (polyInProof_5.at h₀ 0).1 (polyInProof_5.at h₀ 0).2.2.2.2.2.2.1
  have idealSpan := h₀.liftInProof_3 0 fun _ h => s.pivot _ _ h
  have optionEquivLeftInProof_2 := h₀.liftInProof_3 1 fun _ h => s.normLeEval _ _ h (idealSpan.at h₀ 1)
  have de := h₀.liftInProof_3 0 fun _ h => s.expansionInProof k.expansion _ _ h (polyInProof_5.at h₀ 0).1 (polyInProof_5.at h₀ 0).2.1
  have existsAnalyticAtMulPos := h₀.liftInProof_3 1 fun _ h => s.liftCondition_4 k.maximalIdealEqLog k.expansion _ _ h (polyInProof_5.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have valuationLtOne_3 := h₀.liftInProof_3 2 fun _ h =>
    s.integralIdentityCoeffIdentity k.expansion k.ext injectiveIdentity _ _ h (polyInProof_5.at h₀ 2).1 (de.at h₀ 2) (existsAnalyticAtMulPos.at h₀ 2) (optionEquivLeftInProof_2.at h₀ 2).2.2
  have cs := h₀.liftInProof_3 1 fun _ h => s.matrixCard k.expansion k.bracket k.matrixCard _ _ h (polyInProof_5.at h₀ 1).1 (de.at h₀ 1)
  have cg := h₀.liftInProof_3 2 fun _ h => s.mvPolynomialInProof_4 k.maximalIdealEqLog injectiveIdentity k.bracket _ _ h (polyInProof_5.at h₀ 2).1 (va.at h₀ 2) (de.at h₀ 2)
    (existsAnalyticAtMulPos.at h₀ 2) (optionEquivLeftInProof_2.at h₀ 2).1 (optionEquivLeftInProof_2.at h₀ 2).2.1
  have detMatrix := h₀.liftInProof_3 2 fun _ h => s.dichotomy k.maximalIdealEqLog k.short _ _ h (polyInProof_5.at h₀ 2).1 (de.at h₀ 2) (existsAnalyticAtMulPos.at h₀ 2)
  have cbImpl := h₀.liftInProof_3 1 fun _ h => s.commuting k.expansion _ _ h (polyInProof_5.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have dg := h₀.liftInProof_3 1 fun _ h => s.degree _ _ h (polyInProof_5.at h₀ 1).1 (de.at h₀ 1)
  have ssImpl := h₀.liftInProof_3 2 fun _ h => s.pNeEval _ _ h (va.at h₀ 2) (de.at h₀ 2) (dg.at h₀ 2)
  have polynomialMvPolynomial_3 := h₀.liftInProof_3 2 fun _ h => s.liftCondition_70 k.maximalIdealEqLog injectiveIdentity _ _ h (existsAnalyticAtMulPos.at h₀ 2)
  have fd := h₀.liftInProof_3 0 fun _ h => s.mulIdentity_31 k.mulIdentity_31 k.expansion _ _ h (polyInProof_5.at h₀ 0).1
  have sd := h₀.liftInProof_3 0 fun _ h => s.split k.expansion _ _ h (polyInProof_5.at h₀ 0).1
  have sg := h₀.liftInProof_3 3 fun _ h => s.gate s.mono k.dual k.expansionInProof_4 k.idealNeZero _ _ h (polyInProof_5.at h₀ 3).1 (va.at h₀ 3)
    (ce.at h₀ 3) (pu.at h₀ 3) (polyInProof_5.at h₀ 3).2.2.2.2.1
  have mapMulMulNeZeroEq := h₀.liftInProof_3 1 fun _ h => s.towerImpl k.dual k.ext s.lift _ _ h (polyInProof_5.at h₀ 1).1 (toPArithmeticAction.at h₀ 1)
  have cf := h₀.liftInProof_3 0 fun _ h =>
    s.expansionInProof_2 k.dual k.ext k.compare _ _ h (polyInProof_5.at h₀ 0).1 (polyInProof_5.at h₀ 0).2.2.1 (polyInProof_5.at h₀ 0).2.2.2.2.2.1
  have constantCoeffEqAdd := h₀.liftInProof_3 0 fun _ h => s.sum k.above k.rankOne _ _ h
  have differentiableOnIdentity := h₁.effectiveFormJump fun _ h => s.isAlgebraicAdjoin k.simple k.matrixInProof_15 k.isOpenMemTarget _ _ h ((polyInProof_5.next h₀).at h₁ 0).1
    ((toPArithmeticAction.next h₀).at h₁ 0) ((mp.next h₀).at h₁ 0)
  have wo := h₀.effectiveFormJump fun _ h => s.uniformMordellCountSharpEqRoot _ _ h (polyInProof_5.at h₀ 0).1
  have i₁ := polyInProof_5.next h₀
  have io := h₁.liftInProof_3 0 fun _ h => s.liftCondition_79 k.expansion wr _ _ h (i₁.at h₁ 0).1 (wo.at h₁ 0)
  have subringInProof_22 := h₁.liftInProof_3 0 fun _ h => s.rangeMemNonunits k.maximalIdealEqLog s.level _ _ h (i₁.at h₁ 0).1 ((va.next h₀).at h₁ 0)
    ((de.next h₀).at h₁ 0) ((existsAnalyticAtMulPos.next h₀).at h₁ 0) (wo.at h₁ 0)
  have rationalPointAlgebraicNumbersMem := h₁.liftInProof_3 1 fun _ h => s.order k.maximalIdealEqLog s.leading _ _ h (i₁.at h₁ 1).1 ((va.next h₀).at h₁ 1)
    ((de.next h₀).at h₁ 1) ((existsAnalyticAtMulPos.next h₀).at h₁ 1) (wo.at h₁ 1) (subringInProof_22.at h₁ 1)
  have two : ∀ {P i}, ChainLiftValidData G^[99 ^ i] P → i ≤ 99 → ChainLiftValidData (jump (jump G))^[99 ^ 0] P := fun h hi => (h.next h₀ hi).next h₁
  have three : ∀ {P i}, ChainLiftValidData G^[99 ^ i] P → i ≤ 99 → ChainLiftValidData (jump (jump (jump G)))^[99 ^ 0] P :=
    fun h hi => (two h hi).next h₂
  have i₂ := i₁.next h₁
  have i₃ := i₂.next h₂
  have al := h₂.effectiveFormJump fun _ h => s.cardMembership wr _ _ h (i₂.at h₂ 0).1 ((two va (by norm_num)).at h₂ 0)
    ((two existsAnalyticAtMulPos (by norm_num)).at h₂ 0) ((wo.next h₁).at h₂ 0) ((two cbImpl (by norm_num)).at h₂ 0) ((io.next h₁).at h₂ 0)
    ((two ssImpl (by norm_num)).at h₂ 0) ((two polynomialMvPolynomial_3 (by norm_num)).at h₂ 0) ((rationalPointAlgebraicNumbersMem.next h₁).at h₂ 0)
  have ex := h₂.effectiveFormJump fun _ h => s.extend _ _ h (differentiableOnIdentity.at h₂ 0) ((two starIdentity_2 (by norm_num)).at h₂ 0)
  have le := h₂.liftInProof_3 0 fun _ h => s.expansion k.ext k.closure s.powMemO _ _ h (i₂.at h₂ 0).1
    ((two ce (by norm_num)).at h₂ 0) (differentiableOnIdentity.at h₂ 0) ((two wittVector_6 (by norm_num)).at h₂ 0)
  have lp := h₃.liftInProof_3 0 fun _ h => s.residueNeEval k.mulIdentity_31 k.ext k.closure s.powMemO _ _ h (i₃.at h₃ 0).1
    ((three ce (by norm_num)).at h₃ 0) (ex.at h₃ 0) ((three wittVector_6 (by norm_num)).at h₃ 0)
  have lq := h₃.liftInProof_3 1 fun _ h => s.quotient _ _ h (i₃.at h₃ 1).1 ((three va (by norm_num)).at h₃ 1)
    ((three de (by norm_num)).at h₃ 1) ((three existsAnalyticAtMulPos (by norm_num)).at h₃ 1) ((three fd (by norm_num)).at h₃ 1)
    ((three sd (by norm_num)).at h₃ 1) (lp.at h₃ 1)
  have leCiSupBddAboveRangeLe := h₃.liftInProof_3 2 fun _ h => s.space s.mono k.maximalIdealEqLog _ _ h ((three va (by norm_num)).at h₃ 2)
    ((three existsAnalyticAtMulPos (by norm_num)).at h₃ 2) ((three fd (by norm_num)).at h₃ 2) ((three sg (by norm_num)).at h₃ 2)
    (lq.at h₃ 2)
  intro G' hG
  have four : ∀ {P i}, ChainLiftValidData G^[99 ^ i] P → i ≤ 99 → P G' := fun h hi => ((three h hi).next h₃) _ hG
  exact ⟨four polyInProof_5 (by norm_num), four va (by norm_num), four ch (by norm_num), four casesZero (by norm_num),
    four de (by norm_num), four existsAnalyticAtMulPos (by norm_num), four cs (by norm_num), four valuationLtOne_3 (by norm_num), four cg (by norm_num),
    four detMatrix (by norm_num), (al.next h₃) _ hG, (leCiSupBddAboveRangeLe.next h₃) _ hG, four mapMulMulNeZeroEq (by norm_num), four cf (by norm_num),
    ((le.next h₂).next h₃) _ hG, four constantCoeffEqAdd (by norm_num)⟩

theorem jumpInProof_9 (t : LevelAdjoinHeightExpansionData) (h : ValuationCondition G) (loc : ChainLiftValidData G LocalImpl) : EtaleCoordinatesCardCondition (jump G) (jump^[3] G)^[99 ^ 0] :=
  have l := loc _ h.xLeJump
  t.adjoin _ (jump^[2] G) _ ⟨h.valuationConditionEffectiveForm 2, fun _ => le_rfl⟩ (t.level _ _ ⟨h.jumpImpl, fun _ => le_rfl⟩ l.2.2.1 l.2.2.2.1)

theorem jumpInProof_2 (h : ValuationCondition G) (i : ℕ) {G' : ℕ → ℕ} (hG : ∀ b, (jump^[3] G)^[99 ^ (i + 1)] b ≤ G' b) :
    LiftCondition_17 G (jump G) (jump^[3] G)^[99 ^ i] G' :=
  ⟨ClosedConditionDimCondition.lift (i := 0) ⟨h, fun _ => le_rfl⟩,
    fun b => (h.jumpLeRoot 1 2 b).trans ((h.valuationConditionEffectiveForm 3).factorialBound_2 (Nat.zero_le i) b), (h.valuationConditionEffectiveForm 3).liftInProof_6 i hG⟩

theorem stepValuationConditionGt (k : DualDualConditionExpansionData) (s : MonoValuesLiftExpansionData) (t : LevelAdjoinHeightExpansionData) (h : ValuationCondition G) (loc : ChainLiftValidData G LocalImpl) :
    ChainLiftValidData (lLeSubring G) fun G' => CharZeroCondition_6 G' fun _ => True := by
  have step : ∀ {G}, ValuationCondition G → ChainLiftValidData G LocalImpl → EtaleCoordinatesPrimesCondition_3 G (jump^[3] G)^[99 ^ 1] := fun h loc =>
    have ⟨⟨la, _, he, _⟩, va, _, _, de, existsAnalyticAtMulPos, cs, valuationLtOne_3, cg, _⟩ := loc _ fun _ => le_rfl
    t.step s.mono (t.schemeInProof_4 k.expansion k.ext) (t.height k.maximalIdealEqLog) s.level _ _ _ _ (jumpInProof_2 h 0 fun _ => le_rfl)
      la he va de existsAnalyticAtMulPos cs valuationLtOne_3 cg (jumpInProof_9 t h loc)
  have top : ∀ n b, (jump^[3] (jump^[4 * n] G))^[99 ^ (1 + 1)] b ≤ jump^[4 * n + 4] G b := fun n b => by
    rw [Nat.add_comm (4 * n), Function.iterate_add_apply]
    exact ((h.valuationConditionEffectiveForm _).valuationConditionEffectiveForm 3).powLeJump (by norm_num) b
  have up : ∀ n, ChainLiftValidData (jump^[4 * n] G) LocalImpl := fun n _ hG => loc _ fun b => by
    have := h.jumpLeRoot 0 (4 * n) b
    rw [Nat.zero_add] at this
    exact this.trans (hG b)
  have below : ∀ n, EtaleCoordinatesPrimesCondition_6 (jump^[4 * n] G) n := fun n => by
    induction n with
    | zero => exact fun _ _ _ _ _ _ _ hr => absurd hr (Nat.not_lt_zero _)
    | succ n ih =>
      obtain ⟨-, va, -, -, -, -, -, valuationLtOne_3, -, detMatrix, al, leCiSupBddAboveRangeLe, -⟩ := up n _ fun _ => le_rfl
      exact t.integralIdentityCoeffIdentity s.mono n _ _ _ _ (jumpInProof_2 (h.valuationConditionEffectiveForm _) 1 (top n)) va detMatrix (t.mono _ valuationLtOne_3) al leCiSupBddAboveRangeLe
        (step (h.valuationConditionEffectiveForm _) (up n)) ih
  refine (t.lLeSubring s.mono G h).2.2 fun n => ?_
  obtain ⟨-, va, -, -, -, -, -, -, -, detMatrix, -⟩ := up n _ fun _ => le_rfl
  exact t.free s.mono k.expansion n _ _ _ _ (jumpInProof_2 (h.valuationConditionEffectiveForm _) 1 (top n)) va detMatrix (step (h.valuationConditionEffectiveForm _) (up n)) (below n)

theorem arithmeticInProof_93 {P : (ℕ → ℕ) → Prop} (h : ChainLiftValidData G P) : ChainLiftValidData G^[99 ^ 0] P := h

theorem jumpInProof_4 {P : (ℕ → ℕ) → Prop} (hG : ValuationCondition G) (h : ChainLiftValidData G P) (n : ℕ) : ChainLiftValidData (jump^[n] G) P :=
  fun _ h' => h _ fun b => (Nat.zero_add n ▸ hG.jumpLeRoot 0 n b :).trans (h' b)

theorem jumpInProof_11 (k : DualDualConditionExpansionData) (s : MonoValuesLiftExpansionData) (t : LevelAdjoinHeightExpansionData) (h : ValuationCondition G) (loc : ChainLiftValidData G LocalImpl)
    (free : CharZeroCondition_6 G fun _ => True) : LamIdentityAbcStatementCondition (jump^[3 + 1] G) := by
  have h₃ := h.valuationConditionEffectiveForm 3
  have pole : EtaleCoordinatesPrimesCondition (jump^[3] G)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.maximalIdealEqLog s.level _ _ _ _ (jumpInProof_2 h 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 free (jumpInProof_9 t h loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, constantCoeffEqAdd⟩ := (arithmeticInProof_93 (jumpInProof_4 h loc 3)).at h₃ (0 + 1)
  rw [Function.iterate_succ_apply']
  exact t.towerImpl s.mono _ _ (h₃.liftInProof_6 (0 + 1) (h₃.powLeJump (by norm_num))) la va cf le pole constantCoeffEqAdd

theorem jumpInProof_26 (k : DualDualConditionExpansionData) (s : MonoValuesLiftExpansionData) (t : LevelAdjoinHeightExpansionData) (h : ValuationCondition G) (loc : ChainLiftValidData G LocalImpl)
    (towerImpl : LamIdentityAbcStatementCondition G) : MvPolynomialCardCondition_13 (jump^[3 + 1] G) := by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, mapMulMulNeZeroEq, -⟩ := loc _ fun _ => le_rfl
  rw [Function.iterate_succ_apply']
  exact t.liftCondition_34 s.mono t.base t.minpoly k.tangent _ _ _ _ (jumpInProof_2 h 0 ((h.valuationConditionEffectiveForm 3).powLeJump (by norm_num)))
    la ta mapMulMulNeZeroEq towerImpl (jumpInProof_9 t h loc)

theorem hyperbolicGtAck (k : DualDualConditionExpansionData) (t : LevelAdjoinHeightExpansionData) (h : ValuationCondition G) (loc : ChainLiftValidData G LocalImpl) (normedFieldEqNorm : MvPolynomialCardCondition_13 G) :
    ArithmeticCondition_20 (jump G) := by
  have polyInProof_5 : ChainLiftValidData G^[99 ^ 0] SectionsConesFramesSeparatesData := fun _ h' => (loc _ h').1
  have fr := h.liftInProof_3 0 fun _ h' => t.frames k.le _ _ h' (polyInProof_5.at h 0).2.2.1 (polyInProof_5.at h 0).2.2.2.1 normedFieldEqNorm
  have matrixInProof_17 := h.liftInProof_3 1 fun _ h' => t.quot _ _ h' (polyInProof_5.at h 1).2.2.1 (fr.at h 1)
  have tm := h.liftInProof_3 2 fun _ h' => t.algebraMapIff _ _ h' (matrixInProof_17.at h 2)
  have rangeIdentity_3 := h.liftInProof_3 1 fun _ h' => t.field _ _ h' (polyInProof_5.at h 1).1 (polyInProof_5.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have vandermondeEqProd := h.liftInProof_3 2 fun _ h' => t.expansionInProof_3 k.sum k.count _ _ h' (polyInProof_5.at h 2).1 (polyInProof_5.at h 2).2.2.2.2.2.2.2.1
    (polyInProof_5.at h 2).2.2.2.2.2.2.2.2.2 (rangeIdentity_3.at h 2)
  exact ⟨fr _ (h.powLeJump (by norm_num)), tm _ (h.powLeJump (by norm_num)),
    t.impArithmeticGt k.dual k.ext _ (vandermondeEqProd _ (h.powLeJump (by norm_num)))⟩

theorem blockSizeInProof_11 (k : DualDualConditionExpansionData) (s : MonoValuesLiftExpansionData) (t : LevelAdjoinHeightExpansionData) (base : ValuationConditionBaseBoundCondition) (existsLift : CardConditionCondition_18)
    {B blockSizeImpl : ℕ → ℕ} (maxInProof_9 : CardCondition_5 B) (pass : BlockSizeCardCondition blockSizeImpl) : ArithmeticCondition_20 (jumpBaseBound B blockSizeImpl) := by
  obtain ⟨h₀, hc⟩ := base B blockSizeImpl maxInProof_9 pass
  have mulEqInr : ∀ {α : Type} (f : α → α) x, f^[8] x = f^[4] (f^[4] x) := fun _ _ => rfl
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  rw [jumpBaseBound, mulEqInr, nine]
  generalize baseBound B blockSizeImpl = G at h₀ hc
  have polyInProof_5 : ChainLiftValidData (jump^[4] G) SectionsConesFramesSeparatesData := fun _ h => existsLift _ _ ⟨h₀, h⟩ hc
  have loc := jumpLocal k s (h₀.valuationConditionEffectiveForm 4) (arithmeticInProof_93 polyInProof_5)
  have h₈ := (h₀.valuationConditionEffectiveForm 4).valuationConditionEffectiveForm 4
  obtain ⟨hC, hle, -⟩ := t.lLeSubring s.mono _ h₈
  have free := stepValuationConditionGt k s t h₈ loc _ fun _ => le_rfl
  replace loc : ChainLiftValidData (lLeSubring (jump^[4] (jump^[4] G))) LocalImpl := fun _ h => loc _ fun b => (hle b).trans (h b)
  exact hyperbolicGtAck k t ((hC.valuationConditionEffectiveForm _).valuationConditionEffectiveForm _) (jumpInProof_4 (hC.valuationConditionEffectiveForm _) (jumpInProof_4 hC loc _) _)
    (jumpInProof_26 k s t (hC.valuationConditionEffectiveForm _) (jumpInProof_4 hC loc _) (jumpInProof_11 k s t hC loc free))

end Arithmetic.V.EffectiveLogDerivatives
