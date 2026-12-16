import P.BombieriLangHeights.GeneralTypeModels.LiftLogConditionCondition

namespace Arithmetic.MilnorWood.TupleHeightInequality
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

structure BallEtaleSizedIteratesData (G : ℕ → ℕ) : Prop where
  good : ValuationCondition G
  pole : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_12
  dual : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5
  ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3
  langInProof : CompleteVarieties.IdealSheafHeights.CharZeroMvPolynomialCondition_7
  langInProof_3 : CharZeroValuationSubringCondition_12
  generatorInProof : CharZeroValuationSubringCondition_10
  langInProof_2 : EtaleCoordinatesAlgOfSizeCondition
  langInProof_4 : CharZeroValuationSubringCondition_8
  conductor : IntermediateFieldAdjoinCondition_5
  lift : CharZeroMvPolynomialCondition_5
  etale : MvPolynomialSpecialisesCondition
  count : PairForm.PairNumberFieldCondition
  bGt : ChainLiftValidData G^[99 ^ 0] SizeCalculus.ModelCondition
  hcardToFinset : ChainLiftValidData G^[99 ^ 0] CharZeroAlgebraicIndependent
  finiteDimensionalIffFg : ChainLiftValidData G^[99 ^ 0] SizeCalculus.FamAlgebraicIndependentCondition
  generator : ChainLiftValidData G^[99 ^ 0] IsHomogeneousGenCondition_2
  isTranscendenceBasisInProof : ChainLiftValidData G^[99 ^ 0] AppSubMatrixDistribSMulData
  intermediateFieldAlgebraicNumbers : ChainLiftValidData G^[99 ^ 0] DerivationIntermediateFieldCondition
  isAlgebraicAdjoin : ChainLiftValidData (jump G)^[99 ^ 0] HeightTransferImpl.IsAlgClosedValuationSubringCondition
  model : ChainLiftValidData (jump G)^[99 ^ 0] CharZeroIntermediateFieldCondition_4.IsAlgClosedValuationSubringCondition_2

structure BirationalData : Prop where
  liftCondition_59 : LiftCondition_146
  liftCondition_148 : LiftCondition_191
  liftCondition_62 : LiftCondition_201
  power : LiftCondition_183
  liftCondition_68 : LiftCondition_204
  denominator : ArithmeticVariantsCondition_8
  submoduleInProof_58 : LiftCondition_175
  generatorInProof_8 : LiftCutOutInWeightCondition_3
  generatorInProof_7 : LiftHeightTransferCondition_7
  generatorInProof_2 : LiftCutOutInWeightCondition_2
  cut : CutOutInWeightFinrankCondition
  generatorInProof_9 : LiftFamConditionCondition
  round : LiftLiftConditionCondition_2
  generatorInProof_10 : LiftConditionLiftCondition_3
  step : LiftCondition
  shrink : ModelConditionCondition_13
  liftCondition_199 : LiftCondition_151
  generatorInProof_6 : LiftLogConditionCondition_2
  algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCondition
  birationalInProof_13 : ConeAnalyticOnNhdCondition
  points : ValuationConditionLiftCondition_2
  goodRegFilter : ValuationConditionLiftCondition

structure BoundCondition : Prop where
  size : SizeDepthCondition
  generatorInProof_4 : MaxIoiCondition
  mvPolynomialDvdAeval : MvPolynomialIsHomogeneousCondition_39
  divisors : LiftConditionCondition_8
  integers : LiftConditionCondition_11
  complex : LiftConditionCondition_10
  generatorInProof_3 : LiftConditionCondition_7
  monic : LiftConditionCondition_20
  arithmeticInProof_148 : LiftConditionProCondition
  generatorInProof_5 : LiftConditionCurvesCondition_2
  integralInProof_7 : LiftConditionCurvesCondition
  canonical : CurvesLiftConditionCondition
  powers : LiftConditionCondition_19

variable {G : ℕ → ℕ}

theorem jumpInProof_17 (t : BallEtaleSizedIteratesData G) (p : BirationalData) (formsImpl : BasisDerivationCondition) :
    ChainLiftValidData (jump (jump (jump (jump G))))^[99 ^ 1] FamAlgOfSizeCondition_3 := by
  have h₀ := t.good
  have h₁ := h₀.jumpImpl
  have h₂ := h₁.jumpImpl
  have h₃ := h₂.jumpImpl
  have h₄ := h₃.jumpImpl
  have pl := p.liftCondition_59 t.langInProof_3 t.generatorInProof t.langInProof_2
  have ul := h₀.liftInProof_3 0 fun _ h => p.liftCondition_68 t.conductor _ _ h (t.bGt.at h₀ 0) (t.generator.at h₀ 0)
  have psImpl := h₀.liftInProof_3 0 fun _ h => p.submoduleInProof_58 t.pole _ _ h (t.bGt.at h₀ 0) (t.generator.at h₀ 0)
  have fs := h₀.liftInProof_3 1 fun _ h =>
    p.generatorInProof_8 pl _ _ h (t.bGt.at h₀ 1) (p.denominator t.pole pl _ (ul.at h₀ 1)) (psImpl.at h₀ 1)
  have isUnitComap := h₀.liftInProof_3 0 fun _ h => p.cut _ _ h (t.bGt.at h₀ 0)
  have toPArithmeticAction := h₀.liftInProof_3 0 fun _ h => p.round t.langInProof_2 (p.liftCondition_148 t.langInProof_4) _ _ h (t.bGt.at h₀ 0)
    (t.isTranscendenceBasisInProof.at h₀ 0) (t.intermediateFieldAlgebraicNumbers.at h₀ 0)
  have l₁ := t.bGt.next h₀
  have sf := h₁.liftInProof_3 0 fun _ h => p.generatorInProof_7 t.dual t.ext t.langInProof _ _ h (l₁.at h₁ 0)
    ((t.hcardToFinset.next h₀).at h₁ 0) (t.isAlgebraicAdjoin.at h₁ 0) (t.model.at h₁ 0)
  have lw := h₁.liftInProof_3 1 fun _ h => p.generatorInProof_9 _ _ h (l₁.at h₁ 1) ((t.hcardToFinset.next h₀).at h₁ 1) (sf.at h₁ 1)
    (p.generatorInProof_2 t.pole _ ((t.finiteDimensionalIffFg.next h₀).at h₁ 1))
  have rw := h₁.effectiveFormJump fun _ h => p.generatorInProof_10 _ _ h ((toPArithmeticAction.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.liftInProof_3 0 fun _ h => p.step _ _ h (l₂.at h₂ 0) (((isUnitComap.next h₀).next h₁).at h₂ 0)
    ((lw.next h₁).at h₂ 0) (rw.at h₂ 0)
  have sh := h₃.effectiveFormJump fun _ h => p.shrink _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.liftInProof_3 0 fun _ h => p.liftCondition_199 formsImpl (p.power (p.liftCondition_62 t.generatorInProof t.dual t.ext)) _ _ h
    (((l₂.next h₂).next h₃).at h₄ 0) (((((fs.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (sh.at h₄ 0)

theorem jumpGt_4 (t : BallEtaleSizedIteratesData G) (p : BirationalData) (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) {G₀ H : ℕ → ℕ} (h₀ : ValuationCondition H)
    (hLe_70 : ∀ b, G₀ b ≤ H b) (le : ∀ b, G b ≤ H b) (small : ChainLiftValidData H^[99 ^ 1] FamAlgOfSizeCondition_3) :
    (DivisorialModels.PairMvPolynomialCondition G₀ → ChainLiftValidData (jump (jump H))^[99 ^ 1] (ArithmeticCondition_3 NumberFieldFinrankCondition_157)) ∧
      (LogCondition_18 G₀ → ChainLiftValidData (jump (jump H))^[99 ^ 1] (ArithmeticCondition_3 fun d _ => NumberFieldInjectiveCondition_5 d)) := by
  have h₁ := h₀.jumpImpl
  have bGt : ChainLiftValidData H^[99 ^ 0] SizeCalculus.ModelCondition := fun _ h => t.bGt _ fun b => (le b).trans (h b)
  have elimMono := p.generatorInProof_6 t.count sumsImpl G₀ _ _ (fun b => (hLe_70 b).trans (h₀.factorialBound_2 (Nat.zero_le 1) b))
    (h₀.liftInProof_6 1 (h₀.powLeJump (by norm_num))) (bGt.at h₀ 1) (small.at h₀ 1)
  have de := p.algebraicIndependentGtIdeal t.lift t.etale t.dual t.ext _ h₁ ((bGt.next h₀).at h₁ 0)
  exact ⟨fun v => h₁.jumpImpl.liftInProof_3 0 fun _ h => p.points sumsImpl p.birationalInProof_13 _ _ _ h₁ h de (elimMono.1 v),
    fun v => h₁.jumpImpl.liftInProof_3 0 fun _ h => p.goodRegFilter sumsImpl p.birationalInProof_13 _ _ _ h₁ h de (elimMono.2 v)⟩

theorem jumpInProof_27 (s : BoundCondition) (stepBoundInProof_2 : CurvesImpl.NumberFieldInjectiveCondition_2) (lower : CurvesImpl.NumberFieldInjectiveCondition_4) (h₀ : ValuationCondition G)
    (evalIdentity_4 : ChainLiftValidData G^[99 ^ 1] (ArithmeticCondition_3 NumberFieldFinrankCondition_157)) : ChainLiftValidData (jump G) (ArithmeticCondition_3 ArithmeticCondition_179) := by
  have up : ∀ {P Q} (i : ℕ), LiftCondition_210 P Q → ChainLiftValidData G^[99 ^ i] (ArithmeticCondition_3 P) → ChainLiftValidData G^[99 ^ (i + 1)] (ArithmeticCondition_3 Q) :=
    fun i y f => h₀.liftInProof_3 i fun _ h => y _ _ h (f.at h₀ i le_rfl)
  have detMatrix := up 1 s.divisors evalIdentity_4
  have zilberPinkConjectureEqToL := up 3 s.generatorInProof_3 (up 2 s.complex detMatrix)
  have aevalLeMul := up 4 (s.generatorInProof_5 s.size s.generatorInProof_4) zilberPinkConjectureEqToL
  have polynomialMvPolynomial := up 5 (s.integralInProof_7 s.size s.mvPolynomialDvdAeval) aevalLeMul
  intro G' h g d hd
  exact ⟨evalIdentity_4.next h₀ (by norm_num) G' h g d hd, detMatrix.next h₀ (by norm_num) G' h g d hd,
    (up 1 s.integers evalIdentity_4).next h₀ (by norm_num) G' h g d hd, zilberPinkConjectureEqToL.next h₀ (by norm_num) G' h g d hd,
    (up 4 s.monic zilberPinkConjectureEqToL).next h₀ (by norm_num) G' h g d hd, (up 4 (s.arithmeticInProof_148 s.size) zilberPinkConjectureEqToL).next h₀ (by norm_num) G' h g d hd,
    (up 2 (s.canonical stepBoundInProof_2 lower) detMatrix).next h₀ (by norm_num) G' h g d hd, fun h₃ =>
      ⟨aevalLeMul.next h₀ (by norm_num) G' h g d hd h₃, polynomialMvPolynomial.next h₀ (by norm_num) G' h g d hd h₃,
        (up 6 s.powers polynomialMvPolynomial).next h₀ (by norm_num) G' h g d hd h₃⟩⟩

end Arithmetic.MilnorWood.TupleHeightInequality
