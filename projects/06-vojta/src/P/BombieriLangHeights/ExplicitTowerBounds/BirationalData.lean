import P.BombieriLangHeights.ExplicitTowerBounds.Depth

namespace Arithmetic.TowerFactorials
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.V.SharpForm Arithmetic.CompleteVarieties

structure DomIntegralIdentityFinFaceData : Prop where
  sizes : DivisorialModels.PairFilterLogUpdateCommData
  langInProof_4 : DivisorialModels.CharZeroValuationSubringCondition_8
  fraction : DivisorialModels.CharZeroValuationSubringCondition_13
  cardIffValuationIdentity : DivisorialModels.FiniteDimensionalSubalgebraCondition
  descend : DivisorialModels.CharZeroTrdegCondition_2
  langInProof_3 : DivisorialModels.CharZeroValuationSubringCondition_12
  formallyUnramifiedLocalization : DivisorialModels.RingAutAlgebraicNumbersCondition
  langInProof_5 : DivisorialModels.CharZeroDerivationCondition_13
  langInProof_2 : DivisorialModels.EtaleCoordinatesAlgOfSizeCondition
  hTrueGt : CharZeroIntermediateFieldCondition_4.CharZeroSubalgebraCondition_2 fun _ _ _ _ => True
  langInProof : IdealSheafHeights.CharZeroMvPolynomialCondition_7
  base : IdealSheafHeights.NumberFieldCharZeroCondition_5
  closure : SpaceAnalyticAtCondition.CharZeroDerivationCondition_2
  maximalIdealEqLog : NumberFieldPlaceCondition
  count : PairForm.PairNumberFieldCondition
  trdeg : NumberFieldCharZeroCondition_4
  basis : CharZeroHasTrdegCondition_2
  evaluation : NumberFieldCharZeroCondition_2
  basic : SizeCalculus.AlgOfSizeNatAbsCondition_2
  monic : SizeCalculus.AlgOfSizeMvPolynomialCondition
  charpoly : SizeCalculus.MatrixMvPolynomialCondition_11
  langInProof_8 : SizeCalculus.PolynomialMvPolynomialCondition_5
  langInProof_7 : SizeCalculus.MvPolynomialPolynomialCondition_6
  arithmeticInProof : GrowthSteps.MonotoneConditionCondition
  root : LangImpl.NumberFieldPolynomialCondition (GrowthSteps.arithmeticInProof 0)^[9]
  height : NumberFieldQuotOfSizeCondition (GrowthSteps.arithmeticInProof 0)^[9]
  sized : CharZeroIsTranscendenceBasis
  reg : CharZeroGermCondition
  regular : CharZeroGermCondition_5
  transfer : SharpForm.NumberFieldGermCondition

structure BirationalData : Prop where
  hcardToFinset : TowerFactorials.CharZeroAlgebraicIndependent
  langInProof_17 : TowerFactorials.CharZeroValuationSubringCondition_28
  isUnitDet_8 : TowerFactorials.DerivationConditionCondition
  hstepHquot : TowerFactorials.ArithmeticCondition_10
  liftCondition_213 : TowerFactorials.LiftCondition_39
  boundIsLocalization : TowerFactorials.ArithmeticAbelianHeightsCondition_19
  liftCondition_197 : TowerFactorials.LiftCondition_32
  hliftBGt : TowerFactorials.ArithmeticCondition_78
  bGtFactor : TowerFactorials.LiftCondition_70
  lamCondition_12 : TowerFactorials.LamCondition_20
  langInProof_10 : TowerFactorials.ArithmeticCondition_261
  liftCondition_202 : TowerFactorials.LiftCondition_47
  langInProof_13 : TowerFactorials.LiftConditionCondition_9
  liftCondition_193 : TowerFactorials.LiftCondition_36
  liftCondition_210 : TowerFactorials.LiftCondition_35
  liftCondition_195 : TowerFactorials.LiftCondition_38
  langInProof_19 : TowerFactorials.ErrCoreCondition
  hgInProof : TowerFactorials.CardCarrierCondition
  hqAeval : TowerFactorials.LiftLangCondition
  hgHgg : TowerFactorials.LiftLangCondition_2
  errCondition_5 : TowerFactorials.ErrCondition_3
  langCondition_21 : TowerFactorials.LangCondition_16
  langCondition_23 : TowerFactorials.LangCondition_13
  langCondition_22 : TowerFactorials.LangCondition_20
  langInProof_9 : TowerFactorials.SizeDepthCondition_3
  sizeHeight : TowerFactorials.AbcStatementTowerCondition
  langInProof_16 : TowerFactorials.CharZeroGenCondition
  langInProof_18 : TowerFactorials.TowerFactorialSizeCondition
  factorialBetaReduce : TowerFactorials.ArithmeticAllDegreesFormCondition_37
  rootSharpMordellConjecture_11 : TowerFactorials.AbcStatementCondition

theorem bGtPowLePowRight {a : ℕ} {G : ℕ → ℕ} (h : ∀ i, 0 < i → lamInProof a G^[i]) {i j : ℕ} (hi : 0 < i) (hij : 99 * i ≤ j) :
    MatrixTranslateIsSymmPhaseCases a G^[i] G^[j] := by
  refine ⟨h i hi, fun b => ?_⟩
  have h₁ := h 1 one_pos
  have le : id ≤ G := fun x => by
    have := (Nat.le_self_pow (n := 4) (by norm_num) (a + x + 2)).trans (h₁.matrixEqFinitePlace x)
    simp only [Function.iterate_one] at this
    change x ≤ G x
    omega
  rw [← Function.iterate_mul]
  exact Function.monotone_iterate_of_id_le le (by omega) b

theorem basicMonic (k : DomIntegralIdentityFinFaceData) (p : BirationalData) : LamSizeCondition :=
  p.langCondition_22 k.arithmeticInProof (p.langCondition_21 k.basic k.monic k.charpoly k.langInProof_8 k.langInProof_7) (p.langCondition_23 k.sized) k.root
    k.height

theorem basicMonicIterateMul (k : DomIntegralIdentityFinFaceData) (p : BirationalData) (a : ℕ) : PairValuationSubringCondition a (rankLePow a)^[99 ^ 2 * (2 * a + 1)] := by
  have powDvdIdeal := basicMonic k p a
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * a + 1 := ⟨_, rfl⟩
  rw [← hc]
  have st : ∀ i j, 0 < i → 99 * i ≤ j → MatrixTranslateIsSymmPhaseCases a (rankLePow a)^[i] (rankLePow a)^[j] := fun _ _ => bGtPowLePowRight powDvdIdeal
  have tm := p.lamCondition_12 _ _ (rankLePow a)^[99 * c] (powDvdIdeal 99 (by norm_num))
    (fun b => by rw [← Function.iterate_mul, hc]) (p.hliftBGt k.hTrueGt p.hcardToFinset _ _ _ (st 1 99 one_pos le_rfl))
    (p.bGtFactor p.hcardToFinset _ _ _ (st 1 99 one_pos le_rfl))
  exact p.langInProof_10 k.closure k.langInProof_2 k.langInProof p.langInProof_17 _ _ _
    (st (99 * c) (99 ^ 2 * c) (by omega) (by omega)) tm

theorem coreSize (k : DomIntegralIdentityFinFaceData) (p : BirationalData) (g : ℕ) : Core g (size (depth g)) := by
  have powDvdIdeal := basicMonic k p (g + 1)
  have bound := p.langInProof_9 g
  have natDegreeEqQ := basicMonicIterateMul k p (g + 1)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * (g + 1) + 1 := ⟨_, rfl⟩
  rw [← hc] at bound natDegreeEqQ
  have st : ∀ i j, 0 < i → 99 * i ≤ j → MatrixTranslateIsSymmPhaseCases (g + 1) (rankLePow (g + 1))^[i] (rankLePow (g + 1))^[j] :=
    fun _ _ => bGtPowLePowRight powDvdIdeal
  have re := fun j hj => p.isUnitDet_8 _ _ _ (st 1 j one_pos hj)
  have ge := p.hstepHquot _ _ _ (st 1 99 one_pos le_rfl)
  have mulBoundInProof := p.liftCondition_213 k.langInProof_4 k.fraction k.cardIffValuationIdentity k.descend k.langInProof_3 k.formallyUnramifiedLocalization
    k.langInProof_5 _ _ _ (st 99 (99 ^ 2) (by norm_num) (by norm_num)) ge
  have constantCoeffEqAdd := p.boundIsLocalization k.langInProof_4 k.langInProof_2 _ _ _ (st (99 ^ 2) (99 ^ 3) (by norm_num) (by norm_num))
    (re _ (by norm_num)) mulBoundInProof
  have algebraMapInProof_10 := p.liftCondition_197 k.langInProof_2 _ _ _ (st (99 ^ 3) (99 ^ 4) (by norm_num) (by norm_num)) (re _ (by norm_num)) constantCoeffEqAdd
  have la := fun j hj => p.langInProof_13 k.maximalIdealEqLog _ _ _ (st (99 ^ 2 * c) j (by omega) hj) natDegreeEqQ
  have psImpl := fun j hj => p.liftCondition_195 k.maximalIdealEqLog _ _ _ (st 1 j one_pos hj)
  have toPArithmeticAction := p.liftCondition_202 _ _ _ (st (99 ^ 4) (99 ^ 6 * c) (by norm_num) (by omega)) algebraMapInProof_10
  have aevalMemSubmodule := p.liftCondition_193 k.maximalIdealEqLog _ _ _ (st (99 ^ 6 * c) (99 ^ 7 * c) (by omega) (by omega)) (la _ (by omega)) toPArithmeticAction
  have fa := p.liftCondition_210 k.maximalIdealEqLog _ _ _ (st (99 ^ 7 * c) (99 ^ 8 * c) (by omega) (by omega)) (psImpl _ (by omega))
    (la _ (by omega)) aevalMemSubmodule
  have hg := p.langInProof_19 k.maximalIdealEqLog k.count _ _ _ (st (99 ^ 8 * c) (99 ^ 9 * c) (by omega) (by omega))
    (psImpl _ (by omega)) fa
  exact ⟨_, powDvdIdeal _ (by omega), psImpl _ (by omega), hg, p.hgInProof _ _ _ (st 1 _ one_pos (by omega)), bound⟩

theorem computableCurves (k : DomIntegralIdentityFinFaceData) (p : BirationalData)
    (h : NumberFieldGermCondition_3 (fun n β d => towerInProof (n + d) β) fun n β d L => L + towerInProof (n + d) β) :
    TowerCondition_2 ∧ TowerCondition_3 ∧ TowerCondition_4 := by
  have good := p.langInProof_18 k.reg k.regular k.transfer p.hcardToFinset p.langInProof_16 _ _ h
  beta_reduce at good
  obtain ⟨h₁, h₂, h₃⟩ := p.rootSharpMordellConjecture_11 (p.sizeHeight k.arithmeticInProof)
  have lang := h₂ (p.hgHgg k.sizes _ _ _ _ (coreSize k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good)
  refine ⟨h₁ (p.hqAeval k.sizes _ _ _ _ (coreSize k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good), lang, ?_⟩
  unfold TowerCondition_3 DivisorialModels.RegularPairCondition at lang
  have projectiveVarieties_2 := p.errCondition_5 k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at projectiveVarieties_2
  exact h₃ projectiveVarieties_2

theorem goodReg (k : DomIntegralIdentityFinFaceData) (p : BirationalData) (E : ℕ → ℕ → ℕ) (hE : ∀ g, E (g + 1) (sizeDepth_2 g) = towerFactorial g)
    (h : NumberFieldGermCondition_3 (fun n β _ => E n β) fun n β d L => E n β * (d * (1 + Real.log d) ^ E n β + L) + d) :
    AbcStatementPairCondition_2 ∧ TowerLogCondition ∧ TowerLogCondition_3 := by
  have good := p.langInProof_18 k.reg k.regular k.transfer p.hcardToFinset p.langInProof_16 _ _ h
  simp only [hE] at good
  have nonneg : ∀ (g d : ℕ) (L : ℝ), 0 ≤ L → 0 ≤ towerFactorial g * (d * (1 + Real.log d) ^ towerFactorial g + L) + d :=
    fun g d L hL => by
      have := Real.log_natCast_nonneg d
      positivity
  obtain ⟨h₁, h₂, h₃⟩ := p.factorialBetaReduce (p.sizeHeight k.arithmeticInProof)
  have lang := h₂ (p.hgHgg k.sizes _ _ _ _ (coreSize k p) nonneg good)
  refine ⟨h₁ (p.hqAeval k.sizes _ _ _ _ (coreSize k p) nonneg good), lang, ?_⟩
  unfold TowerLogCondition at lang
  have projectiveVarieties_2 := p.errCondition_5 k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at projectiveVarieties_2
  exact h₃ projectiveVarieties_2

end Arithmetic.TowerFactorials
