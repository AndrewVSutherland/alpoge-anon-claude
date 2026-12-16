import P.EffectiveVojtaInequality.RestrictionOfScalars.IocLeB
import P.AbcPolynomialMethod.RankDimensionComparison.ArithmeticComparisonConstant2
import P.AbcPolynomialMethod.NullSpaceVanishing.ConstantSizeCUnfold2
import P.AbcPolynomialMethod.NullSpaceVanishing.HQQHJ
import P.AbcPolynomialMethod.NullSpaceVanishing.Arithmetic
import P.NumberFieldHouses.EffectiveCurveHeights.MaxSubmodule
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmetic
import P.GaussianGeometryExistence.Diophantine.BinaryGaussianModel

namespace Arithmetic.E.RuleSystemTransfer
def maxSubmoduleConstantFamily (a k : ℕ) : ℕ := maxSubmodule_2 a (2 * k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * k ^ 4))
def constantTupleConstantSizeC (k : ℕ) : ℕ := (maxSubmoduleConstantFamily (5 * k ^ 2) (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k
end Arithmetic.E.RuleSystemTransfer

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

open ConstantFamily in
theorem addBound_198 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (hNeInProof : Nonempty ι)
    (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : PrimePowerModules.UltrafilterTendstoAtTopRepData, s.A ≤ comparisonConstant (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ comparisonConstant (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : BotStepLinesCases W n) (σ : ℝ)
      (E : G.matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      PrimePowerModules.ValuationSubringMvPolynomial ζ (σ ^ 2) → ResidueGeometry.IsUniformLocal (fun ω α => E α ω) → comparisonConstant (a ^ 2) a k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ comparisonConstant (a ^ 2) a k * G.relDep s ζ E σ ∧ ∀ x x' : PrimePowerModules.submoduleInProof_6 (IhCases ι V), x.ForAllDataInProof (IhCases.SubringLamCondition k) →
        x'.ForAllDataInProof (IhCases.SubringLamCondition k) → subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ k →
        |RealValuedLattice.rel (G.subInProof_4 s ζ E σ y x) (G.subInProof_4 s ζ E σ y x') - G.relDep s ζ E σ * comapInProof p dep (s.N * σ) y x x'| ≤
          1 / k * G.relDep s ζ E σ := by
  have hzeroDep_2 : DepMaxCondition := totInProof unfoldAddMul depGeneralPosition evalBoundDep evalBoundDep_2 evalBoundDep_3 cardBoundDep depCount_2 depCount totDep depWide depSubmodule_3 depMax
  have hnum : ComparisonConstantMaxCondition := oneLeMulOfOneLeOfOneLe_4 maxNonneg
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeInProof
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  haveI : Nonempty (PrimePowerModules.WittCoordinatePolynomials.elimInr dep) := by
    obtain ⟨l⟩ := hNeInProof
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ subgroupEquivEval dep := Fintype.card_pos
  have hbkImpl : subgroupEquivEval dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : PrimePowerModules.WittCoordinatePolynomials.elimInr dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc subgroupEquivEval dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have hordImpl : ∀ β : PrimePowerModules.WittCoordinatePolynomials.elimInr dep, PrimePowerModules.WittCellGeometry.fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, polynomialInProof_120⟩ := maxNonneg.2 (subgroupEquivEval dep) k hk
  obtain ⟨hC0Impl, -⟩ := maxNonneg.1 (subgroupEquivEval dep) hb1
  obtain ⟨-, hN, hAF, hFInProof_2, hIntermediateFieldIdentity_2⟩ := hnum (subgroupEquivEval dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ maxSqrt (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k) := (hnum (subgroupEquivEval dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hvImpl, par⟩ := cardMulNonneg (PrimePowerModules.WittCoordinatePolynomials.elimInr dep) (PrimePowerModules.WittCellGeometry.fIff dep) n
    (minMax_2 (subgroupEquivEval dep) k) hε0 hDep_5 hn1 hordImpl
  have core := depCondition_3 G.depDepIdentity dep n k hNeInProof hDepPos_3 hk (maxInProof_15 (subgroupEquivEval dep)) (minMax_2 (subgroupEquivEval dep) k) hε0 hC0Impl (hzeroDep_2 dep) hSubMemPow hDep_5 polynomialInProof_120
    (maxSqrt (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k)) (maxSqrt_2 (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k))
    (maxMaxSqrt (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k)) (maxMaxSqrt_2 (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k)) hA hvImpl par
  have hmono : (comparisonConstant (subgroupEquivEval dep) n k : ℝ) ≤ comparisonConstant (a ^ 2) a k := by
    exact_mod_cast leAddLeftPosOfNeZero _ _ _ _ _ _ hbkImpl hn le_rfl
  refine ⟨⟨maxSqrt (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k), minMax_2 (subgroupEquivEval dep) k, hA, hε0⟩, hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show minMax_2 (subgroupEquivEval dep) k / maxSqrt (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstant (a ^ 2) a k : ℝ) * (minMax_2 (subgroupEquivEval dep) k / maxSqrt (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hIntermediateFieldIdentity_2.trans hmono).trans hσ
    obtain ⟨hl, hZModIdentity_6⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hZModIdentity_6⟩
    calc (1 : ℝ) ≤ comparisonConstant (subgroupEquivEval dep) n k * (maxMaxSqrt (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k) / 2) := hFInProof_2
      _ ≤ comparisonConstant (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

theorem maxSubmoduleBound (M : ℕ) {n n' : ℕ} (h : n ≤ n') : maxSubmodule M n ≤ maxSubmodule M n' := by
  unfold maxSubmodule maxInProof_13 rootsInProof_2 cW maxInProof_2
  gcongr <;> norm_num

open AtomRulesTheory in
theorem maxSubmodule_3 (st : BirationalData) {T : FinDecDepRulesData} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m a : ℕ} {J : ℝ} (hH : OrderReductionHypotheses T s m)
    (hn : T.n ≤ a) (hJImpl : (maxSubmodule_2 a m : ℝ) ≤ J) : PrimeNeZeroCondition_75 T s m (maxSubmodule_2 a m) J := by
  have hQ : 0 < 100 * m ^ 3 := lt_of_lt_of_le (by norm_num) (powBoundInProof_74 hH).2.2.1
  have k1Impl : 1 ≤ maxSubmodule 2000 a ^ 2 := Nat.one_le_pow _ _ (by unfold maxSubmodule; omega)
  have mono : maxSubmodule_2 T.n m ≤ maxSubmodule_2 a m :=
    Nat.pow_le_pow_right hQ (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (maxSubmoduleBound 2000 hn) 2))
  have hF : ArithmeticPrimeCondition T s m (maxSubmodule_2 a m) J := powBoundMaxSubmodule G.nonempty_binaryGaussianModel varArithmetic st hH
    (Nat.pow_le_pow_right hQ (by omega)) (le_trans (Nat.cast_le.2 mono) hJImpl)
  have hIntegrableOnEqBy := filterInProof.hxSubmodule filterInProof.atomSup
  have hOneIdentity_19 := eqZeroOrPosAbsurd_2 hIntegrableOnEqBy depInProof_43 hokRelativeInequalityAt relativeInequalityAtDistCondition cardDep ruleUnfold filterInProof.ruleForAllData
  have hPl := unfoldAtom hIntegrableOnEqBy hOneIdentity_19 relativeInequalityAtDistCondition hokRelativeInequalityAt cardDep ruleUnfold filterInProof.ruleForAllData filterInProof.atomMemMap
  have hR : ArithmeticOrderReductionHypotheses := leRflValuePos hPl filterInProof.atomSup relativeInequalityAtDistCondition hokRelativeInequalityAt cardDep filterInProof.submoduleEvalIdentity filterInProof.univDep ruleUnfold
    filterInProof.ruleForAllData filterInProof.atomMemMap
  have hCardLeR : ArithmeticOrderReductionHypotheses_3 := filterInProof.sumCondition_4 zModUnfold varArithmetic.uniformMordellCountSharpEqRoot relAbsSub
  have hJ0Impl : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJImpl
  have hT := hH.wf
  intro M hM hMJ
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hqyImpl⟩ := hF M hM hMJ
  have hIdealEqBy : 0 < J := primeCondition q J hq hJ0Impl hq2Impl
  refine ⟨q, hq, hMStrictBound, hq2Impl, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hqyImpl y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPolynomial, hEx, hU, hMinpolyIdentity_5, hCardEqLeAddRight, hred⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPolynomial, hEx, hU, hMinpolyIdentity_5, hCardEqLeAddRight, fun y' hy' => ?_⟩
  have h0 := zModEqZero_2 T _ J q y e p y' hT hV hy'
  have hrd := hCardLeR T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (hred y' hy')
  have hdpImpl := tauArithmeticNonneg T _ J q y e hT hIdealEqBy hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hrule := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, hValueNonneg_24, hKBound_4, hlen, hplImpl⟩ := filterInProof.ruleForAllData T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplImpl f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hC0Impl, hC⟩ := sumCondition r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2Impl⟩ := hrd r hr
  have ht := sumCondition_3 r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => RealValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => RealValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' f.P))
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (RealValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 hr2Impl hrule
  have he := leTransPushNeg T.k m _ r.γ s.N hk hH.k hH.subsetAdjoinInlMem hC0Impl hC hValueNonneg_24 hKBound_4
  exact ht.trans (add_le_add le_rfl he)

open AtomRulesTheory in
theorem cardLeRfl (st : BirationalData) {T : FinDecDepRulesData} {a : ℕ} (hT : T.ArithmeticBoundConditionCondition) (hτ : ∀ l, T.τ l ≤ 1)
    (hι : Fintype.card T.ι ≤ a) (hn : T.n ≤ a) : PrimeZMODConditionCondition T (maxSubmoduleConstantFamily a T.k) (maxSubmoduleConstantFamily a T.k) := by
  have hk : 1 ≤ T.k := hT.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := (eqZeroOrPosLeSelfPow T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hPolynomialIdentity_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := addBound_198 T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ := eqZeroOrPosLeSelfPow T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  intro J hJImpl M hM hMJ
  have hJ1 : ((maxSubmodule_2 a (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hJImpl
  have hJ0Impl : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have monicInProof_38 : Arithmetic.intLogHeight M ≤ ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Impl)
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hy⟩ := maxSubmodule_3 st ⟨hT, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolynomialIdentity_3, hsN, hmN⟩ hn hJ1 M hM monicInProof_38
  have hIdealEqBy : 0 < J := primeCondition q J hq hJ0Impl hq2Impl
  refine ⟨q, hq, hMStrictBound, hq2Impl, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPolynomial, hEx, hU, hMinpolyIdentity_5, hCardEqLeAddRight, hR⟩ := hy y e hV
  obtain ⟨hkN, hPowBound_4, hkp, hDifferentiableOnEqPullIff⟩ :=
    eqZeroOrPos_2 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyIdentity_5 hCardEqLeAddRight
  refine ⟨p, hp, s.N * σ, hHkillMvPolynomial, hkp, hkN, hPowBound_4, fun y' hy' => ?_⟩
  obtain ⟨hAlgebraMapNeZero, hDepHalfPos⟩ := hs p W ζ σ E y' hEx hU hDifferentiableOnEqPullIff hCardEqLeAddRight
  have injectiveAlgebraMap_26 := hR y' hy'
  have hdpImpl := tauArithmeticNonneg T _ J q y e hT hIdealEqBy hV
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplImpl⟩ := filterInProof.ruleForAllData T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplImpl f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0Impl, hC⟩ := sumCondition r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hErrBound := eqZeroOrPos T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hAlgebraMapNeZero hC0Impl hC hValueNonneg_24 hKBound_4
  have hRelDepIdentity : 0 < G.relDep s ζ E σ := by
    by_contra h
    push_neg at h
    have : (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.relDep s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqBy_10 : subalgebraMvPolynomial_2 r.S = 1 := rfl
  have ht := filterInProof.sumCondition_2 r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' f.P))
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Arithmetic.comapInProof p T.dep (s.N * σ) y' r.S f.P)
    (fun f => Arithmetic.comapInProof p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (r.K T.o)))
    (Arithmetic.comapInProof p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.relDep s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hRelDepIdentity (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => ⟨hDepHalfPos _ _ hS (hplImpl f hf).2.2.1 (by have := (hplImpl f hf).2.2.2.1; rw [hPowEqBy_10]; omega),
      hDepHalfPos _ _ hS (hplImpl f hf).2.2.2.2 (by rw [hPowEqBy_10]; show 1 + 1 ≤ _; omega)⟩)
    (injectiveAlgebraMap_26 r hr)
  exact ht.trans (add_le_add le_rfl hErrBound)

open ConstantTuple ConstantHAbcStatementCondition in
theorem leTransConstantSizeC_2 (st : BirationalData) : CardComputableCondition constantTupleConstantSizeC := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M hJImpl hτ hplImpl hM hMJ
  have hk1Impl : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := constantSizeCInProof_2 arithmeticConstantTuple_3 ι κ φ n s k hι hκ hφ hn hnk hs
  have hLeTransIdentity_20 : 1 ≤ constantSizeC k := le_trans hk1Impl hk.le
  have hIdealEqBy : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hLeTransIdentity_20) hJImpl
  obtain ⟨x, hA, hG, -⟩ := oneLePow_2 ι φ s k hι hφ hk1Impl hs g τ γ (fun j f => intLogHeight (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hplImpl j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hIdealEqBy.le, by
      rw [div_le_iff₀ hIdealEqBy]; linarith [((hplImpl j hj).1 f).2.2.2]⟩, (hplImpl j hj).2.2.1, (hplImpl j hj).2.2.2⟩)
  have hM' : intLogHeight M ≤ ((subgroupElim_2 ι κ φ n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  have hJ0Impl : ((maxSubmoduleConstantFamily (5 * k ^ 2) (subgroupElim_2 ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ hJImpl
    exact_mod_cast (show maxSubmoduleConstantFamily (5 * k ^ 2) (constantSizeC k) ≤ constantTupleConstantSizeC k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hLeTransIdentity_20))
  have card : Fintype.card (subgroupInProof ι κ φ s) ≤ 5 * k ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hallImpl⟩ := cardLeRfl st (hwf x) (constantSizeCUnfold ι κ φ n s k x hk1Impl) card
    (show n ≤ 5 * k ^ 2 by nlinarith) J hJ0Impl M hM hM'
  refine ⟨q, hq, hMStrictBound, hq2Impl, ?_⟩
  intro y e ρ hyeImpl hρ hQQ_2
  obtain ⟨p, hp, N, hHkillMvPolynomial, hkp, hkN, hPowBound_4, hThree⟩ := hallImpl _ _
    (hJInProof leTransMulNonneg arithmeticConstantTuple_3 ι κ φ n s k hι hκ hφ hn hnk hs (maxSubmoduleConstantFamily (5 * k ^ 2) (constantSizeC k)) J pl w g τ γ M q y e ρ x hJImpl hτ
      (fun j hj => ⟨(hplImpl j hj).1, (hplImpl j hj).2.1⟩) hMStrictBound hyeImpl (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, hHkillMvPolynomial, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hHkillMvPolynomial (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hdivImpl⟩ := arithmeticInProof_68 ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) hQQ_2 hz
  exact hcongInProof coeffEqConstantCoeff depSubmoduleDep depInProof_27 coeffIdentity_3 (hkOneLeCast depInProof_27 arithmeticConstantTuple_3 ltOfLtOfLeUnfold mvPolynomialCastRingHom sizedSupLeSupRight sizedSupLeSupRight_2 hcongSupIdentity) valuePosOneNeZero arithmeticConstantTuple_3 ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => intLogHeight (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => intLogHeight (w i f) / J)
    (fun c => ⟨(hρ c).1.1, hdivImpl c⟩) (fun j _ f => by rw [totalDegree_X]; exact hk1Impl) hkp hkN hPowBound_4
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (hThree _ hrep) hA

end Arithmetic.E.RuleSystemTransfer
