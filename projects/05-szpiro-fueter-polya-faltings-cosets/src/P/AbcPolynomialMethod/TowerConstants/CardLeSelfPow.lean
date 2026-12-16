import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb
import P.AbcPolynomialMethod.TowerConstants.CardLeSelfPow2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.RationalAbc
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits MvPolynomial E E.RuleSystemTransfer
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

open ConstantFamily in
theorem addBound_453 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n b k : ℕ) (hNeInProof : Nonempty ι)
    (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι * n ≤ b) (hk : 1 ≤ k) :
    ∃ s : PrimePowerModules.UltrafilterTendstoAtTopRepData, s.A ≤ comparisonConstant b n k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ comparisonConstant b n k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : BotStepLinesCases W n) (σ : ℝ)
      (E : G.matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      PrimePowerModules.ValuationSubringMvPolynomial ζ (σ ^ 2) → ResidueGeometry.IsUniformLocal (fun ω α => E α ω) → comparisonConstant b n k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ comparisonConstant b n k * G.relDep s ζ E σ ∧ ∀ x x' : PrimePowerModules.submoduleInProof_6 (IhCases ι V), x.ForAllDataInProof (IhCases.SubringLamCondition k) →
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
  have hbkImpl : subgroupEquivEval dep ≤ b := by
    have h := Fintype.card_le_of_injective
      (fun β : PrimePowerModules.WittCoordinatePolynomials.elimInr dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans hι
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
  have hmono : (comparisonConstant (subgroupEquivEval dep) n k : ℝ) ≤ comparisonConstant b n k := by
    exact_mod_cast leAddLeftPosOfNeZero _ _ _ _ _ _ hbkImpl le_rfl le_rfl
  refine ⟨⟨maxSqrt (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k), minMax_2 (subgroupEquivEval dep) k, hA, hε0⟩, hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show minMax_2 (subgroupEquivEval dep) k / maxSqrt (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstant b n k : ℝ) * (minMax_2 (subgroupEquivEval dep) k / maxSqrt (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hIntermediateFieldIdentity_2.trans hmono).trans hσ
    obtain ⟨hl, hZModIdentity_6⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hZModIdentity_6⟩
    calc (1 : ℝ) ≤ comparisonConstant (subgroupEquivEval dep) n k * (maxMaxSqrt (subgroupEquivEval dep) n (minMax_2 (subgroupEquivEval dep) k) / 2) := hFInProof_2
      _ ≤ comparisonConstant b n k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

open AtomRulesTheory in
theorem cardLeSelfPow : AbcStatementRelativeInequalityAt_3 := by
  intro hL T b hT hτ hι
  have hk : 1 ≤ T.k := hT.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := (eqZeroOrPosLeSelfPow T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hPolynomialIdentity_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := addBound_453 T.dep T.n b (20 * T.k ^ 4) hT.ne hT.dep hι (by omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ := eqZeroOrPosLeSelfPow T.k (ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  intro J hJImpl M hM hMJ
  have hJ1 : ((SubIffFamCondition_2.constantFamilyComparisonConstant_4 T.n (2 * T.k * ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hJImpl
  have hJ0Impl : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have monicInProof_38 : Arithmetic.intLogHeight M ≤ ((2 * T.k * ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Impl)
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hy⟩ := SubIffFamCondition_2.filterHxSubmodule ⟨hT, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolynomialIdentity_3, hsN, hmN⟩ hJ0Impl
    (SubIffFamCondition_2.cardIdentityPowBound hL ⟨hT, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolynomialIdentity_3, hsN, hmN⟩ le_rfl hJ1) M hM monicInProof_38
  have hIdealEqBy : 0 < J := primeCondition q J hq hJ0Impl hq2Impl
  refine ⟨q, hq, hMStrictBound, hq2Impl, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPolynomial, hEx, hU, hMinpolyIdentity_5, hCardEqLeAddRight, hR⟩ := hy y e hV
  obtain ⟨hkN, hPowBound_4, hkp, hDifferentiableOnEqPullIff⟩ :=
    eqZeroOrPos_2 T.k (ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyIdentity_5 hCardEqLeAddRight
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
  have hErrBound := eqZeroOrPos T.k (ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4)) _ r.γ _ hk rfl hAlgebraMapNeZero hC0Impl hC hValueNonneg_24 hKBound_4
  have hRelDepIdentity : 0 < G.relDep s ζ E σ := by
    by_contra h
    push_neg at h
    have : (ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4) : ℝ) * G.relDep s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqBy_10 : subalgebraMvPolynomial_2 r.S = 1 := rfl
  have ht := filterInProof.sumCondition_2 r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' f.P))
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Arithmetic.comapInProof p T.dep (s.N * σ) y' r.S f.P)
    (fun f => Arithmetic.comapInProof p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (r.K T.o)))
    (Arithmetic.comapInProof p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.relDep s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily.comparisonConstant b T.n (20 * T.k ^ 4) : ℕ) : ℝ)) hRelDepIdentity (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => ⟨hDepHalfPos _ _ hS (hplImpl f hf).2.2.1 (by have := (hplImpl f hf).2.2.2.1; rw [hPowEqBy_10]; omega),
      hDepHalfPos _ _ hS (hplImpl f hf).2.2.2.2 (by rw [hPowEqBy_10]; show 1 + 1 ≤ _; omega)⟩)
    (injectiveAlgebraMap_26 r hr)
  exact ht.trans (add_le_add le_rfl hErrBound)

end Arithmetic.RationalAbc
