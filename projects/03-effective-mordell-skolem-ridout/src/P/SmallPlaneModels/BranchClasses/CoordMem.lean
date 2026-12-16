module
public import P.SmallPlaneModels.DifferentialsAndResidues.Chart
public import P.SmallPlaneModels.ChartEquations.CoreBranch
public import P.SmallPlaneModels.BranchClasses.ValuationSubring3

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial Arithmetic.CurveReduction.TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K]
  [CharP K p] [CommRing A] [Algebra (TruncatedWittVectorCarrier p k) A] {σ : DepTauCardDepData} {x : σ.EqnNumUnitIrredCases → TruncatedWittVectorCarrier p k}
  {M : RedCoordAlgebraMapRedData p k K A} {z : A}
  {β : DPosEtaTopIrredData σ} {y : β.CoeffValueInverseIrredCases → TruncatedWittVectorCarrier p k}

open DepTauCardDepData DPosEtaTopIrredData

namespace DepTauCardDepData.CoreCoreAevalEqZeroAevalAevalData

omit [IsAlgClosed k] [submoduleInProof_4 k K] [CharP K p] in
theorem redEqAeval (M : RedCoordAlgebraMapRedData p k K A) (y : β.CoeffValueInverseIrredCases → TruncatedWittVectorCarrier p k) :
    M.red (aeval M.coord (monomialCoeff y)) = aeval M.algebraMapIdentity (monomialCoeff (onePointSubfield_2 y)) := by
  rw [M.aevalIdentity_108, ← polynomialMapAddGt]

omit [Fact p.Prime] [IsAlgClosed k] [submoduleInProof_4 k K] [CharP K p] in
private theorem valuationLeOne_5 {P : valuationSubringInProof k K} {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (algebraMapLeOne P a) (pow_le_one' ht n)

variable (h : CoreCoreAevalEqZeroAevalAevalData x M z) (hy : AnalyticOnNhdSubfieldCondition y x)
include h

omit [CharP K p] in
private theorem redIdentity_30 {c : σ.Γ} {P : valuationSubringInProof k K} (hc : (h.chartImpl c).ValuationCondition P) (s : σ.mvPowerSeries_2) :
    P.1 (σ.chartSize_5 M.algebraMapIdentity (M.red z) (kerEqIdeal (onePointSubfield_2 x)) (chartSize_2 (onePointSubfield_2 x)) s) =
      P.1 (M.red (aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c s))) *
        WithZero.exp (((σ.wt s : ℤ) • supportValuationSubring k M.algebraMapIdentity) P) := by
  rw [h.cardBoundCount.value c s, h.cardBoundCount.toGenIndexLocRedData.chartMonic.aevalAevalIdentity_11 ((h.finitePlaceIffField c P).1 hc),
    M.redEqAevalAeval, h.redIdentity_11, h.redIdentity_12, aevalAevalEq_2]

omit [CharP K p] in
private theorem redIff_2 {c : σ.Γ} {P : valuationSubringInProof k K} (hc : (h.chartImpl c).ValuationCondition P) (s : σ.mvPowerSeries_2) :
    P.1 (M.red (aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c s))) = 1 ↔
      WithZeroExpCondition ((σ.wt s : ℤ) • supportValuationSubring k M.algebraMapIdentity)
        (σ.chartSize_5 M.algebraMapIdentity (M.red z) (kerEqIdeal (onePointSubfield_2 x)) (chartSize_2 (onePointSubfield_2 x)) s) P := by
  rw [WithZeroExpCondition, h.redIdentity_30 hc s]
  constructor
  · intro e
    rw [e, one_mul]
  · intro e
    exact (mul_eq_right₀ WithZero.exp_ne_zero).1 e

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] h in
private theorem redIdentity_21 (c : σ.Γ) (j : Fin 3) :
    σ.chartSize_5 M.algebraMapIdentity (M.red z) (kerEqIdeal (onePointSubfield_2 x)) (chartSize_2 (onePointSubfield_2 x)) (σ.s c j) =
      σ.chartSize_3 M.algebraMapIdentity (M.red z) (kerEqIdeal (onePointSubfield_2 x)) (chartSize_2 (onePointSubfield_2 x)) c j := by
  change σ.chartSize_4 _ _ _ (σ.wt (σ.s c j)) _ = σ.chartSize_4 _ _ _ 4 _
  rw [σ.hEqInProof_3]

omit [CharP K p] in
private theorem redIff_3 {c : σ.Γ} {P : valuationSubringInProof k K} (hc : (h.chartImpl c).ValuationCondition P) (j : Fin 3) :
    P.1 (M.red (aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c (σ.s σ.chartSize j)))) = 1 ↔
      WithZeroExpCondition (((4 : ℕ) : ℤ) • supportValuationSubring k M.algebraMapIdentity)
        (σ.chartSize_3 M.algebraMapIdentity (M.red z) (kerEqIdeal (onePointSubfield_2 x)) (chartSize_2 (onePointSubfield_2 x)) σ.chartSize j)
        P := by
  rw [h.redIff_2 hc, σ.hEqInProof_3, redIdentity_21]

theorem coord_mem {P : valuationSubringInProof k K} (hP : P.1 M.algebraMapIdentity ≤ 1) : M.coord ∈ M.subalgebraInProof_27 (aevalAevalInProof_3 x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.jLeFinrank P
  have hA := h.cardBoundCount.toGenIndexLocRedData
  have hex := ((hA.chartImpl σ.chartSize).toCommGroupTopologicalSpaceOpenData.iffMaxIdentityFinsupp P).1
    (by rw [← toAffinePoint_4, hA.hChartSizeIdentity]; exact hP)
  have hmul := h.chartEqAevalAeval c σ.chartSize
  rw [h.chartEqCoord.1] at hmul
  exact RedCoordAlgebraMapRedData.uMemSubalgebra (hc.aevalAevalMemSubalgebra _) ((h.redIff_3 hc 0).2 hex)
    (hc.aevalAevalMemSubalgebra _) hmul

include hy

omit [CharP K p] in
theorem coreBranch : β.InjectiveInjectiveMvPolynomialEta M.algebraMapIdentity
    (σ.chartSize_5 M.algebraMapIdentity (M.red z) (kerEqIdeal (onePointSubfield_2 x)) (chartSize_2 (onePointSubfield_2 x)))
    (monomialCoeff (onePointSubfield_2 y)) (valueInProof (onePointSubfield_2 y)) :=
  (hy.map toFunCoeff).coreBranch h.cardBoundCount

theorem coordAeval_2 (i : Fin β.r) {P : valuationSubringInProof k K}
    (hP : P.1 (M.red (aeval M.coord (monomialCoeff y)) - algebraMap k K (toFunCoeff (valueInProof y i))) < 1) :
    M.ValuationSubringAlgebraMapCondition_2 (aevalAevalInProof_3 x M.coord z) P
      (aeval M.coord (monomialCoeff y) - algebraMap (TruncatedWittVectorCarrier p k) A (valueInProof y i)) := by
  rw [redEqAeval] at hP
  obtain ⟨e, -, -, hEtaNeLeftNeZeroOfMul, hSubringMembershipEqPowLeOne, htop, hbot⟩ := (h.coreBranch hy).valuationIdentity_19 P i hP
  obtain ⟨c, hc⟩ := h.jLeFinrank P
  obtain ⟨κ, hκ, hvImpl⟩ := h.aevalAevalEqEvalEval c
  have hfac : (aeval M.coord (monomialCoeff y) - algebraMap (TruncatedWittVectorCarrier p k) A (valueInProof y i)) *
      aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c (β.bot i e)) =
      aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c (β.top i e)) *
        aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c β.eta) ^ (e.val + 1) := by
    obtain ⟨q, hq⟩ := hy.identities.factor i e
    have e0 := congrArg (aevalAeval M.coord z) hq
    rw [map_sub, map_mul (aevalAeval M.coord z) (polynomialMvPolynomial_12 x), h.aeval_eq_zero, zero_mul, sub_eq_zero] at e0
    simp only [map_mul, map_pow, hvImpl, aevalAeval_C, map_sub, aeval_C, β.yEqZero_2] at e0
    refine (hκ.pow (σ.wt (β.bot i e))).mul_right_cancel ?_
    rw [β.yEqZero_2]
    linear_combination e0
  have hw := h.redIdentity_30 hc β.eta
  have hZ0 : M.red (aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c β.eta)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hw
    exact hEtaNeLeftNeZeroOfMul ((Valuation.zero_iff _).1 hw)
  have hZ1 : P.valuationIdentity (M.red (aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c β.eta))) ≤ 1 := by
    rw [P.subtypeIdentity hEtaNeLeftNeZeroOfMul, P.subtypeIdentity hZ0, ← WithZero.exp_add] at hw
    have := WithZero.exp_injective hw
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  exact RedCoordAlgebraMapRedData.unitSubalgebra hfac (hc.aevalAevalMemSubalgebra _) ((h.redIff_2 hc _).2 hbot)
    (hc.aevalAevalMemSubalgebra _) ((h.redIff_2 hc _).2 htop) (hc.aevalAevalMemSubalgebra _) hZ0 hZ1

omit hy in
theorem coordAeval (y : β.CoeffValueInverseIrredCases → TruncatedWittVectorCarrier p k) {P : valuationSubringInProof k K} (hP : 1 < P.1 M.algebraMapIdentity) :
    M.ValuationSubringAlgebraMapCondition_2 (aevalAevalInProof_3 x M.coord z) P (aeval M.coord (monomialCoeff y)) := by
  have hA := h.cardBoundCount.toGenIndexLocRedData
  obtain ⟨c, hc⟩ := h.jLeFinrank P
  have hmul : M.coord * aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c (σ.s σ.chartSize 0)) =
      aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c (σ.s σ.chartSize 1)) := by
    have hm := h.chartEqAevalAeval c σ.chartSize
    rwa [h.chartEqCoord.1] at hm
  have hex := ((hA.chartImpl σ.chartSize).toCommGroupTopologicalSpaceOpenData.free P).resolve_left fun e => (not_le.2 hP) (by
    rw [← hA.hChartSizeIdentity]
    exact ((hA.chartImpl σ.chartSize).toCommGroupTopologicalSpaceOpenData.iffMaxIdentityFinsupp P).2 e)
  have h1 := (h.redIff_3 hc 1).2 hex
  have hN1 : IsUnit (aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c (σ.s σ.chartSize 1))) :=
    M.redIsUnit _ fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
  have huw : M.coord * (aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c (σ.s σ.chartSize 0)) *
      Ring.inverse (aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c (σ.s σ.chartSize 1)))) = 1 := by
    rw [← mul_assoc, hmul, Ring.mul_inverse_cancel _ hN1]
  have hw := RedCoordAlgebraMapRedData.uMemSubalgebra (hc.aevalAevalMemSubalgebra _) h1 (hc.aevalAevalMemSubalgebra _)
    (u := aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c (σ.s σ.chartSize 0)) *
      Ring.inverse (aevalAeval (h.chartImpl c).x (h.chartImpl c).y (polynomialMvPolynomial_4 x c (σ.s σ.chartSize 1))))
    (by rw [mul_assoc, Ring.inverse_mul_cancel _ hN1, mul_one])
  have hrw := eq_inv_of_mul_eq_one_right (by rw [← map_mul, huw, map_one] : M.red M.coord * M.red _ = 1)
  have hValueNeZero_17 : M.algebraMapIdentity ≠ 0 := fun e => by simp [e] at hP
  refine RedCoordAlgebraMapRedData.aevalInProof_17 huw hw ?_ (RedCoordAlgebraMapRedData.redBoundMapDiv hw ?_ ?_) (monicInProof_13 y)
  · rw [hrw, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hP
  · rw [hrw]
    exact inv_ne_zero hValueNeZero_17
  · rw [hrw, ← zpow_neg_one, P.valuationIdentityIdentity]
    have := hA.formallyUnramifiedLocalization P
    linarith

theorem valuationSubringEqAeval (hk : ArithmeticCondition_17 k (σ.irredInProof * β.d)) (F : LiftValuationSubringLiftIsRegular M (aevalAevalInProof_3 x M.coord z))
    {f : K} (hf : f ∈ submoduleInProof_62 k M.algebraMapIdentity (p + 1)) :
    F.valuationSubringInProof_32 f = ∑ i, valuationSubringInProof_13 k (aeval M.algebraMapIdentity (monomialCoeff (onePointSubfield_2 y)))
      (valuationSubringInProof_30 (aeval M.algebraMapIdentity (monomialCoeff (onePointSubfield_2 y))) (toFunCoeff (valueInProof y i))
        (f / derivationRatFunc k M.algebraMapIdentity (aeval M.algebraMapIdentity (monomialCoeff (onePointSubfield_2 y))) ^ (p + 1) *
          algebraMapCoeff_2 (valueInProof y i) (aeval M.algebraMapIdentity (monomialCoeff (onePointSubfield_2 y))))) := by
  have hB := h.coreBranch hy
  have hd0Impl := β.d_pos
  have hn := σ.twoLeUnfoldLe
  have hξ : ∀ P : valuationSubringInProof k K, P.1 (M.red (aeval M.coord (monomialCoeff y))) ≤ 1 → P.1 M.algebraMapIdentity ≤ 1 := by
    intro P ht
    by_contra hP
    have h1 := (hB.infinity P hP).2
    rw [redEqAeval] at ht
    have := (P.vAddIffValuation _).2 ht
    omega
  rw [← redEqAeval M y]
  refine F.valuationSubringIdentity_28 h.mvPolynomialInProof_17 h.aevalAevalCoord (by rw [redEqAeval]; exact hB.mvPolynomialInProof_17)
    hB.injective (fun i P hP => ⟨h.coordAeval_2 hy i hP, ?_⟩)
    (fun P hP => ⟨h.coordAeval y (lt_of_not_ge fun c => (not_le.2 hP) ?_), ?_⟩)
    (fun P h1 hP => ⟨?_, ?_⟩) hf
  · rw [redEqAeval] at hP ⊢
    obtain ⟨e, he, -⟩ := hB.valuationIdentity_19 P i hP
    have := hk (e.val + 1) (Nat.succ_pos _) (by have := e.isLt; omega)
    have heImpl : P.valuationIdentity (aeval M.algebraMapIdentity (monomialCoeff (onePointSubfield_2 y)) - algebraMap k K (toFunCoeff (y (.value i)))) =
        e.val + 1 := he
    rw [heImpl]
    exact_mod_cast this
  · rw [redEqAeval]
    exact valuationLeOne_5 c _
  · have hP' : ¬P.1 M.algebraMapIdentity ≤ 1 := fun c => (not_le.2 hP) (by rw [redEqAeval]; exact valuationLeOne_5 c _)
    rw [redEqAeval, (hB.infinity P hP').2]
    have := hk β.d hd0Impl (Nat.le_mul_of_pos_left _ (by omega))
    push_cast
    exact neg_ne_zero.2 this
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (h.coord_mem (hξ P hP))) (aeval_mem_adjoin_singleton _ _)
  · have hs : CoeffSubfieldCondition k (M.red (aeval M.coord (monomialCoeff y))) := by rw [redEqAeval]; exact hB.mvPolynomialInProof_17
    rw [supportValuationSubringEq hs P, redEqAeval]
    refine hB.formallyUnramifiedLocalization P (hξ P hP) fun i => ?_
    have := (h1 i).ge
    rw [redEqAeval] at this
    exact not_lt.2 this

end DepTauCardDepData.CoreCoreAevalEqZeroAevalAevalData

end Arithmetic.CurveReduction
