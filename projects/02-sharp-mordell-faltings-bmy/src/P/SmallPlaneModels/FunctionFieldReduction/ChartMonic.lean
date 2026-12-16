module
public import P.SmallPlaneModels.ChartEquations.Congr
public import P.SmallPlaneModels.FunctionFieldReduction.Irreducible

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K] {σ : DepTauCardDepData} {ξ υ : K}
  {x : σ.EqnNumUnitIrredCases → k}

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem aevalAevalMemAdjoin (u v : K) (q : k[X][Y]) : aevalAeval u v q ∈ adjoin k {u, v} := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine mul_mem ?_ (pow_mem (subset_adjoin _ _ (by simp)) n)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial m a =>
      rw [aeval_monomial]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (subset_adjoin _ _ (by simp)) m)

namespace DepTauCardDepData

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem aevalAevalIdentity_33 (c : σ.Γ) (j : Fin 3) :
    σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c j =
      aevalAeval ξ υ (chartSize_2 x (σ.s c j)) /
        aevalAeval ξ υ (derivative (polynomialMvPolynomial_12 x)) ^ (4 * σ.irredInProof) :=
  rfl

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem aevalAevalIdentity_36 (hy : aevalAeval ξ υ (derivative (polynomialMvPolynomial_12 x)) ≠ 0) (c : σ.Γ) :
    σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c =
      aevalAeval ξ υ (chartSize_2 x (σ.s c 1)) / aevalAeval ξ υ (chartSize_2 x (σ.s c 0)) := by
  rw [toAffinePoint_4, arithmeticInProof_6, aevalAevalIdentity_33, aevalAevalIdentity_33, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem aevalAevalIdentity_37 (hy : aevalAeval ξ υ (derivative (polynomialMvPolynomial_12 x)) ≠ 0) (c : σ.Γ) :
    σ.toAffinePoint_5 ξ υ (kerEqIdeal x) (chartSize_2 x) c =
      aevalAeval ξ υ (chartSize_2 x (σ.s c 2)) / aevalAeval ξ υ (chartSize_2 x (σ.s c 0)) := by
  rw [toAffinePoint_5, arithmeticInProof_10, aevalAevalIdentity_33, aevalAevalIdentity_33, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem Core.aevalAevalDistinct (h : Core x) (hc : TranscendentalTranscendentalMonic ξ υ (polynomialMvPolynomial_12 x)) (c : σ.Γ) :
    aevalAeval ξ υ (chartSize_2 x (σ.s c 0)) ≠ 0 ∧
      aevalAeval ξ υ (σ.derivativeInProof_3 (kerEqIdeal x) (chartSize_2 x) c) ≠ 0 := by
  rw [← mul_ne_zero_iff, ← map_mul, Ne, hc.mvPolynomialIffPowerSeries]
  intro hdvd
  have h1 := CoeffCondition_9.cEqZero_4 (monicInProof x σ.chartSize) (h.nonzero c) (c := fun _ => 1)
    (by simpa using hdvd)
  exact one_ne_zero (congrFun h1 ())

private theorem Core.aevalAevalDivMulCancel (h : Core x) (hk : ArithmeticCondition_17 k σ.irredInProof)
    (hc : TranscendentalTranscendentalMonic ξ υ (polynomialMvPolynomial_12 x)) (hsep : CoeffSubfieldCondition k ξ)
    (hy : aevalAeval ξ υ (derivative (polynomialMvPolynomial_12 x)) ≠ 0) (c : σ.Γ) :
    TranscendentalTranscendentalMonic (σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c) (σ.toAffinePoint_5 ξ υ (kerEqIdeal x) (chartSize_2 x) c)
        (kerEqIdeal x c) ∧ CoeffSubfieldCondition k (σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c) := by
  set u := σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c with starProjectionInProof
  set v := σ.toAffinePoint_5 ξ υ (kerEqIdeal x) (chartSize_2 x) c with gramSchmidtNormedInProof_2
  obtain ⟨hd, hp⟩ := h.aevalAevalDistinct hc c
  have hu : u * aevalAeval ξ υ (chartSize_2 x (σ.s c 0)) = aevalAeval ξ υ (chartSize_2 x (σ.s c 1)) := by
    rw [starProjectionInProof, aevalAevalIdentity_36 hy, div_mul_cancel₀ _ hd]
  have hvImpl : v * aevalAeval ξ υ (chartSize_2 x (σ.s c 0)) = aevalAeval ξ υ (chartSize_2 x (σ.s c 2)) := by
    rw [gramSchmidtNormedInProof_2, aevalAevalIdentity_37 hy, div_mul_cancel₀ _ hd]
  obtain ⟨h0, -, -, κ, hκ, hN⟩ := h.aevalAevalEqIsUnit hc.aeval_eq_zero hu hvImpl hd.isUnit hp.isUnit
  obtain ⟨κ', hκ', hT⟩ := aevalAevalIdentity_20 (G := kerEqIdeal x) (N := chartSize_2 x) hc.aeval_eq_zero hu hvImpl
    hd.isUnit hp.isUnit
  have hW : aevalAeval ξ υ (σ.arithmeticGtChartSize (kerEqIdeal x) (chartSize_2 x) c) ≠ 0 := by
    intro hw
    have hValueNonneg_22 : κ' = 0 := by
      rw [hw, zero_mul, mul_zero] at hκ'
      exact (mul_eq_zero.1 hκ').resolve_right (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hp))
    refine hd ?_
    rw [hT _ _ _ (coeffCondition_12 x c _) (h.transition c (σ.s c 0)), hValueNonneg_22,
      zero_pow (σ.valuePos_27 _).ne', mul_zero]
  set δ := derivationRatFunc k ξ
  have h1 := aevalAevalIdentity_3 δ hc.aeval_eq_zero (chartSize_2 x (σ.s c 1))
  have h0Impl := aevalAevalIdentity_3 δ hc.aeval_eq_zero (chartSize_2 x (σ.s c 0))
  rw [oneIdentity_3 hsep, mul_one] at h1 h0Impl
  have hl := congrArg δ hu
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hl
  have hIsUnitEqBy : aevalAeval ξ υ (σ.arithmeticGtChartSize (kerEqIdeal x) (chartSize_2 x) c) =
      aevalAeval ξ υ (derivative (polynomialMvPolynomial_12 x)) * (aevalAeval ξ υ (chartSize_2 x (σ.s c 0)) ^ 2 * δ u) := by
    simp only [arithmeticGtChartSize, arithmeticGt, map_sub, map_mul]
    rw [h1, h0Impl]
    linear_combination (aevalAeval ξ υ (chartSize_2 x (σ.s c 0)) * aevalAeval ξ υ (derivative (polynomialMvPolynomial_12 x))) *
      hl.symm + (aevalAeval ξ υ (derivative (polynomialMvPolynomial_12 x)) * δ (aevalAeval ξ υ (chartSize_2 x (σ.s c 0)))) * hu
  have hδ : δ u ≠ 0 := fun h' => hW (by rw [hIsUnitEqBy, h', mul_zero, mul_zero])
  have hsuImpl : CoeffSubfieldCondition k u := (iffMulIdentityOneIdentity hsep).2 hδ
  have infinitePlaceInProof_41 : ∀ j : Fin 3, aevalAeval ξ υ (chartSize_2 x (σ.s σ.chartSize j)) /
      aevalAeval ξ υ (chartSize_2 x (σ.s σ.chartSize 0)) ∈ adjoin k {u, v} := by
    intro j
    rw [hN, hN, σ.hEqInProof_3, σ.hEqInProof_3, mul_div_mul_right _ _ (pow_ne_zero _ hκ.ne_zero)]
    exact div_mem (aevalAevalMemAdjoin u v _) (aevalAevalMemAdjoin u v _)
  have hd0Impl := (h.aevalAevalDistinct hc σ.chartSize).1
  have hξ : ξ = aevalAeval ξ υ (chartSize_2 x (σ.s σ.chartSize 1)) /
      aevalAeval ξ υ (chartSize_2 x (σ.s σ.chartSize 0)) := by
    have := hc.mvPolynomialIffPowerSeries.2 h.hChartSizeDivisibility
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ hd0Impl]
  have hArithmeticIdentity : υ = aevalAeval ξ υ (chartSize_2 x (σ.s σ.chartSize 2)) /
      aevalAeval ξ υ (chartSize_2 x (σ.s σ.chartSize 0)) := by
    have := hc.mvPolynomialIffPowerSeries.2 h.famMatrix_2
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ hd0Impl]
  have htop : adjoin k {u, v} = ⊤ := by
    refine top_le_iff.1 (hc.intermediateFieldEqTop ▸ adjoin_le_iff.2
      (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩))
    · exact (congrArg (· ∈ adjoin k {u, v}) hξ).mpr (infinitePlaceInProof_41 1)
    · exact (congrArg (· ∈ adjoin k {u, v}) hArithmeticIdentity).mpr (infinitePlaceInProof_41 2)
  exact ⟨aevalAdjoinSimple_2 hsuImpl.1 (monicInProof x c) h0 htop
    (irreducibleAlgebraMap_4 (monicInProof x c) (h.irreducible hk c)), hsuImpl⟩

theorem Core.chartMonic (h : Core x) (hk : ArithmeticCondition_17 k σ.irredInProof) (hc : TranscendentalTranscendentalMonic ξ υ (polynomialMvPolynomial_12 x)) :
    σ.MonicMonicNatDegreeEqEtaData ξ υ (kerEqIdeal x) (chartSize_2 x) := by
  have hn : (finrank k⟮ξ⟯ K : k) ≠ 0 := by
    rw [← hc.natDegree_eq, natDegreeIdentity_5]
    exact hk _ (by have := twoLeUnfoldLe σ; omega) le_rfl
  have hsep : CoeffSubfieldCondition k ξ := finrankPosOfNeZero hc.transcendental hc.intermediateFieldEqTop hn
  have hy := hc.aevalAevalIff.2 hsep
  have hd0Impl := (h.aevalAevalDistinct hc σ.chartSize).1
  refine ⟨monicInProof x, natDegreeIdentity_5 x, coeffCondition_13 x, fun c => ?_,
    fun c => (h.aevalAevalDivMulCancel hk hc hsep hy c).1, fun c => (h.aevalAevalDivMulCancel hk hc hsep hy c).2, ?_, ?_⟩
  · rw [aevalAevalIdentity_33]
    exact div_ne_zero (h.aevalAevalDistinct hc c).1 (pow_ne_zero _ hy)
  · have := hc.mvPolynomialIffPowerSeries.2 h.hChartSizeDivisibility
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [aevalAevalIdentity_36 hy, this, mul_div_cancel_right₀ _ hd0Impl]
  · have := hc.mvPolynomialIffPowerSeries.2 h.famMatrix_2
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [aevalAevalIdentity_37 hy, this, mul_div_cancel_right₀ _ hd0Impl]

end DepTauCardDepData

end Arithmetic.CurveReduction
