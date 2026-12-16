module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationEqOne

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K] {σ : DepTauCardDepData} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.mvPowerSeries_2 → k[X][Y]}

private theorem mapMulSubtypeIdentity {A : Dv k K} {s f : K} {P : valuationSubringInProof k K} (h : WithZeroExpCondition A s P) (hf : f ≠ 0) :
    WithZeroExpCondition (A - natDegreeBound k f) (s * f) P := by
  rw [WithZeroExpCondition, map_mul, h, P.subtypeIdentity hf, ← WithZero.exp_add, Finsupp.sub_apply, valuationIdentityIdentity_3, sub_eq_add_neg]

theorem CoeffConditionNatDegreeMvData.zXCondition {A : Dv k K} {s : Fin 3 → K} {E : k[X][Y]} (h : CoeffConditionNatDegreeMvData A s E) {f : K} (hf : f ≠ 0) :
    CoeffConditionNatDegreeMvData (A - natDegreeBound k f) (fun j => s j * f) E ∧ arithmeticInProof_6 (fun j => s j * f) = arithmeticInProof_6 s ∧
      arithmeticInProof_10 (fun j => s j * f) = arithmeticInProof_10 s := by
  have hx : arithmeticInProof_6 (fun j => s j * f) = arithmeticInProof_6 s := mul_div_mul_right _ _ hf
  have hy : arithmeticInProof_10 (fun j => s j * f) = arithmeticInProof_10 s := mul_div_mul_right _ _ hf
  refine ⟨⟨⟨fun i => ?_, fun P => (h.free P).imp (mapMulSubtypeIdentity · hf) (mapMulSubtypeIdentity · hf), ?_, ?_⟩,
    ?_, h.coeffConditionNatDegree, ?_⟩, hx, hy⟩
  · rcases eq_or_ne (s i) 0 with e | e
    · simp [e]
    rw [addIff_4 (mul_ne_zero e hf), mulEqEval e hf]
    convert (addIff_4 e).1 (h.mem i) using 1
    abel
  · rw [hx]; exact h.transcendental
  · rw [hx, hy]; exact h.intermediateFieldEqTop
  · rw [hx, hy]; exact h.finsuppEqAdd
  · rw [hx]; exact h.mvPolynomialInProof_17

namespace DepTauCardDepData

theorem mvPolynomialHaEq (hg : genusImpl k K = σ.g) {x₀ : K} (hx₀ : CoeffSubfieldCondition k x₀) {s : σ.Γ → Fin 3 → K}
    (hs : ∀ c, CoeffConditionNatDegreeMvData (((4 : ℕ) : ℤ) • supportValuationSubring k x₀) (s c) (G c)) (hξ : ξ = arithmeticInProof_6 (s σ.chartSize))
    (hArithmeticIdentity : υ = arithmeticInProof_10 (s σ.chartSize)) {a : k} (ha : a ≠ 0)
    (hN : ∀ c j, σ.chartSize_3 ξ υ G N c j = a • (s c j * derivationRatFunc k ξ x₀ ^ 4))
    (hmem : ∀ t, σ.chartSize_5 ξ υ G N t ∈ submoduleInProof_62 k ξ (σ.wt t))
    (hcov : ∀ P : valuationSubringInProof k K, MvPolynomialSubtypeCondition (arithmeticInProof_6 (s (σ.base 0))) (arithmeticInProof_10 (s (σ.base 0))) (G (σ.base 0)) P ∨
      MvPolynomialSubtypeCondition (arithmeticInProof_6 (s (σ.base 1))) (arithmeticInProof_10 (s (σ.base 1))) (G (σ.base 1)) P)
    (hAevalGtElim_2 : ∀ P : valuationSubringInProof k K, P.valuationIdentity (s σ.chartSize 0) + (((4 : ℕ) : ℤ) • supportValuationSubring k x₀) P ≤ 1) :
    σ.GenIndexLocRedData ξ υ G N ∧ (∀ c, σ.toAffinePoint_4 ξ υ G N c = arithmeticInProof_6 (s c)) ∧ ∀ c, σ.toAffinePoint_5 ξ υ G N c = arithmeticInProof_10 (s c) := by
  have hsep : CoeffSubfieldCondition k ξ := hξ ▸ (hs σ.chartSize).mvPolynomialInProof_17
  have hD : derivationRatFunc k ξ x₀ ≠ 0 := (iffMulIdentityOneIdentity hsep).1 hx₀
  have ha' : algebraMap k K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hf : algebraMap k K a * derivationRatFunc k ξ x₀ ^ 4 ≠ 0 := mul_ne_zero ha' (pow_ne_zero _ hD)
  have hsecImpl : ∀ c, σ.chartSize_3 ξ υ G N c = fun j => s c j * (algebraMap k K a * derivationRatFunc k ξ x₀ ^ 4) :=
    fun c => funext fun j => by rw [hN, Algebra.smul_def]; ring
  have hRangeNotMem : ((4 : ℕ) : ℤ) • supportValuationSubring k x₀ - natDegreeBound k (algebraMap k K a * derivationRatFunc k ξ x₀ ^ 4) =
      ((4 : ℕ) : ℤ) • supportValuationSubring k ξ := by
    rw [mulEqEval ha' (pow_ne_zero _ hD), rangeIff_8.2 ⟨a, rfl⟩, zero_add, ← zpow_natCast, powIdentity_28,
      addIdentity_43 hsep hx₀, smul_add, add_sub_cancel_right]
  have hc : ∀ c, CoeffConditionNatDegreeMvData (((4 : ℕ) : ℤ) • supportValuationSubring k ξ) (σ.chartSize_3 ξ υ G N c) (G c) ∧
      arithmeticInProof_6 (σ.chartSize_3 ξ υ G N c) = arithmeticInProof_6 (s c) ∧ arithmeticInProof_10 (σ.chartSize_3 ξ υ G N c) = arithmeticInProof_10 (s c) := by
    intro c
    rw [hsecImpl c, ← hRangeNotMem]
    exact (hs c).zXCondition hf
  have hcx : ∀ c, σ.toAffinePoint_4 ξ υ G N c = arithmeticInProof_6 (s c) := fun c => (hc c).2.1
  have hcyImpl : ∀ c, σ.toAffinePoint_5 ξ υ G N c = arithmeticInProof_10 (s c) := fun c => (hc c).2.2
  have hdegImpl : ∀ c, (G c).natDegree = σ.irredInProof := fun c => by
    have e := (hc c).1.natDegreeEqDegree
    rw [map_zsmul, (degreeEqGenus hsep).1, hg, smul_eq_mul] at e
    simp only [irredInProof]
    push_cast at e
    omega
  have hunImpl : ∀ P : valuationSubringInProof k K, -1 ≤ P.valuationIdentity ξ := fun P => by
    have e := congrArg (· P) (hs σ.chartSize).zeroAddEq
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.add_apply,
      valuationIdentityIdentity_3, ← hξ] at e
    have := hAevalGtElim_2 P
    omega
  refine ⟨⟨hg, hdegImpl, fun c => (hc c).1, (hcx _).trans hξ.symm, (hcyImpl _).trans hArithmeticIdentity.symm, hmem, fun P => ?_, hunImpl⟩,
    hcx, hcyImpl⟩
  simpa only [EtaCondition, hcx, hcyImpl] using hcov P

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem GenIndexLocRedData.chartMonic_3 (h : σ.GenIndexLocRedData ξ υ G N) : TranscendentalTranscendentalMonic ξ υ (G σ.chartSize) :=
  h.chartMonic.aevalAevalNeZero.1

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem GenIndexLocRedData.chartMonic_2 (h : σ.GenIndexLocRedData ξ υ G N) : CoeffSubfieldCondition k ξ :=
  h.chartMonic.aevalAevalNeZero.2.1

theorem GenIndexLocRedData.zeroAddEq (h : σ.GenIndexLocRedData ξ υ G N) (c : σ.Γ) :
    (natDegreeBound k (σ.toAffinePoint_4 ξ υ G N c))⁻ = natDegreeBound k (σ.chartSize_3 ξ υ G N c 0) + ((4 : ℕ) : ℤ) • supportValuationSubring k ξ :=
  (h.chartImpl c).toCommGroupTopologicalSpaceOpenData.zeroAddEq

theorem GenIndexLocRedData.mulIff_61 (h : σ.GenIndexLocRedData ξ υ G N) (c : σ.Γ) (P : valuationSubringInProof k K) :
    σ.EtaCondition ξ υ G N c P ↔ WithZeroExpCondition (((4 * σ.irredInProof : ℕ) : ℤ) • supportValuationSubring k ξ)
      (σ.chartSize_4 ξ υ G (4 * σ.irredInProof) (N (σ.s c 0) * σ.derivativeInProof_3 G N c)) P := by
  have e : ((4 * σ.irredInProof : ℕ) : ℤ) • supportValuationSubring k ξ = ((G c).natDegree : ℤ) • (((4 : ℕ) : ℤ) • supportValuationSubring k ξ) := by
    rw [h.natDegree_eq c, smul_smul]
    congr 1
    push_cast
    ring
  rw [h.chartMonic.mulIdentity_175 c, e, (h.chartImpl c).natDegreeIff]

theorem Core.valueChartMonic {x : σ.EqnNumUnitIrredCases → k} (h : Core x) (hA : σ.GenIndexLocRedData ξ υ (kerEqIdeal x) (chartSize_2 x)) :
    DepConstantFamilyCondition x ξ υ :=
  { hA with value := h.chartSizeIdentity hA.chartMonic }

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem DepConstantFamilyCondition.aevalAevalIdentity_7 {x : σ.EqnNumUnitIrredCases → k} (h : DepConstantFamilyCondition x ξ υ) (c : σ.Γ) (t : σ.mvPowerSeries_2) :
    σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) t *
        aevalAeval (σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c) (σ.toAffinePoint_5 ξ υ (kerEqIdeal x) (chartSize_2 x) c)
          (derivative (kerEqIdeal x c)) ^ (σ.wt t * σ.irredInProof) =
      aevalAeval (σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c) (σ.toAffinePoint_5 ξ υ (kerEqIdeal x) (chartSize_2 x) c)
        (polynomialMvPolynomial_4 x c t) * derivationRatFunc k ξ (σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c) ^ σ.wt t := by
  have hG : aevalAeval (σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c) (σ.toAffinePoint_5 ξ υ (kerEqIdeal x) (chartSize_2 x) c)
      (derivative (kerEqIdeal x c)) ≠ 0 :=
    (h.chartImpl c).finsuppEqAdd.aevalAevalIff.2 (h.chartImpl c).mvPolynomialInProof_17
  rw [h.value c t, etaInProof, aevalAevalDerivative, div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero _ hG)]

end DepTauCardDepData

end Arithmetic.CurveReduction
