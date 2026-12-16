module
public import P.SmallPlaneModels.BranchClasses.AevalAevalEqIsUnit
public import P.SmallPlaneModels.BranchClasses.InjectiveInjectiveMvPolynomialEta
public import P.SmallPlaneModels.ChartEquations.DegreeEqNatDegree
public import P.SmallPlaneModels.ChartEquations.ValuationIdentityEqZero

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K] {σ : DepTauCardDepData} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.mvPowerSeries_2 → k[X][Y]}

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem powIdentity_1056 (d : ℕ) (q : k[X][Y]) (a b c t : K) (ht : t ≠ 0) :
    rangeNatDegree_3 d q (a / t) (b / t) (c / t) = rangeNatDegree_3 d q a b c / t ^ d := by
  simp only [rangeNatDegree_3, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  have e : t ^ d = t ^ i * t ^ j * t ^ (d - i - j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have := Finset.mem_range.1 hj
    have := Finset.mem_range.1 hi
    omega
  rw [e, div_pow, div_pow, div_pow]
  field_simp

namespace DepTauCardDepData

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem GenIndexLocRedData.chartMonic (h : σ.GenIndexLocRedData ξ υ G N) : σ.MonicMonicNatDegreeEqEtaData ξ υ G N := by
  refine ⟨fun c => (h.chartImpl c).finsuppEqAdd.monic, h.natDegree_eq, fun c => ?_, fun c => (h.chartImpl c).lamNeZero.1,
    fun c => (h.chartImpl c).finsuppEqAdd, fun c => (h.chartImpl c).mvPolynomialInProof_17, h.hChartSizeIdentity, h.hChartSizeIdentity_2⟩
  have := (h.chartImpl c).coeffConditionNatDegree
  rwa [h.natDegree_eq c] at this

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem MonicMonicNatDegreeEqEtaData.aevalAevalNeZero (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) :
    TranscendentalTranscendentalMonic ξ υ (G σ.chartSize) ∧ CoeffSubfieldCondition k ξ ∧ aevalAeval ξ υ (derivative (G σ.chartSize)) ≠ 0 := by
  have hp := h.finsuppEqAdd σ.chartSize
  have hs := h.mvPolynomialInProof_17 σ.chartSize
  rw [h.hChartSizeIdentity, h.hChartSizeIdentity_2] at hp
  rw [h.hChartSizeIdentity] at hs
  exact ⟨hp, hs, hp.aevalAevalIff.2 hs⟩

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem MonicMonicNatDegreeEqEtaData.aevalAevalNeZero_6 (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (N (σ.s c 0)) ≠ 0 := by
  intro e
  apply h.ne_zero c
  simp only [chartSize_3, chartSize_4, aevalAevalDerivative, e, zero_div]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem MonicMonicNatDegreeEqEtaData.aevalAevalIdentity_2 (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    σ.chartSize_3 ξ υ G N c j / σ.chartSize_3 ξ υ G N c 0 * aevalAeval ξ υ (N (σ.s c 0)) =
      aevalAeval ξ υ (N (σ.s c j)) := by
  have h1 := h.aevalAevalNeZero.2.2
  have h2 := h.aevalAevalNeZero_6 c
  simp only [chartSize_3, chartSize_4, aevalAevalDerivative]
  field_simp

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem MonicMonicNatDegreeEqEtaData.aevalAevalIdentity_44 (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) (c : σ.Γ) :
    σ.toAffinePoint_4 ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 1)) :=
  h.aevalAevalIdentity_2 c 1

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem MonicMonicNatDegreeEqEtaData.aevalAevalIdentity_35 (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) (c : σ.Γ) :
    σ.toAffinePoint_5 ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 2)) :=
  h.aevalAevalIdentity_2 c 2

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem MonicMonicNatDegreeEqEtaData.aevalAevalIdentity_25 (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.derivativeInProof_3 G N c) = aevalAeval ξ υ (N (σ.s c 0)) ^ (σ.irredInProof - 1) *
      aevalAeval (σ.toAffinePoint_4 ξ υ G N c) (σ.toAffinePoint_5 ξ υ G N c) (derivative (G c)) :=
  aevalAevalIdentity_4 (h.aevalAevalIdentity_44 c) (h.aevalAevalIdentity_35 c) (h.coeffConditionNatDegree c).derivPowerSeries

private theorem MonicMonicNatDegreeEqEtaData.aevalAevalIdentity_41 (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.arithmeticGtChartSize G N c) = aevalAeval ξ υ (derivative (G σ.chartSize)) *
      aevalAeval ξ υ (N (σ.s c 0)) ^ 2 * derivationRatFunc k ξ (σ.toAffinePoint_4 ξ υ G N c) := by
  obtain ⟨hp, hξ, -⟩ := h.aevalAevalNeZero
  have hD : ∀ u, aevalAeval ξ υ (arithmeticGt_4 (G σ.chartSize) u) =
      aevalAeval ξ υ (derivative (G σ.chartSize)) * derivationRatFunc k ξ (aevalAeval ξ υ u) := fun u => by
    have := aevalAevalIdentity_3 (derivationRatFunc k ξ) hp.aeval_eq_zero u
    rwa [oneIdentity_3 hξ, mul_one] at this
  have ha := h.aevalAevalIdentity_44 c
  have hx := congrArg (derivationRatFunc k ξ) ha
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hx
  simp only [arithmeticGtChartSize, arithmeticGt, map_sub, map_mul, hD]
  linear_combination (-(aevalAeval ξ υ (derivative (G σ.chartSize)) * aevalAeval ξ υ (N (σ.s c 0)))) * hx +
    (aevalAeval ξ υ (derivative (G σ.chartSize)) * derivationRatFunc k ξ (aevalAeval ξ υ (N (σ.s c 0)))) * ha

private theorem addIdentity_1236 (σ : DepTauCardDepData) : σ.irredInProof = (σ.irredInProof - 1) + 1 := by
  have := σ.two_le
  unfold irredInProof
  omega

theorem MonicMonicNatDegreeEqEtaData.iffAevalAevalDerivative (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) (c : σ.Γ) {w : ℕ} (u : k[X][Y]) {u' : k[X][Y]}
    (hu' : CoeffCondition_5 (w * σ.irredInProof ^ 2) u') :
    σ.ModelDerivationCondition G N c w u u' ↔ σ.chartSize_4 ξ υ G w u = σ.etaInProof ξ υ G N c w u' := by
  obtain ⟨hp, -, hy0⟩ := h.aevalAevalNeZero
  have hd := h.aevalAevalNeZero_6 c
  have hgy : aevalAeval (σ.toAffinePoint_4 ξ υ G N c) (σ.toAffinePoint_5 ξ υ G N c) (derivative (G c)) ≠ 0 :=
    (h.finsuppEqAdd c).aevalAevalIff.2 (h.mvPolynomialInProof_17 c)
  rw [ModelDerivationCondition, ← hp.mvPolynomialIffPowerSeries, map_sub, sub_eq_zero]
  simp only [map_mul, map_pow, h.aevalAevalIdentity_25 c, h.aevalAevalIdentity_41 c,
    aevalAevalIdentity_4 (h.aevalAevalIdentity_44 c) (h.aevalAevalIdentity_35 c) hu', chartSize_4, etaInProof, aevalAevalDerivative]
  obtain ⟨m, hm⟩ : ∃ m, σ.irredInProof = m + 1 := ⟨_, σ.addIdentity_1236⟩
  rw [hm, Nat.add_sub_cancel, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ hy0) (pow_ne_zero _ hgy)]
  refine Iff.trans ?_ (mul_right_inj' (pow_ne_zero (w * ((m + 1) ^ 2 + 2)) hd))
  constructor <;> intro H <;> linear_combination H

theorem MonicMonicNatDegreeEqEtaData.onePowMulOneEq (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) (w : ℕ) (u : k[X][Y]) :
    σ.etaInProof ξ υ G N σ.chartSize w u = σ.chartSize_4 ξ υ G w u := by
  rw [etaInProof, h.hChartSizeIdentity, h.hChartSizeIdentity_2, oneIdentity_3 h.aevalAevalNeZero.2.1, one_pow, mul_one]

theorem MonicMonicNatDegreeEqEtaData.aevalAevalIdentity_11 (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) {c : σ.Γ} {P : valuationSubringInProof k K}
    (hP : σ.EtaCondition ξ υ G N c P) (w : ℕ) (u : k[X][Y]) :
    P.1 (σ.etaInProof ξ υ G N c w u) =
      P.1 (aevalAeval (σ.toAffinePoint_4 ξ υ G N c) (σ.toAffinePoint_5 ξ υ G N c) u) * WithZero.exp (((w : ℤ) • supportValuationSubring k ξ) P) := by
  obtain ⟨-, hξ, -⟩ := h.aevalAevalNeZero
  have hxc := h.mvPolynomialInProof_17 c
  have hD : derivationRatFunc k ξ (σ.toAffinePoint_4 ξ υ G N c) ≠ 0 := (iffMulIdentityOneIdentity hξ).1 hxc
  have h0 : valuationIdentity_12 k (σ.toAffinePoint_4 ξ υ G N c) P = 0 :=
    MvPolynomialSubtypeCondition.valuationIdentityEqZero_3 hP (h.monic c) (h.finsuppEqAdd c).aeval_eq_zero (h.finsuppEqAdd c).intermediateFieldEqTop
  have hdivImpl := congrArg (fun D : Dv k K => D P) (addIdentity_43 hξ hxc)
  simp only [Finsupp.add_apply, valuationIdentityIdentity_3, supportValuationSubringEq hxc, h0] at hdivImpl
  have hvImpl : P.1 (derivationRatFunc k ξ (σ.toAffinePoint_4 ξ υ G N c)) = WithZero.exp (supportValuationSubring k ξ P) := by
    rw [valuationSubringInProof.subtypeIdentity P hD]
    congr 1
    omega
  obtain ⟨-, hP2⟩ := id hP
  rw [etaInProof, aevalAevalDerivative, map_mul, map_div₀, map_pow, map_pow, hP2, one_pow, div_one, hvImpl,
    Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem MonicMonicNatDegreeEqEtaData.keyWithZeroMem (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N)
    (hcov : ∀ P : valuationSubringInProof k K, σ.EtaCondition ξ υ G N (σ.base 0) P ∨ σ.EtaCondition ξ υ G N (σ.base 1) P) {w : ℕ}
    {u u' : k[X][Y]} (hu : σ.chartSize_4 ξ υ G w u = σ.etaInProof ξ υ G N (σ.base 1) w u') :
    σ.chartSize_4 ξ υ G w u ∈ submoduleInProof_62 k ξ w := by
  rw [submoduleInProof_62, withZeroIff]
  intro P
  have key : ∀ c, σ.EtaCondition ξ υ G N c P → ∀ v,
      P.1 (σ.etaInProof ξ υ G N c w v) ≤ WithZero.exp (((w : ℤ) • supportValuationSubring k ξ) P) := by
    intro c hc v
    rw [h.aevalAevalIdentity_11 hc]
    obtain ⟨hx1, -⟩ := id hc
    have hy1 := oneBound_18 P (h.monic c) (h.finsuppEqAdd c).aeval_eq_zero hx1
    exact mul_le_of_le_one_left' (aevalAevalLeOne P hx1 hy1 v)
  rcases hcov P with hc | hc
  · rw [← h.onePowMulOneEq]
    exact key _ hc u
  · rw [hu]
    exact key _ hc u'

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem MonicMonicNatDegreeEqEtaData.mulIdentity_175 (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) (c : σ.Γ) :
    σ.chartSize_4 ξ υ G (4 * σ.irredInProof) (N (σ.s c 0) * σ.derivativeInProof_3 G N c) =
      natDegreeAevalAeval (σ.chartSize_3 ξ υ G N c) (G c) := by
  have hy0 := h.aevalAevalNeZero.2.2
  rw [natDegreeAevalAeval, h.natDegree_eq c, chartSize_4, aevalAevalDerivative, map_mul, h.aevalAevalIdentity_25 c]
  simp only [chartSize_3, chartSize_4, aevalAevalDerivative]
  obtain ⟨m, hm⟩ : ∃ m, σ.irredInProof = m + 1 := ⟨_, σ.addIdentity_1236⟩
  rw [hm, Nat.add_sub_cancel, div_pow, ← pow_mul]
  ring

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem MonicMonicNatDegreeEqEtaData.mulIdentity_507 (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) (c : σ.Γ) (d : ℕ) (q : k[X][Y]) :
    σ.chartSize_4 ξ υ G (4 * d) (σ.irredInProof_2 N c d q) =
      rangeNatDegree_3 d q (σ.chartSize_3 ξ υ G N c 0) (σ.chartSize_3 ξ υ G N c 1) (σ.chartSize_3 ξ υ G N c 2) := by
  have hy0 := h.aevalAevalNeZero.2.2
  simp only [chartSize_3, chartSize_4, aevalAevalDerivative, irredInProof_2, mapSumMapMulEq]
  rw [powIdentity_1056 _ _ _ _ _ _ (pow_ne_zero _ hy0), ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem chartSizeIdentity_4 {N' : σ.mvPowerSeries_2 → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j)) :
    σ.chartSize_3 ξ υ G N' = σ.chartSize_3 ξ υ G N := by
  funext c j
  simp only [chartSize_3, hN]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem GenIndexLocRedData.congr (h : σ.GenIndexLocRedData ξ υ G N) {N' : σ.mvPowerSeries_2 → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j))
    (hmem : ∀ s, σ.chartSize_5 ξ υ G N' s ∈ submoduleInProof_62 k ξ (σ.wt s)) : σ.GenIndexLocRedData ξ υ G N' := by
  have e : σ.chartSize_3 ξ υ G N' = σ.chartSize_3 ξ υ G N := chartSizeIdentity_4 hN
  refine ⟨h.genusIdentity, h.natDegree_eq, fun c => ?_, ?_, ?_, hmem, fun P => ?_, h.formallyUnramifiedLocalization⟩
  · rw [e]
    exact h.chartImpl c
  · simp only [toAffinePoint_4, e]
    exact h.hChartSizeIdentity
  · simp only [toAffinePoint_5, e]
    exact h.hChartSizeIdentity_2
  · simp only [EtaCondition, toAffinePoint_4, toAffinePoint_5, e]
    exact h.cover P

end DepTauCardDepData

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem addEqMul_20 (x y : K) (G : k[X][Y]) (n w w' : ℕ) (u u' : k[X][Y]) :
    aevalAevalDerivative x y G n (w + w') (u * u') = aevalAevalDerivative x y G n w u * aevalAevalDerivative x y G n w' u' := by
  rw [aevalAevalDerivative, aevalAevalDerivative, aevalAevalDerivative, map_mul, add_mul, pow_add, mul_div_mul_comm]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem powIdentity_114 (x y : K) (G : k[X][Y]) (n w m : ℕ) (u : k[X][Y]) :
    aevalAevalDerivative x y G n (m * w) (u ^ m) = aevalAevalDerivative x y G n w u ^ m := by
  rw [aevalAevalDerivative, aevalAevalDerivative, map_pow, div_pow, ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem sumIdentity_87 {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (t : α → k)
    (u : α → k[X][Y]) : aevalAevalDerivative x y G n w (∑ a ∈ s, t a • u a) = ∑ a ∈ s, t a • aevalAevalDerivative x y G n w (u a) := by
  simp only [aevalAevalDerivative, map_sum, map_smul, Finset.sum_div, smul_div_assoc]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem TranscendentalTranscendentalMonic.subIff_23 {x y : K} {G : k[X][Y]} (h : TranscendentalTranscendentalMonic x y G) (hx : CoeffSubfieldCondition k x)
    (n w : ℕ) (u u' : k[X][Y]) : aevalAevalDerivative x y G n w u = aevalAevalDerivative x y G n w u' ↔ G ∣ u - u' := by
  have hy := h.aevalAevalIff.2 hx
  rw [aevalAevalDerivative, aevalAevalDerivative, div_left_inj' (pow_ne_zero _ hy), ← sub_eq_zero, ← map_sub, h.mvPolynomialIffPowerSeries]

end Arithmetic.CurveReduction
