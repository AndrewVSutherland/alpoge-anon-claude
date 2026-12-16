module
public import P.SmallPlaneModels.ChartEquations.Congr
public import P.SmallPlaneModels.ChartEquations.ResultantDerivativeNeMonic

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K] {σ : DepTauCardDepData} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.mvPowerSeries_2 → k[X][Y]}

section Helpers

variable {x y : K} {H : k[X][Y]} {n : ℕ}

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem aevalAevalMapSubEq (hH : aevalAeval x y H = 0) {w : ℕ} {u v : k[X][Y]} (h : H ∣ u - v) :
    aevalAevalDerivative x y H n w u = aevalAevalDerivative x y H n w v := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg (aevalAeval x y) hc
  rw [map_sub, map_mul, hH, zero_mul, sub_eq_zero] at e
  rw [aevalAevalDerivative, aevalAevalDerivative, e]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem aevalAevalIdentity_47 (u : k[X][Y]) : aevalAevalDerivative x y H n 0 u = aevalAeval x y u := by
  simp [aevalAevalDerivative]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem addIdentity_1008 (w : ℕ) (u v : k[X][Y]) :
    aevalAevalDerivative x y H n w (u + v) = aevalAevalDerivative x y H n w u + aevalAevalDerivative x y H n w v := by
  simp [aevalAevalDerivative, add_div]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem sumIdentity_323 {α : Type} (s : Finset α) (w : ℕ) (u : α → k[X][Y]) :
    aevalAevalDerivative x y H n w (∑ a ∈ s, u a) = ∑ a ∈ s, aevalAevalDerivative x y H n w (u a) := by
  simp [aevalAevalDerivative, map_sum, Finset.sum_div]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem orderIdentity_3 (P : valuationSubringInProof k K) (f : K) (m : ℕ) : P.valuationIdentity (f ^ m) = m * P.valuationIdentity f := by
  rw [← zpow_natCast, P.valuationIdentityIdentity]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem valuationIdentityBound_11 {P : valuationSubringInProof k K} {D : Dv k K} {f : K} (hf : f ≠ 0) (h : f ∈ pImpl D) :
    -D P ≤ P.valuationIdentity f := by
  have h' : P.1 f ≤ WithZero.exp (D P) := h P
  rw [P.subtypeIdentity hf, WithZero.exp_le_exp] at h'
  omega

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem valuationIdentityIff_16 {P : valuationSubringInProof k K} {D : Dv k K} {f : K} (hf : f ≠ 0) :
    WithZeroExpCondition D f P ↔ P.valuationIdentity f = -D P := by
  rw [WithZeroExpCondition, P.subtypeIdentity hf]
  constructor
  · intro h
    have := WithZero.exp_injective h
    omega
  · intro h
    rw [h, neg_neg]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem fNeZero_7 {P : valuationSubringInProof k K} {D : Dv k K} {f : K} (h : WithZeroExpCondition D f P) : f ≠ 0 := by
  rintro rfl
  rw [WithZeroExpCondition, map_zero] at h
  exact WithZero.exp_ne_zero h.symm

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem eqOrNeMapZeroLt {P : valuationSubringInProof k K} {a b : K} (hb : b ≠ 0) (h : a ≠ 0 → P.valuationIdentity b < P.valuationIdentity a) : P.1 a < P.1 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_lt_iff.2 ((_root_.map_ne_zero _).2 hb)
  · rw [P.subtypeIdentity ha, P.subtypeIdentity hb, WithZero.exp_lt_exp]
    have := h ha
    omega

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem valuationLeOne_5 (P : valuationSubringInProof k K) {x : K} (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact (P.vAddIffValuation _).1 (by rw [P.algebraMapEqZero])
  | add p q hp hq => rw [map_add]; exact P.1.map_add_le hp hq
  | monomial j a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, map_mul]
    exact mul_le_one' h hx

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem algebraMapLeOne_12 (P : valuationSubringInProof k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 :=
  (P.vAddIffValuation _).1 (by rw [P.algebraMapEqZero])

end Helpers

theorem DPosEtaTopIrredData.EvalDerivationPolynomialCondition.coreBranch {β : DPosEtaTopIrredData σ} {π : k[X]} {a : Fin β.r → k}
    (h : β.EvalDerivationPolynomialCondition (G σ.chartSize) N π a) (hA : σ.GenIndexLocRedData ξ υ G N) (hd : π.natDegree = β.d)
    (ha : Function.Injective a) : β.InjectiveInjectiveMvPolynomialEta ξ (σ.chartSize_5 ξ υ G N) π a := by
  obtain ⟨onePoint_33, hsep, hΔ⟩ := hA.chartMonic.aevalAevalNeZero
  have hG0Impl : aevalAeval ξ υ (G σ.chartSize) = 0 := onePoint_33.aeval_eq_zero
  have hValueNeZero : 0 < π.natDegree := hd ▸ β.d_pos
  set n := σ.irredInProof
  set t := aeval ξ π with ht
  set f := σ.chartSize_5 ξ υ G N
  set s0 := σ.s σ.chartSize 0
  set τ : Fin β.r → K := fun i => t - algebraMap k K (a i) with hτ
  have hTranscendentalIdentity_7 : Transcendental k t := (transcendentalEqNatDegree hsep.1 hValueNeZero).1
  have inlInProof_57 : ∀ i, τ i ≠ 0 := fun i e => hTranscendentalIdentity_7 (by
    rw [hτ, sub_eq_zero] at e
    rw [e]
    exact isAlgebraic_algebraMap _)
  have hsecImpl : ∀ s, f s = aevalAevalDerivative ξ υ (G σ.chartSize) n (σ.wt s) (N s) := fun s => rfl
  have hValueNonneg_64 : σ.wt s0 = 4 := σ.hEqInProof_3 _ _
  have hcs0 : σ.chartSize_3 ξ υ G N σ.chartSize 0 = f s0 := by
    rw [hsecImpl, hValueNonneg_64]
    rfl
  have hChartMonicDistinct : f s0 ≠ 0 := hcs0 ▸ hA.chartMonic.ne_zero σ.chartSize
  have e1 : (∏ i, τ i) * f s0 ^ β.m = f β.eta * aeval ξ (derivative π) := by
    have e := aevalAevalMapSubEq (n := n) (w := 4 * β.m) hG0Impl h.eta
    have L : aevalAevalDerivative ξ υ (G σ.chartSize) n (4 * β.m)
        ((∏ i, C (π - C (a i))) * N s0 ^ β.m) = (∏ i, τ i) * f s0 ^ β.m := by
      rw [show 4 * β.m = 0 + β.m * 4 by ring, addEqMul_20, powIdentity_114, aevalAevalIdentity_47, map_prod, hsecImpl,
        hValueNonneg_64]
      simp [hτ, ht]
    have R : aevalAevalDerivative ξ υ (G σ.chartSize) n (4 * β.m)
        (N β.eta * (C (derivative π) * derivative (G σ.chartSize) ^ σ.irredInProof)) =
        f β.eta * aeval ξ (derivative π) := by
      rw [← β.hEtaEqMul, addEqMul_20, hsecImpl]
      congr 1
      rw [aevalAevalDerivative, map_mul, map_pow, aevalAeval_C, one_mul, mul_div_assoc, div_self (pow_ne_zero _ hΔ),
        mul_one]
    rw [← L, ← R]
    exact e
  have e2 : ∀ i e, τ i * f (β.bot i e) = f (β.top i e) * f β.eta ^ (e.val + 1) := by
    intro i e
    have e' := aevalAevalMapSubEq (n := n) (w := σ.wt (β.bot i e)) hG0Impl (h.factor i e)
    have L : aevalAevalDerivative ξ υ (G σ.chartSize) n (σ.wt (β.bot i e)) (C (π - C (a i)) * N (β.bot i e)) =
        τ i * f (β.bot i e) := by
      rw [← zero_add (σ.wt (β.bot i e)), addEqMul_20, aevalAevalIdentity_47]
      simp [hτ, ht, hsecImpl]
    have R : aevalAevalDerivative ξ υ (G σ.chartSize) n (σ.wt (β.bot i e)) (N (β.top i e) * N β.eta ^ (e.val + 1)) =
        f (β.top i e) * f β.eta ^ (e.val + 1) := by
      rw [β.yEqZero_2, addEqMul_20, powIdentity_114]
    rw [← L, ← R]
    exact e'
  have e3Impl : ∀ i, f s0 ^ β.M = τ i * f (β.finiteIndexInProof_3 i) +
      ∑ e, f (β.irredInProof_4 i e) * (f (β.top i e) * f (β.bot i e)) := by
    intro i
    have e' := aevalAevalMapSubEq (n := n) (w := 4 * β.M) hG0Impl (h.normIdentity_2 i)
    have L : aevalAevalDerivative ξ υ (G σ.chartSize) n (4 * β.M) (N s0 ^ β.M) = f s0 ^ β.M := by
      rw [show 4 * β.M = β.M * 4 by ring, powIdentity_114, hsecImpl, hValueNonneg_64]
    have R : aevalAevalDerivative ξ υ (G σ.chartSize) n (4 * β.M) (C (π - C (a i)) * N (β.finiteIndexInProof_3 i) +
        ∑ e, N (β.irredInProof_4 i e) * (N (β.top i e) * N (β.bot i e))) =
        τ i * f (β.finiteIndexInProof_3 i) + ∑ e, f (β.irredInProof_4 i e) * (f (β.top i e) * f (β.bot i e)) := by
      rw [addIdentity_1008, sumIdentity_323]
      congr 1
      · rw [← β.hFiniteIndexEqMul i, ← zero_add (σ.wt (β.finiteIndexInProof_3 i)), addEqMul_20, aevalAevalIdentity_47]
        simp [hτ, ht, hsecImpl]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [← β.hTopEqMul i e, ← mul_assoc, addEqMul_20, addEqMul_20, mul_assoc]
    rw [← L, ← R]
    exact e'
  have hGenNeMulNeZero : (∏ i, τ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => inlInProof_57 i
  have hProdNeMulNeZero_2 : (∏ i, τ i) * f s0 ^ β.m ≠ 0 := mul_ne_zero hGenNeMulNeZero (pow_ne_zero _ hChartMonicDistinct)
  rw [e1] at hProdNeMulNeZero_2
  have hEtaNeLeftNeZeroOfMul : f β.eta ≠ 0 := left_ne_zero_of_mul hProdNeMulNeZero_2
  have hAevalNeRightNeZeroOfMul_3 : aeval ξ (derivative π) ≠ 0 := right_ne_zero_of_mul hProdNeMulNeZero_2
  have hdt : derivationRatFunc k ξ t = aeval ξ (derivative π) := by
    rw [ht, Derivation.map_aeval, oneIdentity_3 hsep, smul_eq_mul, mul_one]
  have htsImpl : CoeffSubfieldCondition k t := (iffMulIdentityOneIdentity hsep).2 (hdt ▸ hAevalNeRightNeZeroOfMul_3)
  have hValuationIdentityIdentity_10 : ∀ P, valuationIdentity_12 k t P = supportValuationSubring k ξ P + P.valuationIdentity (aeval ξ (derivative π)) := by
    intro P
    rw [← supportValuationSubringEq htsImpl, addIdentity_43 hsep htsImpl, Finsupp.add_apply, valuationIdentityIdentity_3, hdt]
  have hlowImpl : ∀ (P : valuationSubringInProof k K) s, f s ≠ 0 → -(σ.wt s * supportValuationSubring k ξ P) ≤ P.valuationIdentity (f s) := by
    intro P s hs
    have := valuationIdentityBound_11 (P := P) hs (hA.mem s)
    simpa [Finsupp.smul_apply, smul_eq_mul] using this
  have hord1 : ∀ P : valuationSubringInProof k K, P.valuationIdentity (∏ i, τ i) + β.m * P.valuationIdentity (f s0) =
      P.valuationIdentity (f β.eta) + P.valuationIdentity (aeval ξ (derivative π)) := by
    intro P
    have := congrArg P.valuationIdentity e1
    rwa [P.orderIdentity_2 hGenNeMulNeZero (pow_ne_zero _ hChartMonicDistinct), P.orderIdentity_2 hEtaNeLeftNeZeroOfMul hAevalNeRightNeZeroOfMul_3, orderIdentity_3] at this
  have hValuationIdentityEqMul_3 : ∀ P : valuationSubringInProof k K, P.1 ξ ≤ 1 → P.valuationIdentity (f s0) = -(4 * supportValuationSubring k ξ P) := by
    intro P hP
    have hc := ((hA.chartImpl σ.chartSize).toCommGroupTopologicalSpaceOpenData.iffMaxIdentityFinsupp P).1
      (by rw [← DepTauCardDepData.toAffinePoint_4, hA.hChartSizeIdentity]; exact hP)
    rw [hcs0] at hc
    rw [(valuationIdentityIff_16 hChartMonicDistinct).1 hc]
    simp [Finsupp.smul_apply]
  have hinf : ∀ P : valuationSubringInProof k K, ¬P.1 ξ ≤ 1 → P.valuationIdentity ξ = -1 ∧ P.valuationIdentity t = -β.d := by
    intro P hP
    have h1 := hA.formallyUnramifiedLocalization P
    have h2 : P.valuationIdentity ξ < 0 := lt_of_not_ge fun c => hP ((P.vAddIffValuation _).1 c)
    have hξ : P.valuationIdentity ξ = -1 := by omega
    refine ⟨hξ, ?_⟩
    have e := congrArg (· P) (aevalEqNatDegree ξ hValueNeZero)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, valuationIdentityIdentity_3, hξ] at e
    rw [hd] at e
    have hd0Impl : (0 : ℤ) < β.d := by exact_mod_cast β.d_pos
    rw [← ht, show max (- -1 : ℤ) 0 = 1 by norm_num, mul_one] at e
    omega
  have hreg : ∀ P : valuationSubringInProof k K, P.1 ξ ≤ 1 → P.1 t ≤ 1 := fun P hP => valuationLeOne_5 P hP π
  have hValuationSubring_4 : ∀ (P : valuationSubringInProof k K) i, P.1 ξ ≤ 1 → P.1 (τ i) ≤ 1 := fun P i hP =>
    P.1.map_sub_le (hreg P hP) (algebraMapLeOne_12 P _)
  have hValuationSubring_8 : ∀ P : valuationSubringInProof k K, P.1 ξ ≤ 1 → 0 ≤ valuationIdentity_12 k t P := fun P hP =>
    (P.vAddIffValuation _).2 (oneBound_10 P (hreg P hP))
  refine ⟨ha, htsImpl, ?_, ?_, hinf⟩
  ·
    intro P hP hPBound_7
    have hu : ∀ i, P.1 (τ i) = 1 := fun i => le_antisymm (hValuationSubring_4 P i hP) (not_lt.1 (hPBound_7 i))
    have hpr : P.valuationIdentity (∏ i, τ i) = 0 := by
      rw [valuationSubringInProof.valuationIdentity, map_prod, Finset.prod_eq_one fun i _ => hu i]
      simp
    have h1 := hord1 P
    have h2 := hValuationIdentityEqMul_3 P hP
    have h3 := hlowImpl P β.eta hEtaNeLeftNeZeroOfMul
    have h4 := hValuationIdentityIdentity_10 P
    have h5 := hValuationSubring_8 P hP
    have hw := β.hEtaEqMul
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast hw
    rw [hpr, h2] at h1
    show valuationIdentity_12 k t P = 0
    have key : valuationIdentity_12 k t P = -(P.valuationIdentity (f β.eta) + σ.wt β.eta * supportValuationSubring k ξ P) := by
      linear_combination h4 - h1 + (supportValuationSubring k ξ P) * hw'
    linarith
  ·
    intro P i hPi
    have hValuationEqBy_17 : P.1 (τ i) < 1 := hPi
    have hP : P.1 ξ ≤ 1 := by
      by_contra hP
      have h1 := (hinf P hP).2
      have hti : t = τ i + algebraMap k K (a i) := by simp [hτ]
      have h2 : P.1 t ≤ 1 := by
        rw [hti]
        exact P.1.map_add_le hValuationEqBy_17.le (algebraMapLeOne_12 P _)
      have := (P.vAddIffValuation t).2 h2
      have := β.d_pos
      omega
    have hu : ∀ j, j ≠ i → P.1 (τ j) = 1 := by
      intro j hj
      have hij : a i - a j ≠ 0 := sub_ne_zero.2 fun e => hj (ha e).symm
      have hji : τ j = algebraMap k K (a i - a j) + τ i := by
        simp only [hτ, map_sub]
        ring
      rw [hji, Valuation.map_add_eq_of_lt_left, P.2.2 _ hij]
      rw [P.2.2 _ hij]
      exact hValuationEqBy_17
    have hpr : P.valuationIdentity (∏ j, τ j) = P.valuationIdentity (τ i) := by
      unfold valuationSubringInProof.valuationIdentity
      rw [map_prod, Finset.prod_eq_single i (fun j _ hj => hu j hj) (fun h => absurd (Finset.mem_univ i) h)]
    have hValuationIdentityEqBy_3 : 1 ≤ P.valuationIdentity (τ i) := by
      have := (P.valuationIdentityPos (inlInProof_57 i)).2 hValuationEqBy_17
      omega
    have h0 := hValuationIdentityEqMul_3 P hP
    have hg0 : f s0 ^ β.M ≠ 0 := pow_ne_zero _ hChartMonicDistinct
    have hValuationIdentityEqMul_2 : P.valuationIdentity (f s0 ^ β.M) = -(4 * β.M * supportValuationSubring k ξ P) := by
      rw [orderIdentity_3, h0]
      ring
    obtain ⟨e, he0, he⟩ : ∃ e, f (β.irredInProof_4 i e) * (f (β.top i e) * f (β.bot i e)) ≠ 0 ∧
        P.valuationIdentity (f (β.irredInProof_4 i e) * (f (β.top i e) * f (β.bot i e))) ≤ P.valuationIdentity (f s0 ^ β.M) := by
      by_contra hNeInProof
      push Not at hNeInProof
      have hlt : P.1 (τ i * f (β.finiteIndexInProof_3 i) + ∑ e, f (β.irredInProof_4 i e) * (f (β.top i e) * f (β.bot i e))) <
          P.1 (f s0 ^ β.M) := by
        refine Valuation.map_add_lt _ (eqOrNeMapZeroLt hg0 fun hc => ?_)
          (Valuation.map_sum_lt _ ((_root_.map_ne_zero _).2 hg0) fun e _ => eqOrNeMapZeroLt hg0 (hNeInProof e))
        have hc' := right_ne_zero_of_mul hc
        rw [P.orderIdentity_2 (inlInProof_57 i) hc', hValuationIdentityEqMul_2]
        have hl := hlowImpl P (β.finiteIndexInProof_3 i) hc'
        have hw : ((σ.wt (β.finiteIndexInProof_3 i) : ℕ) : ℤ) = 4 * β.M := by exact_mod_cast β.hFiniteIndexEqMul i
        rw [hw] at hl
        linarith
      rw [← e3Impl i] at hlt
      exact lt_irrefl _ hlt
    have hc0 := left_ne_zero_of_mul he0
    have htbImpl := right_ne_zero_of_mul he0
    have ht0Impl := left_ne_zero_of_mul htbImpl
    have hb0Impl := right_ne_zero_of_mul htbImpl
    rw [P.orderIdentity_2 hc0 htbImpl, P.orderIdentity_2 ht0Impl hb0Impl, hValuationIdentityEqMul_2] at he
    have lc := hlowImpl P _ hc0
    have lt := hlowImpl P _ ht0Impl
    have lb := hlowImpl P _ hb0Impl
    have hW : ((σ.wt (β.irredInProof_4 i e) : ℕ) : ℤ) + σ.wt (β.top i e) + σ.wt (β.bot i e) = 4 * β.M := by
      exact_mod_cast β.hTopEqMul i e
    have hWD : (σ.wt (β.irredInProof_4 i e) : ℤ) * supportValuationSubring k ξ P + σ.wt (β.top i e) * supportValuationSubring k ξ P +
        σ.wt (β.bot i e) * supportValuationSubring k ξ P = 4 * β.M * supportValuationSubring k ξ P := by
      rw [← hW]
      ring
    have hValuationIdentityEqTop : P.valuationIdentity (f (β.top i e)) = -(σ.wt (β.top i e) * supportValuationSubring k ξ P) := by linarith
    have hValuationIdentityEqBot : P.valuationIdentity (f (β.bot i e)) = -(σ.wt (β.bot i e) * supportValuationSubring k ξ P) := by linarith
    have hf2 := congrArg P.valuationIdentity (e2 i e)
    rw [P.orderIdentity_2 (inlInProof_57 i) hb0Impl, P.orderIdentity_2 ht0Impl (pow_ne_zero _ hEtaNeLeftNeZeroOfMul), orderIdentity_3, hValuationIdentityEqTop, hValuationIdentityEqBot] at hf2
    push_cast at hf2
    have hwb : ((σ.wt (β.bot i e) : ℕ) : ℤ) = σ.wt (β.top i e) + (e.val + 1) * σ.wt β.eta := by
      exact_mod_cast β.yEqZero_2 i e
    have hfac : P.valuationIdentity (τ i) = (e.val + 1) * (P.valuationIdentity (f β.eta) + σ.wt β.eta * supportValuationSubring k ξ P) := by
      linear_combination hf2 + supportValuationSubring k ξ P * hwb
    have h1 := hord1 P
    rw [hpr, h0] at h1
    have h4 := hValuationIdentityIdentity_10 P
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast β.hEtaEqMul
    have key : valuationIdentity_12 k t P = P.valuationIdentity (τ i) - (P.valuationIdentity (f β.eta) + σ.wt β.eta * supportValuationSubring k ξ P) := by
      linear_combination h4 - h1 + supportValuationSubring k ξ P * hw'
    have hderImpl : derivationRatFunc k P.u (τ i) = derivationRatFunc k P.u t := by simp [hτ]
    have hZeroLtOneDistinct_2 : derivationRatFunc k P.u t ≠ 0 := (iffMulIdentityOneIdentity (transcendentalIsSeparable P)).1 htsImpl
    have hb := withZeroBound P (inlInProof_57 i)
    rw [hderImpl, P.subtypeIdentity hZeroLtOneDistinct_2, WithZero.exp_le_exp] at hb
    have hq : P.valuationIdentity (τ i) - 1 ≤ valuationIdentity_12 k t P := by
      show _ ≤ P.valuationIdentity (derivationRatFunc k P.u t)
      linarith
    have hPrimrecSuccIdentity : P.valuationIdentity (f β.eta) + σ.wt β.eta * supportValuationSubring k ξ P = 1 := by
      have hle : P.valuationIdentity (f β.eta) + σ.wt β.eta * supportValuationSubring k ξ P ≤ 1 := by linarith
      rcases le_or_gt (P.valuationIdentity (f β.eta) + σ.wt β.eta * supportValuationSubring k ξ P) 0 with hn | hn
      · have : ((e.val : ℤ) + 1) * (P.valuationIdentity (f β.eta) + σ.wt β.eta * supportValuationSubring k ξ P) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
        linarith
      · omega
    refine ⟨e, ?_, ?_, hEtaNeLeftNeZeroOfMul, hPrimrecSuccIdentity, ?_, ?_⟩
    · show P.valuationIdentity (τ i) = _
      rw [hfac, hPrimrecSuccIdentity, mul_one]
    · show valuationIdentity_12 k t P = _
      rw [key, hfac, hPrimrecSuccIdentity]
      ring
    · rw [valuationIdentityIff_16 ht0Impl, hValuationIdentityEqTop]
      simp [Finsupp.smul_apply]
    · rw [valuationIdentityIff_16 hb0Impl, hValuationIdentityEqBot]
      simp [Finsupp.smul_apply]

theorem DPosEtaTopIrredData.AnalyticOnNhdSubfieldCondition.coreBranch {β : DPosEtaTopIrredData σ} {x : σ.EqnNumUnitIrredCases → k} {y : β.CoeffValueInverseIrredCases → k}
    (h : DPosEtaTopIrredData.AnalyticOnNhdSubfieldCondition y x) (hA : DepTauCardDepData.DepConstantFamilyCondition x ξ υ) :
    β.InjectiveInjectiveMvPolynomialEta ξ (σ.chartSize_5 ξ υ (DepTauCardDepData.kerEqIdeal x) (DepTauCardDepData.chartSize_2 x)) (DPosEtaTopIrredData.monomialCoeff y)
      (DPosEtaTopIrredData.valueInProof y) := by
  have hdegImpl : (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
    simpa only [← C_mul_X_pow_eq_monomial] using degree_sum_fin_lt fun j : Fin β.d => y (.coeff j)
  refine h.identities.coreBranch hA.toGenIndexLocRedData ?_ fun i j hij => ?_
  · rw [DPosEtaTopIrredData.monomialCoeff, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · by_contra hNeInProof
    have := h.inverse i j hNeInProof
    rw [hij, sub_self, zero_mul] at this
    exact zero_ne_one this

end Arithmetic.CurveReduction
