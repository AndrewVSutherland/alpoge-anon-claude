module
public import P.SmallPlaneModels.ChartEquations.Congr
public import P.SmallPlaneModels.ChartEquations.DegreeEqAevalAeval
public import P.SmallPlaneModels.ChartEquations.SubEqAdd
public import P.SmallPlaneModels.ChartEquations.ResultantDerivativeNeMonic

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K] {σ : DepTauCardDepData} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.mvPowerSeries_2 → k[X][Y]}

private theorem maxIdentity_34 (x : K) (P : valuationSubringInProof k K) : (natDegreeBound k x)⁻ P = max (-P.valuationIdentity x) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, valuationIdentityIdentity_3]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem degreeBoundInProof_13 {D : Dv k K} (h : 0 ≤ D) (P : valuationSubringInProof k K) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem valueNeZero_557 {n : ℕ} (hk : ArithmeticCondition_17 k n) {e : ℤ} (h0 : 0 < e) (hn : e ≤ n) :
    (e : k) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
  rw [Int.cast_natCast]
  exact hk m (by omega) (by omega)

private theorem TranscendentalTranscendentalMonic.valuationIdentityIdentity_106 {x y : K} {G : k[X][Y]} (h : TranscendentalTranscendentalMonic x y G)
    (hk : ArithmeticCondition_17 k G.natDegree) {P : valuationSubringInProof k K} (hx : P.1 x ≤ 1) :
    0 < P.valuationIdentity (x - algebraMap k K (P.ev x)) ∧ P.valuationIdentity (x - algebraMap k K (P.ev x)) ≤ G.natDegree ∧
      valuationIdentity_12 k x P = P.valuationIdentity (x - algebraMap k K (P.ev x)) - 1 := by
  set t := x - algebraMap k K (P.ev x)
  have ht0Impl : t ≠ 0 := fun e => h.transcendental (by
    rw [show x = algebraMap k K (P.ev x) by rw [← sub_eq_zero]; exact e]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.valuationIdentity t := (P.valuationIdentityPos ht0Impl).2 (valuationSubringInProof.specMapIdentity P hx)
  have hle : P.valuationIdentity t ≤ G.natDegree := by
    rw [h.natDegree_eq]; exact valuationIdentityLeFinrank h.transcendental P _
  refine ⟨hpos, hle, ?_⟩
  have hd : derivationRatFunc k P.u x = derivationRatFunc k P.u t := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  rw [valuationIdentity_12, hd, (valuationIdentityDistinct_2 P ht0Impl (valueNeZero_557 hk hpos hle)).2]

private theorem TranscendentalTranscendentalMonic.valuationIdentityIdentity_125 {x y : K} {G : k[X][Y]} (h : TranscendentalTranscendentalMonic x y G)
    (hk : ArithmeticCondition_17 k G.natDegree) {P : valuationSubringInProof k K} (hx : ¬P.1 x ≤ 1) :
    0 < -P.valuationIdentity x ∧ -P.valuationIdentity x ≤ G.natDegree ∧ valuationIdentity_12 k x P = P.valuationIdentity x - 1 := by
  have hx0 : x ≠ 0 := fun e => hx (by simp [e])
  have hpos : 0 < -P.valuationIdentity x := by
    have := (P.vAddIffValuation x).not.2 hx; omega
  have hle : -P.valuationIdentity x ≤ G.natDegree := by
    have := degreeBoundInProof_13 (negPart_nonneg (natDegreeBound k x)) P
    rw [degreeEqFinrank h.transcendental, maxIdentity_34, ← h.natDegree_eq] at this
    omega
  refine ⟨hpos, hle, ?_⟩
  rw [valuationIdentity_12, (valuationIdentityDistinct_2 P hx0 (by
    rw [show P.valuationIdentity x = -(-P.valuationIdentity x) by ring, Int.cast_neg, neg_ne_zero]
    exact valueNeZero_557 hk hpos hle)).2]

private theorem TranscendentalTranscendentalMonic.aevalAevalMemNatDegree {x y : K} {G : k[X][Y]} (h : TranscendentalTranscendentalMonic x y G)
    (hd : CoeffCondition_5 G.natDegree G) (hk : ArithmeticCondition_17 k G.natDegree) (hsep : CoeffSubfieldCondition k x) {w : ℕ} (hw : 0 < w)
    {s : K} (hs : s ∈ submoduleInProof_62 k x w) :
    s * aevalAeval x y (derivative G) ^ (w * G.natDegree - 1) ∈
      pImpl ((((w * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (natDegreeBound k x)⁻) := by
  set n := G.natDegree
  set g := aevalAeval x y (derivative G)
  have hg : g ≠ 0 := h.aevalAevalIff.2 hsep
  have hx0 : x ≠ 0 := fun e => h.transcendental (e ▸ isAlgebraic_zero)
  have hGLeSize : g ∈ pImpl (((n - 1 : ℕ) : ℤ) • (natDegreeBound k x)⁻) :=
    aevalAevalMembership hx0 (yMembership_7 hx0 h.monic hd h.aeval_eq_zero) hd.derivPowerSeries
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  refine (valuationIdentityIff_3 (mul_ne_zero hs0 (pow_ne_zero _ hg))).2 fun P => ?_
  have h1 := (valuationIdentityIff_3 hs0).1 hs P
  have h2 := (valuationIdentityIff_3 hg).1 hGLeSize P
  have hn0Impl : 0 < n := h.natDegreePos
  set W := w * n - 1 with hW
  simp only [Finsupp.smul_apply, smul_eq_mul, supportValuationSubringEq hsep, maxIdentity_34] at h1 h2 ⊢
  rw [P.orderIdentity_2 hs0 (pow_ne_zero _ hg), ← zpow_natCast, P.valuationIdentityIdentity]
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  have hPolynomialGtAlgebraMap : (0 : ℤ) ≤ W := by positivity
  rw [hn1] at h2
  push_cast [hn1]
  by_cases hx : P.1 x ≤ 1
  · have hxo : 0 ≤ P.valuationIdentity x := (P.vAddIffValuation x).2 hx
    rw [max_eq_right (by omega)]
    have hy := oneBound_18 P h.monic h.aeval_eq_zero hx
    have hg1 : 0 ≤ P.valuationIdentity g := (P.vAddIffValuation _).2 (aevalAevalLeOne P hx hy _)
    obtain ⟨he0, residueEqZero_2, hdx⟩ := h.valuationIdentityIdentity_106 hk hx
    rcases hg1.eq_or_lt with hg0 | hg0
    · have hgood : MvPolynomialSubtypeCondition x y G P := ⟨hx, by rw [P.subtypeIdentity hg, ← hg0, neg_zero, WithZero.exp_zero]⟩
      have := hgood.valuationIdentityEqZero_3 h.monic h.aeval_eq_zero h.intermediateFieldEqTop
      rw [this] at h1
      rw [← hg0]
      simp only [mul_zero, neg_zero, add_zero] at h1 ⊢
      exact h1
    · have hToExtEqBy : (W : ℤ) = w * n - 1 := by
        have : 1 ≤ w * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' hn0Impl.ne')
        omega
      rw [hdx] at h1
      nlinarith [mul_nonneg hPolynomialGtAlgebraMap (show (0:ℤ) ≤ P.valuationIdentity g - 1 by omega),
        mul_nonneg (show (0:ℤ) ≤ w by positivity) (show (0:ℤ) ≤ n - P.valuationIdentity (x - algebraMap k K (P.ev x)) by omega)]
  · obtain ⟨he0, residueEqZero_2, hdx⟩ := h.valuationIdentityIdentity_125 hk hx
    rw [max_eq_left (by omega)] at h2 ⊢
    rw [hdx] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hPolynomialGtAlgebraMap, show (0:ℤ) ≤ w by positivity]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem powMembership_72 {A : Dv k K} {u : K} (hu : u ∈ pImpl A) (j : ℕ) : u ^ j ∈ pImpl ((j : ℤ) • A) := by
  induction j with
  | zero => simp [withZeroIff]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact mulMemAdd_2 ih hu

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem sumIdentity_323 {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (u : α → k[X][Y]) :
    aevalAevalDerivative x y G n w (∑ a ∈ s, u a) = ∑ a ∈ s, aevalAevalDerivative x y G n w (u a) := by
  simp only [aevalAevalDerivative, map_sum, Finset.sum_div]

private theorem powMembership_78 {ξ t : K} (hξ : CoeffSubfieldCondition k ξ) (ht : CoeffSubfieldCondition k t) {w : ℕ} {s : K}
    (hs : s ∈ submoduleInProof_62 k ξ w) : s / derivationRatFunc k ξ t ^ w ∈ submoduleInProof_62 k t w := by
  have hD : derivationRatFunc k ξ t ≠ 0 := (iffMulIdentityOneIdentity hξ).1 ht
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rw [submoduleInProof_62, addIff_4 hs0] at hs
  rw [submoduleInProof_62, addIff_4 (div_ne_zero hs0 (pow_ne_zero _ hD)), addIdentity_43 hξ ht, div_eq_mul_inv,
    mulEqEval hs0 (inv_ne_zero (pow_ne_zero _ hD)), ← zpow_natCast, ← zpow_neg, powIdentity_28]
  convert hs using 1
  rw [smul_add, neg_smul]
  abel

private theorem mulBoundInProof_415 {x : K} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k K) : -(2 * (natDegreeBound k x)⁻ P) ≤ valuationIdentity_12 k x P := by
  rw [maxIdentity_34]
  by_cases h1 : P.1 x ≤ 1
  · have := (P.vAddIffValuation x).2 h1
    have h0 : 0 ≤ valuationIdentity_12 k x P := (P.vAddIffValuation _).2 (oneBound_10 P h1)
    rw [max_eq_right (by omega)]
    omega
  · have hneg : P.valuationIdentity x < 0 := by have := (P.vAddIffValuation x).not.2 h1; omega
    have hx0 : x ≠ 0 := fun e => h1    (by simp [e])
    have hd : derivationRatFunc k P.u x ≠ 0 :=   (iffMulIdentityOneIdentity (transcendentalIsSeparable P)).1 hx
    have hvImpl := withZeroBound            P hx0
    rw [P.subtypeIdentity hd, WithZero.exp_le_exp] at hvImpl
    rw [max_eq_left (by omega), valuationIdentity_12]
    omega

theorem TranscendentalTranscendentalMonic.degreeIdentity_15 {x y : K} {G : k[X][Y]} {n : ℕ} (h : TranscendentalTranscendentalMonic x y G)
    (hn : G.natDegree = n) (hd : CoeffCondition_5 n G) (hk : ArithmeticCondition_17 k n) {w : ℕ} (hw : 0 < w) {s : K}
    (hs : s ∈ submoduleInProof_62 k x w) : ∃ u : k[X][Y], u.degree < n ∧ CoeffCondition_5 (w * n ^ 2) u ∧ s = aevalAevalDerivative x y G n w u := by
  subst hn
  have hn0Impl := h.natDegreePos
  have hsep : CoeffSubfieldCondition k x := finrankPosOfNeZero h.transcendental h.intermediateFieldEqTop
    (by rw [← h.natDegree_eq]; exact hk _ hn0Impl le_rfl)
  have hg := h.aevalAevalIff.2 hsep
  obtain ⟨q, hNatDegreeStrictBound, hqt, hq⟩ := h.degreeEqAevalAeval hd hsep (h.aevalAevalMemNatDegree hd hk hsep hw hs)
  have hwn : 1 ≤ w * G.natDegree := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' hn0Impl.ne')
  refine ⟨q, hNatDegreeStrictBound, hqt.mono ?_, ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b, G.natDegree = b + 1 := ⟨_, (Nat.sub_add_cancel hn0Impl).symm⟩
    rw [hb] at hwn ⊢
    obtain ⟨a, ha⟩ : ∃ a, w * (b + 1) = a + 1 := ⟨_, (Nat.sub_add_cancel hwn).symm⟩
    rw [ha]
    simp only [Nat.add_sub_cancel]
    have e : a * b + (b + 1) - 1 = a * b + b := by omega
    rw [e, sq, ← mul_assoc, ha]
    nlinarith
  · rw [aevalAevalDerivative, ← hq, eq_div_iff (pow_ne_zero _ hg), mul_assoc, ← pow_succ, Nat.sub_add_cancel hwn]

namespace DepTauCardDepData

theorem MonicMonicNatDegreeEqEtaData.coeffConditionIdentity_4 (h : σ.MonicMonicNatDegreeEqEtaData ξ υ G N) (hk : ArithmeticCondition_17 k σ.irredInProof) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {s : K} (hs : s ∈ submoduleInProof_62 k ξ w) :
    ∃ u : k[X][Y], CoeffCondition_5 (w * σ.irredInProof ^ 2) u ∧ s = σ.etaInProof ξ υ G N c w u := by
  obtain ⟨-, hξ, -⟩ := h.aevalAevalNeZero
  have hxc := h.mvPolynomialInProof_17 c
  have hD : derivationRatFunc k ξ (σ.toAffinePoint_4 ξ υ G N c) ≠ 0 := (iffMulIdentityOneIdentity hξ).1 hxc
  obtain ⟨u, -, hu, e⟩ := (h.finsuppEqAdd c).degreeIdentity_15 (h.natDegree_eq c) (h.coeffConditionNatDegree c) hk hw
    (powMembership_78 hξ hxc hs)
  refine ⟨u, hu, ?_⟩
  rw [etaInProof, ← e, div_mul_cancel₀ _ (pow_ne_zero _ hD)]

private theorem GenIndexLocRedData.valueEqZero_293 (h : σ.GenIndexLocRedData ξ υ G N) (c : σ.Γ) :
    derivationRatFunc k ξ (σ.toAffinePoint_4 ξ υ G N c) ^ 4 / σ.chartSize_3 ξ υ G N c 0 ∈
      pImpl (((9 : ℕ) : ℤ) • (natDegreeBound k (σ.toAffinePoint_4 ξ υ G N c))⁻) := by
  obtain ⟨-, hξ, -⟩ := h.chartMonic.aevalAevalNeZero
  have hc := h.chartImpl c
  have hxc : CoeffSubfieldCondition k (σ.toAffinePoint_4 ξ υ G N c) := hc.mvPolynomialInProof_17
  have hD : derivationRatFunc k ξ (σ.toAffinePoint_4 ξ υ G N c) ≠ 0 := (iffMulIdentityOneIdentity hξ).1 hxc
  have hs0 := hc.lamNeZero.1
  refine (valuationIdentityIff_3 (div_ne_zero (pow_ne_zero _ hD) hs0)).2 fun P => ?_
  have e1 := congrArg (· P) hc.zeroAddEq
  have e2 := congrArg (· P) (addIdentity_43 hξ hxc)
  have e3Impl := mulBoundInProof_415 hxc P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, valuationIdentityIdentity_3, supportValuationSubringEq hxc] at e1 e2 ⊢
  rw [div_eq_mul_inv, P.orderIdentity_2 (pow_ne_zero _ hD) (inv_ne_zero hs0), ← zpow_natCast, P.valuationIdentityIdentity,
    ← zpow_neg_one, P.valuationIdentityIdentity]
  push_cast at e1 ⊢
  linarith

theorem GenIndexLocRedData.coeffConditionDvdDerivative (h : σ.GenIndexLocRedData ξ υ G N) (c : σ.Γ) {u : k[X][Y]}
    (hu : σ.chartSize_3 ξ υ G N c 0 = σ.etaInProof ξ υ G N c 4 u) :
    ∃ V : k[X][Y], CoeffCondition_5 (σ.irredInProof + 8) V ∧ G c ∣ derivative (G c) ^ (4 * σ.irredInProof + 1) - u * V := by
  obtain ⟨-, hξ, -⟩ := h.chartMonic.aevalAevalNeZero
  have hc := h.chartImpl c
  have hp := hc.finsuppEqAdd
  have hD : derivationRatFunc k ξ (σ.toAffinePoint_4 ξ υ G N c) ≠ 0 := (iffMulIdentityOneIdentity hξ).1 hc.mvPolynomialInProof_17
  have hs0 := hc.lamNeZero.1
  have hg := hp.aevalAevalIff.2 hc.mvPolynomialInProof_17
  obtain ⟨q, -, hq, e⟩ := hp.degreeEqAevalAeval hc.coeffConditionNatDegree hc.mvPolynomialInProof_17 (h.valueEqZero_293 c)
  rw [h.natDegree_eq c] at hq
  refine ⟨q, hq.mono (by omega), ?_⟩
  rw [etaInProof, aevalAevalDerivative, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hg)] at hu
  rw [← hp.mvPolynomialIffPowerSeries, map_sub, map_mul, map_pow, ← e, sub_eq_zero, div_mul_eq_mul_div,
    mul_div_assoc', eq_div_iff hs0]
  linear_combination aevalAeval (σ.toAffinePoint_4 ξ υ G N c) (σ.toAffinePoint_5 ξ υ G N c) (derivative (G c)) * hu

theorem GenIndexLocRedData.coeffConditionDvdBase (h : σ.GenIndexLocRedData ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    ∃ A : Fin 2 → k[X][Y], (∀ b, CoeffCondition_5 (3 * σ.irredInProof + 1) (A b)) ∧
      G σ.chartSize ∣ N (σ.s c j) ^ (4 * σ.irredInProof + 1) -
        ∑ b, σ.irredInProof_2 N (σ.base b) (3 * σ.irredInProof + 1) (A b) *
          (N (σ.s (σ.base b) 0) * σ.derivativeInProof_3 G N (σ.base b)) := by
  have hpc := h.chartMonic
  obtain ⟨hp, hξ, -⟩ := hpc.aevalAevalNeZero
  have hA : (((4 : ℕ) : ℤ) • supportValuationSubring k ξ).degree = σ.irredInProof := by
    have := (h.chartImpl c).natDegreeEqDegree
    rw [h.natDegree_eq c] at this
    exact this.symm
  have hg : 2 * genusImpl k K + 1 ≤ σ.irredInProof := by
    rw [h.genusIdentity, irredInProof]
    have := σ.two_le
    omega
  obtain ⟨q, q', hq, hq', e⟩ := aevalNeMvPolynomial (h.chartImpl (σ.base 0)) (h.chartImpl (σ.base 1)) hA hg h.cover
    le_rfl (powMembership_72 ((h.chartImpl c).mem j) (4 * σ.irredInProof + 1))
  have hm : 4 * σ.irredInProof + 1 - σ.irredInProof = 3 * σ.irredInProof + 1 := by omega
  rw [hm] at hq hq' e
  refine ⟨![q, q'], fun b => by fin_cases b <;> assumption, ?_⟩
  rw [← hp.subIff_23 hξ σ.irredInProof ((4 * σ.irredInProof + 1) * 4), powIdentity_114, sumIdentity_323,
    Fin.sum_univ_two]
  have e0 := hpc.mulIdentity_507 (σ.base 0) (3 * σ.irredInProof + 1) q
  have e1 := hpc.mulIdentity_507 (σ.base 1) (3 * σ.irredInProof + 1) q'
  have p0 := hpc.mulIdentity_175 (σ.base 0)
  have p1 := hpc.mulIdentity_175 (σ.base 1)
  unfold chartSize_4 at e0 e1 p0 p1
  have hw : (4 * σ.irredInProof + 1) * 4 = 4 * (3 * σ.irredInProof + 1) + 4 * σ.irredInProof := by ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw, addEqMul_20, e0, e1, p0, p1]
  exact e

theorem GenIndexLocRedData.valuationSubringEqS (h : σ.GenIndexLocRedData ξ υ G N) :
    ∃ α ∈ submoduleInProof_62 k ξ 40, ∃ γ ∈ submoduleInProof_62 k ξ 40, σ.chartSize_3 ξ υ G N (σ.base 1) 0 ^ 19 =
      α * σ.chartSize_3 ξ υ G N σ.chartSize 0 ^ 9 + γ * σ.chartSize_3 ξ υ G N σ.chartSize 0 ^ 8 := by
  obtain ⟨-, hξ, -⟩ := h.chartMonic.aevalAevalNeZero
  have hc0 := h.chartImpl σ.chartSize
  have hs0 := hc0.lamNeZero.1
  have detIdentity_104 := hc0.zeroAddEq
  have hx : arithmeticInProof_6 (σ.chartSize_3 ξ υ G N σ.chartSize) = ξ := h.hChartSizeIdentity
  rw [hx] at detIdentity_104
  set W := supportValuationSubring k ξ with hWdef
  set s0 := σ.chartSize_3 ξ υ G N σ.chartSize 0 with evalIff_76
  have hloc : ∀ P : valuationSubringInProof k K, (P.1 ξ ≤ 1 → 0 ≤ W P ∧ P.valuationIdentity s0 = -(4 * W P)) ∧
      (¬P.1 ξ ≤ 1 → W P = -2 ∧ P.valuationIdentity s0 = 1 - 4 * W P) := by
    intro P
    have e := congrArg (· P) detIdentity_104
    have hW : W P = valuationIdentity_12 k ξ P := supportValuationSubringEq hξ P
    simp only [maxIdentity_34, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, valuationIdentityIdentity_3] at e
    push_cast at e
    constructor
    · intro hx1
      have := (P.vAddIffValuation ξ).2 hx1
      have h0 : 0 ≤ valuationIdentity_12 k ξ P := (P.vAddIffValuation _).2 (oneBound_10 P hx1)
      rw [max_eq_right (by omega)] at e
      omega
    · intro hx1
      have hneg : P.valuationIdentity ξ < 0 := by have := (P.vAddIffValuation ξ).not.2 hx1; omega
      have h1 : P.valuationIdentity ξ = -1 := by have := h.formallyUnramifiedLocalization P; omega
      have hValueNeZero_17 : ξ ≠ 0 := fun e0 => hx1 (by simp [e0])
      have hd := (valuationIdentityDistinct_2 P hValueNeZero_17 (by rw [h1]; simp)).2
      rw [max_eq_left (by omega)] at e
      have hW2Impl : W P = -2 := by rw [hW, valuationIdentity_12, hd, h1]; norm_num
      exact ⟨hW2Impl, by omega⟩
  have ord_pow : ∀ (P : valuationSubringInProof k K) (m : ℕ), P.valuationIdentity (s0 ^ m) = m * P.valuationIdentity s0 := fun P m => by
    rw [← zpow_natCast, P.valuationIdentityIdentity]
  have hmem : ∀ m : ℕ, 8 ≤ m → m ≤ 9 → s0 ^ m ∈ pImpl ((36 : ℤ) • W) := fun m hm hm' =>
    (valuationIdentityIff_3 (pow_ne_zero _ hs0)).2 fun P => by
      rw [ord_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hx1 : P.1 ξ ≤ 1
      · obtain ⟨h0, h1⟩ := (hloc P).1 hx1
        rw [h1]
        have : (m : ℤ) ≤ 9 := by exact_mod_cast hm'
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 9 - m by omega) h0]
      · obtain ⟨h0, h1⟩ := (hloc P).2 hx1
        rw [h1, h0]
        have : (8 : ℤ) ≤ m := by exact_mod_cast hm
        nlinarith
  have transcendentalAlgebraMap_9 : ∀ P, WithZeroExpCondition ((36 : ℤ) • W) (s0 ^ 9) P ∨ WithZeroExpCondition ((36 : ℤ) • W) (s0 ^ 8) P := fun P => by
    rw [valuationIdentityIff_6 (pow_ne_zero _ hs0), valuationIdentityIff_6 (pow_ne_zero _ hs0), ord_pow, ord_pow,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases hx1 : P.1 ξ ≤ 1
    · left
      rw [((hloc P).1 hx1).2]
      push_cast
      ring
    · right
      obtain ⟨h0, h1⟩ := (hloc P).2 hx1
      rw [h1, h0]
      norm_num
  have hA : (((4 : ℕ) : ℤ) • W).degree = σ.irredInProof := by
    have := hc0.natDegreeEqDegree
    rw [h.natDegree_eq] at this
    exact this.symm
  have hdegImpl : 2 * (genusImpl k K : ℤ) - 1 ≤ ((76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W).degree := by
    have e : (76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W = ((4 : ℕ) : ℤ) • W := by
      rw [← sub_smul, ← sub_smul]
      norm_num
    rw [e, hA, h.genusIdentity, irredInProof]
    have := σ.two_le
    omega
  have hw : σ.chartSize_3 ξ υ G N (σ.base 1) 0 ^ 19 ∈ pImpl ((76 : ℤ) • W) := by
    have := powMembership_72 ((h.chartImpl (σ.base 1)).mem 0) 19
    rwa [smul_smul] at this
  obtain ⟨_, ⟨f, hf, rfl⟩, _, ⟨f', hf', rfl⟩, e⟩ := Submodule.mem_sup.1
    ((linearMapIdentity_10 (hmem 9 (by norm_num) le_rfl) (hmem 8 le_rfl (by norm_num)) (pow_ne_zero _ hs0) (pow_ne_zero _ hs0)
      transcendentalAlgebraMap_9 hdegImpl).le hw)
  have hOrderBound : (76 : ℤ) • W - (36 : ℤ) • W = ((40 : ℕ) : ℤ) • W := by
    rw [← sub_smul]
    norm_num
  rw [hOrderBound] at hf hf'
  refine ⟨f, hf, f', hf', ?_⟩
  rw [← e]
  simp only [LinearMap.mulLeft_apply]
  ring

end DepTauCardDepData

end Arithmetic.CurveReduction
