module
public import P.SmallPlaneModels.FunctionFieldReduction.ChartSize
public import P.SmallPlaneModels.DifferentialsAndResidues.FinrankEqGenus

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K] {σ : DepTauCardDepData} {ξ υ : K}
  {x : σ.EqnNumUnitIrredCases → k}

private theorem addBound_634 {A : Dv k K} {s : Fin 3 → K} (h0 : s 0 ∈ pImpl A) (h1 : s 1 ∈ pImpl A)
    (hs0 : s 0 ≠ 0) (hx : arithmeticInProof_6 s ≠ 0) : (natDegreeBound k (arithmeticInProof_6 s))⁻ ≤ natDegreeBound k (s 0) + A := by
  have hmul : arithmeticInProof_6 s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  rw [Finsupp.le_def]
  intro P
  have a := (valuationIdentityIff_3 hs0).1 h0 P
  have b := (valuationIdentityIff_3 hs1).1 h1 P
  have c := P.orderIdentity_2 hx hs0
  rw [hmul] at c
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    valuationIdentityIdentity_3, Finsupp.coe_zero, Pi.zero_apply]
  omega

private theorem divMulCancelMulNeZero {A : Dv k K} {s : Fin 3 → K} (hs0 : s 0 ≠ 0) (hx : arithmeticInProof_6 s ≠ 0)
    (he : (natDegreeBound k (arithmeticInProof_6 s))⁻ = natDegreeBound k (s 0) + A) (P : valuationSubringInProof k K) : WithZeroExpCondition A (s 0) P ∨ WithZeroExpCondition A (s 1) P := by
  have hmul : arithmeticInProof_6 s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  have c := P.orderIdentity_2 hx hs0
  rw [hmul] at c
  have e := DFunLike.congr_fun he P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    valuationIdentityIdentity_3, Finsupp.coe_zero, Pi.zero_apply] at e
  unfold WithZeroExpCondition
  rw [P.subtypeIdentity hs0, P.subtypeIdentity hs1, WithZero.exp_inj, WithZero.exp_inj]
  omega

namespace DepTauCardDepData

private theorem Core.chartSizeMembership (h : Core x) (hc : σ.MonicMonicNatDegreeEqEtaData ξ υ (kerEqIdeal x) (chartSize_2 x))
    (c : σ.Γ) (j : Fin 3) :
    σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c j ∈ pImpl (((4 : ℕ) : ℤ) • supportValuationSubring k ξ) := by
  have hm := h.chartSizeMemSubmodule hc (σ.s c j)
  simp only [chartSize_5, σ.hEqInProof_3] at hm
  exact hm

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem Core.baseEqInf (h : Core x) (hc : σ.MonicMonicNatDegreeEqEtaData ξ υ (kerEqIdeal x) (chartSize_2 x)) :
    σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base 1) 0 ^ 19 =
      σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.inf 0) *
          σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0 ^ 9 +
        σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.inf 1) *
          σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0 ^ 8 := by
  obtain ⟨hplImpl, -, hy⟩ := hc.aevalAevalNeZero
  have hinf := h.inf
  simp only [ChartSizeBaseCondition] at hinf
  obtain ⟨q, hq⟩ := hinf
  have he := congrArg (aevalAeval ξ υ) hq
  rw [map_mul, hplImpl.aeval_eq_zero, zero_mul, map_sub, sub_eq_zero] at he
  simp only [map_add, map_mul, map_pow, pow_mul'] at he
  simp only [chartSize_3, chartSize_5, chartSize_4, aevalAevalDerivative, σ.hInfIdentity, pow_mul']
  have hz := pow_ne_zero σ.irredInProof hy
  generalize aevalAeval ξ υ (derivative (kerEqIdeal x σ.chartSize)) ^ σ.irredInProof = z at hz he ⊢
  field_simp
  linear_combination he

private theorem Core.valuationIdentityNonneg_5 (h : Core x) (hc : σ.MonicMonicNatDegreeEqEtaData ξ υ (kerEqIdeal x) (chartSize_2 x))
    (P : valuationSubringInProof k K) :
    0 ≤ P.valuationIdentity (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0) + 4 * supportValuationSubring k ξ P ∧
      -(P.valuationIdentity (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0) + 4 * supportValuationSubring k ξ P) ≤ P.valuationIdentity ξ ∧
      (1 ≤ P.valuationIdentity (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0) + 4 * supportValuationSubring k ξ P →
        P.valuationIdentity ξ = -1 ∧ P.valuationIdentity (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0) + 4 * supportValuationSubring k ξ P = 1) := by
  obtain ⟨hplImpl, hsep, -⟩ := hc.aevalAevalNeZero
  have hξ : ξ ≠ 0 := hplImpl.transcendental.ne_zero
  have hs0 := hc.ne_zero σ.chartSize
  have hmul : ξ * σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0 =
      σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 1 := by
    calc ξ * σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0 =
        σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize *
          σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0 := by rw [hc.hChartSizeIdentity]
      _ = _ := div_mul_cancel₀ _ hs0
  have hs1 : σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 1 ≠ 0 := hmul ▸ mul_ne_zero hξ hs0
  have a := (valuationIdentityIff_3 hs0).1 (h.chartSizeMembership hc σ.chartSize 0) P
  have b := (valuationIdentityIff_3 hs1).1 (h.chartSizeMembership hc σ.chartSize 1) P
  have c := P.orderIdentity_2 hξ hs0
  rw [hmul] at c
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at a b
  refine ⟨by omega, by omega, fun ho => ?_⟩
  have hnot : ¬σ.EtaCondition ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base 0) P := fun hg => by
    have he := h.chartSize_6 hc hg
    unfold WithZeroExpCondition at he
    rw [P.subtypeIdentity hs0, WithZero.exp_inj] at he
    simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he
    omega
  have he1 := h.chartSize_6 hc ((h.baseInProof_15 hc P).resolve_left hnot)
  unfold WithZeroExpCondition at he1
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he1
  have halImpl := (withZeroIff.1 (h.chartSizeMemSubmodule hc (σ.inf 0))) P
  have hga := (withZeroIff.1 (h.chartSizeMemSubmodule hc (σ.inf 1))) P
  simp only [σ.hInfIdentity, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at halImpl hga
  have hvImpl := P.1.map_add (σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.inf 0) *
      σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0 ^ 9)
    (σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.inf 1) *
      σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0 ^ 8)
  rw [← h.baseEqInf hc, map_pow, map_mul, map_mul, map_pow, map_pow, he1, P.subtypeIdentity hs0] at hvImpl
  have hv' := hvImpl.trans (max_le_max (mul_le_mul_left halImpl _) (mul_le_mul_left hga _))
  rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_add,
    le_max_iff, WithZero.exp_le_exp, WithZero.exp_le_exp] at hv'
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hv'
  have hW : supportValuationSubring k ξ P = P.valuationIdentity (derivationRatFunc k P.u ξ) := supportValuationSubringEq hsep P
  have valuationWithZero_4 : ¬P.1 ξ ≤ 1 := fun hreg => by
    have := (P.vAddIffValuation _).2 (oneBound_10 P hreg)
    omega
  have hFinsuppEqBy_2 : ¬0 ≤ P.valuationIdentity ξ := fun h0 => valuationWithZero_4 ((P.vAddIffValuation ξ).1 h0)
  have hd0Impl : derivationRatFunc k P.u ξ ≠ 0 := fun h0 => by
    rw [h0] at hW
    simp only [valuationSubringInProof.valuationIdentity, map_zero, WithZero.log_zero, neg_zero] at hW
    omega
  have hd := withZeroBound P hξ
  rw [P.subtypeIdentity hd0Impl, WithZero.exp_le_exp] at hd
  omega

theorem Core.valuationSubringIdentity_38 (h : Core x) (hc : σ.MonicMonicNatDegreeEqEtaData ξ υ (kerEqIdeal x) (chartSize_2 x)) :
    (∀ P : valuationSubringInProof k K, -1 ≤ P.valuationIdentity ξ) ∧
      (natDegreeBound k ξ)⁻ = natDegreeBound k (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0) +
        ((4 : ℕ) : ℤ) • supportValuationSubring k ξ := by
  refine ⟨fun P => ?_, Finsupp.ext fun P => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h.valuationIdentityNonneg_5 hc P
    by_cases ho : 1 ≤ P.valuationIdentity (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0) + 4 * supportValuationSubring k ξ P
    · exact (h2 ho).1.ge
    · omega
  · obtain ⟨h0, h1, h2⟩ := h.valuationIdentityNonneg_5 hc P
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
      valuationIdentityIdentity_3, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    by_cases ho : 1 ≤ P.valuationIdentity (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) σ.chartSize 0) + 4 * supportValuationSubring k ξ P
    · obtain ⟨h3, h4⟩ := h2 ho
      omega
    · omega

theorem Core.cardBoundCount (h : Core x) (hk : ArithmeticCondition_17 k σ.irredInProof) (hc : TranscendentalTranscendentalMonic ξ υ (polynomialMvPolynomial_12 x)) :
    DepConstantFamilyCondition x ξ υ := by
  have hp := h.chartMonic hk hc
  obtain ⟨-, hsep, -⟩ := hp.aevalAevalNeZero
  have hdegImpl : ∀ c, (natDegreeBound k (σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c))⁻.degree = σ.irredInProof := fun c => by
    rw [degreeEqFinrank (hp.finsuppEqAdd c).transcendental, ← (hp.finsuppEqAdd c).natDegree_eq, hp.natDegree_eq c]
  have hdx := (degreeEqGenus hsep).1
  have hg := σ.two_le
  have hsmoothInProof : genusImpl k K = σ.g := by
    have h1 := hdegImpl σ.chartSize
    rw [hp.hChartSizeIdentity, (h.valuationSubringIdentity_38 hp).2, map_add, pderivLeTotalDegree, map_zsmul, hdx, irredInProof] at h1
    simp only [Nat.cast_ofNat, smul_eq_mul] at h1
    omega
  have transcendentalAlgebraMap_9 : ∀ c P, WithZeroExpCondition (((4 : ℕ) : ℤ) • supportValuationSubring k ξ) (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c 0) P ∨
      WithZeroExpCondition (((4 : ℕ) : ℤ) • supportValuationSubring k ξ) (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c 1) P := fun c =>
    divMulCancelMulNeZero (hp.ne_zero c) (hp.finsuppEqAdd c).transcendental.ne_zero <|
      dEqE_4 (addBound_634 (h.chartSizeMembership hp c 0) (h.chartSizeMembership hp c 1) (hp.ne_zero c)
        (hp.finsuppEqAdd c).transcendental.ne_zero) <| by
        have h1 := hdegImpl c
        simp only [toAffinePoint_4] at h1
        rw [h1, map_add, pderivLeTotalDegree, map_zsmul, hdx, hsmoothInProof, irredInProof]
        simp only [Nat.cast_ofNat, smul_eq_mul]
        omega
  exact
    { genusIdentity := hsmoothInProof
      natDegree_eq := hp.natDegree_eq
      chartImpl := fun c =>
        { mem := h.chartSizeMembership hp c
          free := transcendentalAlgebraMap_9 c
          transcendental := (hp.finsuppEqAdd c).transcendental
          intermediateFieldEqTop := (hp.finsuppEqAdd c).intermediateFieldEqTop
          finsuppEqAdd := hp.finsuppEqAdd c
          coeffConditionNatDegree := by rw [hp.natDegree_eq c]; exact hp.coeffConditionNatDegree c
          mvPolynomialInProof_17 := hp.mvPolynomialInProof_17 c }
      hChartSizeIdentity := hp.hChartSizeIdentity
      hChartSizeIdentity_2 := hp.hChartSizeIdentity_2
      mem := h.chartSizeMemSubmodule hp
      cover := h.baseInProof_15 hp
      formallyUnramifiedLocalization := (h.valuationSubringIdentity_38 hp).1
      value := h.chartSizeIdentity hp }

theorem DepConstantFamilyCondition.valuationEqOne_4 (h : DepConstantFamilyCondition x ξ υ) {α : Type} [Fintype α] [DecidableEq α] {d w : ℕ} {f : α → σ.mvPowerSeries_2}
    {L : α → ArithmeticCarrier_4 d → k} (hL : LinearIndependentAdjoinCondition x f L) (hw : 2 ≤ w) (hf : ∀ a, σ.wt (f a) = w)
    (hcard : Fintype.card α = (2 * w - 1) * (σ.g - 1)) :
    (LinearIndependent k fun a => σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) (f a)) ∧
      Submodule.span k (Set.range fun a => σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) (f a)) = submoduleInProof_62 k ξ w := by
  obtain ⟨hplImpl, hsep, -⟩ := h.toGenIndexLocRedData.chartMonic.aevalAevalNeZero
  have hsecImpl : ∀ a, σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) (f a) =
      aevalAevalDerivative ξ υ (polynomialMvPolynomial_12 x) σ.irredInProof w (chartSize_2 x (f a)) := fun a => by
    simp only [chartSize_5, chartSize_4, hf a]
  have hli : LinearIndependent k fun a => σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) (f a) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    simp only [hsecImpl] at ht
    rw [← sumIdentity_87] at ht
    have h0 : aevalAevalDerivative ξ υ (polynomialMvPolynomial_12 x) σ.irredInProof w (∑ a, t a • chartSize_2 x (f a)) =
        aevalAevalDerivative ξ υ (polynomialMvPolynomial_12 x) σ.irredInProof w 0 := by
      rw [ht]
      simp [aevalAevalDerivative]
    rw [hplImpl.subIff_23 hsep, sub_zero] at h0
    exact congrFun (CoeffCondition_9.cEqZero_4 (monicInProof x _) hL h0)
  refine ⟨hli, ?_⟩
  have hle : Submodule.span k (Set.range fun a => σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) (f a)) ≤
      submoduleInProof_62 k ξ w := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
    have hm := h.mem (f a)
    rw [hf a] at hm
    exact hm
  have hg := σ.two_le
  have hrank := finrankEqGenus_3 hsep hw (h.genusIdentity ▸ hg)
  rw [h.genusIdentity] at hrank
  have hfin : Module.finrank k (submoduleInProof_62 k ξ w) = Fintype.card α := by
    have hUnivEqLeTrans : ((Fintype.card α : ℕ) : ℤ) = (2 * (w : ℤ) - 1) * ((σ.g : ℤ) - 1) := by
      rw [hcard, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    exact_mod_cast hrank.trans hUnivEqLeTrans.symm
  have : FiniteDimensional k (submoduleInProof_62 k ξ w) :=
    Module.finite_of_finrank_pos (by rw [hfin, hcard]; exact Nat.mul_pos (by omega) (by omega))
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, hfin])

end DepTauCardDepData

end Arithmetic.CurveReduction
