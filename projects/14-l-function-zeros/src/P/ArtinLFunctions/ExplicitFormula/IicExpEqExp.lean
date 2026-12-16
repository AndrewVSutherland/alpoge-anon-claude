module

public import P.ArtinLFunctions.ExplicitFormula.Target
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import P.ArtinLFunctions.ExplicitFormula.HasSumGtLog
public import P.ArtinLFunctions.ExplicitFormula.HasSumGtLog2
public import P.ArtinLFunctions.ExplicitFormula.IntegrableEqCexp
public import P.ArtinLFunctions.ExplicitFormula.CexpIdentity

@[expose] public section

namespace ArtinLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace IntegralConjReToComplexTheory

open EVariationOnBoundedVariationOnTheory

theorem starRingEndIdentity_15 (T : ℝ) (f : ℝ → ℂ) :
    (∫ u in (0 : ℝ)..T, starRingEnd ℂ (f u)) = starRingEnd ℂ (∫ u in (0 : ℝ)..T, f u) := by
  simp only [intervalIntegral, integral_conj, map_sub]

theorem cexpIdentity_47 (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    cexpInProof_6 T F (t * I) = cexpInProof_4 T F t := by
  unfold cexpInProof_6 cexpInProof_4
  congr 1
  funext u
  ring_nf

theorem cexpEqStarRingEnd (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    cexpInProof_6 T F (-(t * I)) = starRingEnd ℂ (cexpInProof_4 T F t) := by
  unfold cexpInProof_6 cexpInProof_4
  rw [← starRingEndIdentity_15]
  congr 1
  funext u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf

theorem cexpIdentity_34 (T : ℝ) (F : G → ℝ → ℝ) (z : ℂ) :
    ∑ σ : G, cexpInProof_7 T F σ z =
      (∑ τ : G, cexpInProof_6 T (F τ) z) * ∑ τ : G, cexpInProof_6 T (F τ) (-z) := by
  unfold cexpInProof_7
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl

theorem cexpIdentity_18 (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, cexpInProof_7 T F σ (t * I) = ((‖∑ τ : G, cexpInProof_4 T (F τ) t‖ ^ 2 : ℝ) : ℂ) := by
  rw [cexpIdentity_34]
  simp only [cexpIdentity_47, cexpEqStarRingEnd, ← map_sum, Complex.mul_conj']
  push_cast
  ring

theorem coefEqConjIdentity (D : MatrixInProof_3 sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, D.coef σ k * cexpInProof_7 T F σ (t * I) = D.conjIdentity T k F F t := by
  simp only [cexpInProof_7, MatrixInProof_3.conjIdentity, cexpIdentity_47, cexpEqStarRingEnd]

theorem conjIdentityEqZero (D : MatrixInProof_3 sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    (D.conjIdentity T k F F t).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [MatrixInProof_3.conjIdentity, map_sum, map_mul, Complex.conj_conj, ← D.hCoefEqStarRingEnd]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, inv_inv]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  ring

theorem cexpEqExp_16 (T : ℝ) (F : ℝ → ℝ) (r : ℝ) :
    cexpInProof_6 T F r = ((∫ u in (0 : ℝ)..T, F u * Real.exp (r * u) : ℝ) : ℂ) := by
  unfold cexpInProof_6
  rw [← intervalIntegral.integral_ofReal]
  congr 1
  funext u
  push_cast
  ring_nf

theorem cexpIdentity_24 (D : MatrixInProof_3 sh) {T : ℝ} (F : G → ℝ → ℝ) (δ t : ℝ) :
    (∑ σ : G, cexpInProof_7 T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, cexpInProof_7 T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∑ σ : G, cexpInProof_7 T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [logDeriv_apply]
  rw [show (2 + (t : ℂ) * I - 1) = 2 - 1 + t * I by ring, one_div ((Fintype.card G : ℂ) * _),
    mul_inv]
  ring

end IntegralConjReToComplexTheory

open EVariationOnBoundedVariationOnTheory IntegralConjReToComplexTheory in
theorem MatrixInProof_3.iicExpEqExp (D : MatrixInProof_3 sh) (hsh : ZeroFreeHalfPlane.PrimeCondition_3 sh) {T δ : ℝ} (hT : 0 < T)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {F : G → ℝ → ℝ} (hF : ContDiffHasCompactSupportCondition T F) :
    iicExp sh 0 T δ (expInProof_33 F) =
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
          (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) / Fintype.card G +
        1 / (2 * Real.pi) * (∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
          ‖∑ τ : G, cexpInProof_4 T (F τ) t‖ ^ 2 / Fintype.card G) -
        1 / (2 * Real.pi) * D.expBoundConjIdentity T δ F := by
  have e1 := (hasSumGtLog_5 (δ := δ) hT hF sh).unique
    (hasSumGtLog_2 D hsh hT hF)
  have valuationWithZero_4 := fun σ => integrableEqCexp_2 hT hF σ (b := 1 / 2 + δ) (c0 := 1 / 2 + δ) (c1 := 2)
    (by linarith) (by norm_num)
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sub_self, zero_add] at valuationWithZero_4
  have hL2 : ∀ σ k, Integrable fun t : ℝ =>
      cexpInProof_7 T F σ (2 - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (2 + t * I) := by
    intro σ k
    simpa using integrableGtCexp D hT hδ hδ1 hF σ k (c := 2) (by linarith) le_rfl
  have hLbImpl : ∀ σ k, Integrable fun t : ℝ =>
      cexpInProof_7 T F σ (t * I) * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro σ k
    have := integrableGtCexp D hT hδ hδ1 hF σ k (c := 1 / 2 + δ) le_rfl (by linarith)
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      sub_self, zero_add] at this
    exact this
  have hH2 : Integrable fun t : ℝ => ∑ σ : G, cexpInProof_7 T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    refine (integrable_finset_sum Finset.univ fun σ _ =>
      integrable_finset_sum Finset.univ fun k _ => (hL2 σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsplit := fun t => cexpIdentity_24 D (T := T) F δ t
  have e2 : (∫ t : ℝ, ∑ σ : G, cexpInProof_7 T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, ∫ t : ℝ, cexpInProof_7 T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∫ t : ℝ, ∑ σ : G, cexpInProof_7 T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    simp_rw [hsplit]
    rw [integral_sub ((integrable_finset_sum _ fun σ _ => (valuationWithZero_4 σ).1).div_const _) hH2,
      integral_div, integral_finset_sum _ fun σ _ => (valuationWithZero_4 σ).1]
  have e3Impl := cexpIdentity_8 D hT hδ hδ1 hF
  have e4 : 1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        cexpInProof_7 T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) -
      1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        cexpInProof_7 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) =
      ∑ σ : G, cexpInProof_7 T F σ (1 - (1 / 2 + δ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (valuationWithZero_4 σ).2.2
  have e5 : ∑ σ : G, ∫ t : ℝ, cexpInProof_7 T F σ (t * I) / (1 / 2 + δ - 1 + t * I) =
      ∫ t : ℝ, ∑ σ : G, cexpInProof_7 T F σ (t * I) / (1 / 2 + δ - 1 + t * I) :=
    (integral_finset_sum _ fun σ _ => (valuationWithZero_4 σ).2.1).symm
  have hC : (iicExp sh 0 T δ (expInProof_33 F) : ℂ) =
      (∑ σ : G, cexpInProof_7 T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) +
        1 / (2 * (Real.pi : ℂ)) * (∫ t : ℝ,
          (∑ σ : G, cexpInProof_7 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
            (Fintype.card G : ℂ)) -
        1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, ∑ σ : G, cexpInProof_7 T F σ (t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    rw [integral_div, ← e5]
    linear_combination e1 + 1 / (2 * (Real.pi : ℂ)) * e2 - 1 / (2 * (Real.pi : ℂ)) * e3Impl +
      e4 / (Fintype.card G : ℂ)
  have hres : (∑ σ : G, cexpInProof_7 T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) =
      (((∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) /
          Fintype.card G : ℝ) : ℂ) := by
    rw [cexpIdentity_34, show (1 : ℂ) - (1 / 2 + δ) = ((1 / 2 - δ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_neg]
    simp only [cexpEqExp_16, neg_mul]
    push_cast
    ring
  have hIntegrableGt_5 : Integrable fun t : ℝ =>
      (∑ σ : G, cexpInProof_7 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) / (Fintype.card G : ℂ) :=
    (integrable_finset_sum _ fun σ _ => (valuationWithZero_4 σ).2.1).div_const _
  have hmid : (∫ t : ℝ,
      (∑ σ : G, cexpInProof_7 T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
        (Fintype.card G : ℂ)).re =
      ∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
        ‖∑ τ : G, cexpInProof_4 T (F τ) t‖ ^ 2 / Fintype.card G := by
    have h := integral_re hIntegrableGt_5
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    rw [← Finset.sum_div, cexpIdentity_18,
      show (1 / 2 + (δ : ℂ) - 1 + t * I) = 1 / 2 + δ + t * I - 1 by ring,
      show ((‖∑ τ : G, cexpInProof_4 T (F τ) t‖ ^ 2 : ℝ) : ℂ) / (1 / 2 + δ + t * I - 1) /
          (Fintype.card G : ℂ) =
        ((‖∑ τ : G, cexpInProof_4 T (F τ) t‖ ^ 2 / Fintype.card G : ℝ) : ℂ) *
          (1 / 2 + δ + t * I - 1)⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  have hzeroImpl : ∀ t : ℝ, (∑ σ : G, cexpInProof_7 T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)) =
      ∑ k, D.conjIdentity T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    simp only [← coefEqConjIdentity, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hPL : ∀ k, Integrable fun t : ℝ =>
      D.conjIdentity T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro k
    refine (integrable_finset_sum Finset.univ fun σ _ => (hLbImpl σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [← coefEqConjIdentity, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hCexp : (∫ t : ℝ, ∑ σ : G, cexpInProof_7 T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)).re = D.expBoundConjIdentity T δ F := by
    simp_rw [hzeroImpl]
    rw [integral_finset_sum _ fun k _ => hPL k, Complex.re_sum]
    unfold MatrixInProof_3.expBoundConjIdentity
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := integral_re (hPL k)
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    simp only [MatrixInProof_3.expBound, Complex.mul_re, conjIdentityEqZero, zero_mul, sub_zero]
    ring
  have hreImpl := congrArg Complex.re hC
  rw [hres] at hreImpl
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at hreImpl
  have hc : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hCexp, hmid] at hreImpl
  exact hreImpl

end ArtinLSeries
