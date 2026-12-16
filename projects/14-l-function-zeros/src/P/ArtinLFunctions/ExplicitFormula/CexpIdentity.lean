module

public import P.ArtinLFunctions.ExplicitFormula.IntegralIdentity2
public import P.ArtinLFunctions.ExplicitFormula.IntegrableGtCexp2

@[expose] public section

namespace ArtinLSeries.EVariationOnBoundedVariationOnTheory

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem cexpIdentity_8 (D : MatrixInProof_3 sh) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {F : G → ℝ → ℝ} (hF : ContDiffHasCompactSupportCondition T F) :
    ∫ t : ℝ, ∑ σ : G, cexpInProof_7 T F σ (2 - (1 / 2 + δ) + t * I) *
        ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) =
      ∫ t : ℝ, ∑ σ : G, cexpInProof_7 T F σ (t * I) *
        ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
  classical
  obtain ⟨f, hfd⟩ : ∃ f : ℂ → ℂ, ∀ s, f s = ∑ σ : G, cexpInProof_7 T F σ (s - (1 / 2 + δ)) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) s := ⟨_, fun _ => rfl⟩
  have hδ2 : 1 / 2 + δ ≤ 2 := by linarith
  have hDifferentiableOnStrictBound : ∀ τ, Differentiable ℂ (cexpInProof_6 T (F τ)) := by
    intro τ
    refine differentiableCexp hT.le (hF τ).1
      (M := |F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal) fun u hu => ?_
    have h := (hF τ).2.1.dist_le hu (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have hpd : ∀ σ, Differentiable ℂ (cexpInProof_7 T F σ) := by
    intro σ
    unfold cexpInProof_7
    have := hDifferentiableOnStrictBound
    fun_prop
  have hf : ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ f z := by
    intro z hz0Impl _
    have hLdNonneg : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
      intro k
      have hNeInProof : D.fn k z ≠ 0 := D.hValueNeZero_4 k z (by linarith)
      exact (((D.polynomialEqEval_2 k).analyticAt z).deriv.differentiableAt).div ((D.polynomialEqEval_2 k) z) hNeInProof
    rw [show f = fun s => ∑ σ : G, cexpInProof_7 T F σ (s - (1 / 2 + δ)) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) s from funext hfd]
    fun_prop
  have hint : ∀ c : ℝ, 1 / 2 + δ ≤ c → c ≤ 2 → Integrable fun t : ℝ => f (c + t * I) := by
    intro c hc0 hc1
    have e : (fun t : ℝ => f (c + t * I)) = fun t : ℝ => ∑ σ : G, ∑ k, D.coef σ k *
        (cexpInProof_7 T F σ (c - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (c + t * I)) := by
      funext t
      rw [hfd]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e2 : ((c : ℂ) + (t : ℂ) * I - (1 / 2 + (δ : ℂ))) = c - (1 / 2 + δ) + t * I := by ring
      rw [e2]
      ring
    rw [e]
    exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun k _ =>
      (integrableGtCexp D hT hδ hδ1 hF σ k hc0 hc1).const_mul _
  choose C hC using fun τ => cexpLeAdd hT (hF τ).1 (hF τ).2.1 (-2) 2
  obtain ⟨IsDomainHenselianLocalRingCondition, -, extInProof_5⟩ := D.finitePlaceLeLog
  set subgroupEquiv_3 : ℝ := ∑ τ : G, |C τ| with hCm
  have hAddNonneg_3 : 0 ≤ subgroupEquiv_3 := Finset.sum_nonneg fun τ _ => abs_nonneg _
  have hPowEqMulLeMul : ∀ τ, C τ ≤ subgroupEquiv_3 := fun τ =>
    (le_abs_self _).trans (Finset.single_le_sum (fun τ _ => abs_nonneg (C τ)) (Finset.mem_univ τ))
  set A : ℝ := (Fintype.card G : ℝ) * subgroupEquiv_3 ^ 2 with hA
  set B : ℝ := |IsDomainHenselianLocalRingCondition| / δ with hB
  set Cc : ℝ := ∑ σ : G, ∑ k, ‖D.coef σ k‖ with hCc
  set K : ℝ := A * B * Cc with hK
  have hbdImpl : ∀ x y : ℝ, 1 / 2 + δ ≤ x → x ≤ 2 → ‖f (x + y * I)‖ ≤ K / (|y| + 1) := by
    intro x y hx0 hx1
    have hu0 : 0 < |y| + 1 := by positivity
    have lamInProof_78 : ∀ τ, ‖cexpInProof_6 T (F τ) ((x : ℂ) + y * I - (1 / 2 + δ))‖ ≤ subgroupEquiv_3 / (|y| + 1) := by
      intro τ
      have e : ((x : ℂ) + y * I - (1 / 2 + δ)) = ((x - (1 / 2 + δ) : ℝ) : ℂ) + y * I := by
        push_cast; ring
      rw [e]
      refine (hC τ _ y (by linarith) (by linarith)).trans ?_
      rw [add_comm 1 |y|]
      exact div_le_div_of_nonneg_right (hPowEqMulLeMul τ) hu0.le
    have hLbImpl : ∀ τ, ‖cexpInProof_6 T (F τ) (-((x : ℂ) + y * I - (1 / 2 + δ)))‖ ≤ subgroupEquiv_3 / (|y| + 1) := by
      intro τ
      have e : -((x : ℂ) + y * I - (1 / 2 + δ)) = ((-(x - (1 / 2 + δ)) : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [e]
      refine (hC τ _ (-y) (by linarith) (by linarith)).trans ?_
      rw [abs_neg, add_comm 1 |y|]
      exact div_le_div_of_nonneg_right (hPowEqMulLeMul τ) hu0.le
    have pairInProof_27 : ∀ σ, ‖cexpInProof_7 T F σ ((x : ℂ) + y * I - (1 / 2 + δ))‖ ≤ A / (|y| + 1) ^ 2 := by
      intro σ
      unfold cexpInProof_7
      refine (norm_sum_le _ _).trans ?_
      calc ∑ τ : G, ‖cexpInProof_6 T (F (σ * τ)) ((x : ℂ) + y * I - (1 / 2 + δ)) *
              cexpInProof_6 T (F τ) (-((x : ℂ) + y * I - (1 / 2 + δ)))‖
          ≤ ∑ τ : G, subgroupEquiv_3 / (|y| + 1) * (subgroupEquiv_3 / (|y| + 1)) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            rw [norm_mul]
            exact mul_le_mul (lamInProof_78 _) (hLbImpl _) (norm_nonneg _) (by positivity)
        _ = A / (|y| + 1) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA]
            field_simp
    have hreImpl : ((x : ℂ) + y * I).re = x := by simp
    have himImpl : ((x : ℂ) + y * I).im = y := by simp
    have hLogNonneg : 0 ≤ Real.log (2 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    have logInProof_152 : Real.log (2 + |y|) ≤ |y| + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + |y| by positivity)
      linarith
    have hLdNonneg : ∀ k, ‖logDeriv (D.fn k) ((x : ℂ) + y * I)‖ ≤ B * (|y| + 1) := by
      intro k
      have h := extInProof_5 k δ ((x : ℂ) + y * I) hδ (by linarith) (by rw [hreImpl]; exact hx0)
        (by rw [hreImpl]; linarith)
      rw [himImpl] at h
      refine h.trans ?_
      rw [hB, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hδ.le
      exact (mul_le_mul_of_nonneg_right (le_abs_self IsDomainHenselianLocalRingCondition) hLogNonneg).trans
        (mul_le_mul_of_nonneg_left logInProof_152 (abs_nonneg IsDomainHenselianLocalRingCondition))
    have hB0 : 0 ≤ B := by positivity
    rw [hfd]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : G, ‖cexpInProof_7 T F σ ((x : ℂ) + y * I - (1 / 2 + δ)) *
            ∑ k, D.coef σ k * logDeriv (D.fn k) ((x : ℂ) + y * I)‖
        ≤ ∑ σ : G, A / (|y| + 1) ^ 2 * ((∑ k, ‖D.coef σ k‖) * (B * (|y| + 1))) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [norm_mul]
          refine mul_le_mul (pairInProof_27 σ) ?_ (norm_nonneg _) (by positivity)
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hLdNonneg k) (norm_nonneg _)
      _ = K / (|y| + 1) := by
          rw [hK, hCc, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => ?_
          field_simp
  have hε : Tendsto (fun y : ℝ => K / (y + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have key := integralIdentity_20 (f := f) hδ2 hf (hint _ le_rfl hδ2) (hint 2 hδ2 le_rfl) hε hbdImpl
  have eL : ∀ t : ℝ, f ((2 : ℝ) + t * I) = ∑ σ : G, cexpInProof_7 T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    intro t
    rw [hfd]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    ring
  have eRImpl : ∀ t : ℝ, f ((1 / 2 + δ : ℝ) + t * I) = ∑ σ : G, cexpInProof_7 T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    rw [hfd]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    ring
  calc _ = ∫ t : ℝ, f ((2 : ℝ) + t * I) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => (eL t).symm)
    _ = ∫ t : ℝ, f ((1 / 2 + δ : ℝ) + t * I) := key.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => eRImpl t)

end ArtinLSeries.EVariationOnBoundedVariationOnTheory
