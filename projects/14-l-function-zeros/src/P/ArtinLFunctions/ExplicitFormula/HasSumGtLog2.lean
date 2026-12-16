module

public import P.ArtinLFunctions.ExplicitFormula.CexpIdentity3
public import P.ArtinLFunctions.ExplicitFormula.IntegrableGtCexp

@[expose] public section

namespace ArtinLSeries.EVariationOnBoundedVariationOnTheory

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem hasSumGtLog_2 (D : MatrixInProof_3 sh) (hsh : ZeroFreeHalfPlane.PrimeCondition_3 sh) {T δ : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : ContDiffHasCompactSupportCondition T F) :
    HasSum (fun pj : ℕ × ℕ => ∑ σ : G,
        primeLog sh σ (1 / 2 + δ) pj * (rangeWittVector T F σ (pj.2 * Real.log pj.1) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, ∑ σ : G, cexpInProof_7 T F σ (2 - (1 / 2 + δ) + t * I) *
        (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
          ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) := by
  set c : ℝ := 2 - (1 / 2 + δ) with hc
  have hz : ∀ t : ℝ, (2 : ℂ) - (1 / 2 + δ) + t * I = (c : ℂ) + t * I := fun t => by
    rw [hc]; push_cast; ring
  simp_rw [hz]
  have hidImpl : ∀ (σ : G) (pj : ℕ × ℕ) (t : ℝ), primeLog sh σ (1 / 2 + δ) pj *
      cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ))) =
        primeLog sh σ (2 + t * I) pj := by
    intro σ pj t
    unfold primeLog
    split_ifs with hp
    · have hp0 : (pj.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
      rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0, mul_assoc,
        ← Complex.exp_add]
      congr 2
      push_cast
      rw [hc]
      push_cast
      ring
    · simp
  have qParamInProof_5 : ∀ σ, Integrable (fun t : ℝ => cexpInProof_7 T F σ (c + t * I)) := fun σ =>
    ArtinLSeries.DistLeIntegrableOneAddNormTheory.integrableGtCexp_2 hT hF σ c
  have hnorm : ∀ (σ : G) (pj : ℕ × ℕ) (t : ℝ), ‖primeLog sh σ (2 + t * I) pj‖ =
      ‖primeLog sh σ (2 + ((0 : ℝ) : ℂ) * I) pj‖ := by
    intro σ pj t
    have hreImpl : ∀ s y : ℝ, (-(((c : ℂ) + s * I) * (y : ℂ))).re = -(c * y) := fun s y => by
      simp [Complex.mul_re]
    rw [← hidImpl σ pj t, ← hidImpl σ pj 0, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hreImpl,
      hreImpl]
  obtain ⟨w, starInProof_8⟩ : ∃ w : G → ℕ × ℕ → ℝ,
      w = fun σ pj => ‖primeLog sh σ (2 + ((0 : ℝ) : ℂ) * I) pj‖ := ⟨_, rfl⟩
  have hw : ∀ σ, Summable (w σ) := fun σ => by
    rw [starInProof_8]
    exact summable_norm_iff.2 (D.rootIff σ _ (by norm_num)).summable
  have hCpowDefOfNeZero : ∀ (σ : G) (pj : ℕ × ℕ),
      AEStronglyMeasurable (fun t : ℝ => primeLog sh σ (2 + t * I) pj) volume := by
    intro σ pj
    have e : (fun t : ℝ => primeLog sh σ (2 + t * I) pj) = fun t : ℝ =>
        primeLog sh σ (1 / 2 + δ) pj *
          cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ))) :=
      funext fun t => (hidImpl σ pj t).symm
    rw [e]
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  have hIntegrableIdentity_2 : ∀ (σ : G) (pj : ℕ × ℕ), Integrable (fun t : ℝ =>
      cexpInProof_7 T F σ (c + t * I) * primeLog sh σ (2 + t * I) pj) := by
    intro σ pj
    refine ((qParamInProof_5 σ).norm.mul_const (w σ pj)).mono'
      ((qParamInProof_5 σ).aestronglyMeasurable.mul (hCpowDefOfNeZero σ pj)) (Filter.Eventually.of_forall fun t => ?_)
    exact le_of_eq (by rw [norm_mul, hnorm, starInProof_8])
  obtain ⟨submoduleInProof_4, hFn⟩ : ∃ submoduleInProof_4 : ℕ × ℕ → ℝ → ℂ, submoduleInProof_4 = fun (pj : ℕ × ℕ) (t : ℝ) =>
      ∑ σ, cexpInProof_7 T F σ (c + t * I) * primeLog sh σ (2 + t * I) pj := ⟨_, rfl⟩
  have hIntegrableIdentity_8 : ∀ pj, Integrable (submoduleInProof_4 pj) := fun pj => by
    simp only [hFn]
    exact integrable_finset_sum _ fun σ _ => hIntegrableIdentity_2 σ pj
  have hbound : ∀ pj, ∫ t, ‖submoduleInProof_4 pj t‖ ≤
      ∑ σ, (∫ t : ℝ, ‖cexpInProof_7 T F σ (c + t * I)‖) * w σ pj := by
    intro pj
    calc ∫ t, ‖submoduleInProof_4 pj t‖ ≤ ∫ t : ℝ, ∑ σ, ‖cexpInProof_7 T F σ (c + t * I)‖ * w σ pj := by
          refine integral_mono (hIntegrableIdentity_8 pj).norm
            (integrable_finset_sum _ fun σ _ => (qParamInProof_5 σ).norm.mul_const _) fun t => ?_
          simp only [hFn]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => le_of_eq ?_)
          rw [norm_mul, hnorm, starInProof_8]
      _ = ∑ σ, (∫ t : ℝ, ‖cexpInProof_7 T F σ (c + t * I)‖) * w σ pj := by
          rw [integral_finset_sum _ fun σ _ => (qParamInProof_5 σ).norm.mul_const _]
          exact Finset.sum_congr rfl fun σ _ => integral_mul_const _ _
  have hsum : Summable fun pj => ∫ t, ‖submoduleInProof_4 pj t‖ :=
    Summable.of_nonneg_of_le (fun pj => integral_nonneg fun t => norm_nonneg _) hbound
      (summable_sum fun σ _ => (hw σ).mul_left _)
  have hdropHyp := hasSum_integral_of_summable_integral_norm hIntegrableIdentity_8 hsum
  have hPrimesLog : ∀ t : ℝ, ∑' pj, submoduleInProof_4 pj t = ∑ σ, cexpInProof_7 T F σ (c + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I))) := fun t => by
    simp only [hFn]
    exact (hasSum_sum fun σ _ => (D.rootIff σ (2 + t * I) (by norm_num)).mul_left
      (cexpInProof_7 T F σ (c + t * I))).tsum_eq
  have htermImpl : ∀ pj : ℕ × ℕ, ∑ σ : G, primeLog sh σ (1 / 2 + δ) pj *
      (rangeWittVector T F σ (pj.2 * Real.log pj.1) : ℂ) = 1 / (2 * Real.pi) * ∫ t, submoduleInProof_4 pj t := by
    intro pj
    simp only [hFn]
    rw [integral_finset_sum _ fun σ _ => hIntegrableIdentity_2 σ pj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    calc primeLog sh σ (1 / 2 + δ) pj * (rangeWittVector T F σ (pj.2 * Real.log pj.1) : ℂ) =
          primeLog sh σ (1 / 2 + δ) pj * (1 / (2 * Real.pi) * ∫ t : ℝ,
            cexpInProof_7 T F σ (c + t * I) *
              cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ)))) := by
          rw [cexpIdentity_3 hT hF σ c]
      _ = 1 / (2 * Real.pi) * ∫ t : ℝ, primeLog sh σ (1 / 2 + δ) pj *
            (cexpInProof_7 T F σ (c + t * I) *
              cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ)))) := by
          rw [integral_const_mul]; ring
      _ = 1 / (2 * Real.pi) * ∫ t : ℝ,
            cexpInProof_7 T F σ (c + t * I) * primeLog sh σ (2 + t * I) pj := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [← hidImpl σ pj t]
          ring
  have hfin := hdropHyp.mul_left ((1 : ℂ) / (2 * Real.pi))
  convert hfin using 1
  · funext pj
    exact htermImpl pj
  · congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (hPrimesLog t).symm)

end ArtinLSeries.EVariationOnBoundedVariationOnTheory
