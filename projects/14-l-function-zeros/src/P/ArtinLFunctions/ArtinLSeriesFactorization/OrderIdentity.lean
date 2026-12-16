module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.ArtinLSeriesCondition
public import P.ArtinLFunctions.ArtinLSeriesFactorization.AnalyticOrderNatAtIdentity
public import P.ArtinLFunctions.ArtinLSeriesFactorization.MulIdentity
public import P.ArtinLFunctions.ArtinLSeriesFactorization.NormLeC

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem orderIdentity_6 (hR : NumberFieldIsGaloisCondition) (hMI : SubgroupCardCondition_2) (D : MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight M)) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hSubIdentity_3 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ artinLSeries_14 ψ * Complex.exp (artinLSeries_6 (artinLSeries_3 H ψ) s))
    (γ : ℝ) :
    (analyticOrderNatAt F (1 / 2 + γ * Complex.I) : ℂ) = ∑ g, D.aevalIdentity_4 γ g * artinLSeries_3 H ψ g := by
  classical
  obtain ⟨E, detFinThree_13, hE0, -, -, hEqImpl⟩ := GalIsDedekindDomainTheory.sumEqDeriv hR H ψ
  have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have spanUniv_33 : ∑ g, artinLSeries_3 H ψ g = (Fintype.card Gal(M/ℚ) : ℂ) * (artinLSeries_14 ψ : ℂ) := by
    have h := hMI Gal(M/ℚ) H ψ
    rw [Nat.card_eq_fintype_card] at h
    have he : (artinLSeries_14 ψ : ℂ) = (Fintype.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, artinLSeries_3 H ψ g := by
      rw [h]
      by_cases hψ : ψ = 1 <;> simp [artinLSeries_14, hψ]
    rw [he, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  set b : D.idx → ℂ := fun k => ∑ σ, artinLSeries_3 H ψ σ * D.coef σ k with hb
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have key : ∀ (n : ℕ) (u X L' : ℂ), u ≠ 0 → X ≠ 0 →
      ((n : ℂ) * u ^ (n - 1) * 1 * X + u ^ n * (X * L')) / (u ^ n * X) = n / u + L' := by
    intro n u X L' hu hX
    rcases n with _ | k
    · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, zero_div]
      field_simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
  have hIdealIdentity_2 : ∀ s : ℂ, 1 < s.re →
      F s ≠ 0 ∧ deriv F s / F s = (artinLSeries_14 ψ : ℂ) / (s - 1) + deriv (artinLSeries_6 (artinLSeries_3 H ψ)) s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hL := GalIsDedekindDomainTheory.hasDerivAtHeightOneSpectrum (artinLSeries_3 H ψ) hs
    have logHeightLeFinrank : F =ᶠ[nhds s] fun t => (t - 1) ^ artinLSeries_14 ψ * Complex.exp (artinLSeries_6 (artinLSeries_3 H ψ) t) :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) (fun t ht => hSubIdentity_3 t ht)
    have h1 : HasDerivAt (fun t : ℂ => (t - 1) ^ artinLSeries_14 ψ)
        ((artinLSeries_14 ψ : ℂ) * (s - 1) ^ (artinLSeries_14 ψ - 1) * 1) s :=
      ((hasDerivAt_id' s).sub_const 1).pow (artinLSeries_14 ψ)
    have hG : HasDerivAt (fun t => (t - 1) ^ artinLSeries_14 ψ * Complex.exp (artinLSeries_6 (artinLSeries_3 H ψ) t)) _ s :=
      h1.mul hL.differentiableAt.hasDerivAt.cexp
    have hX : Complex.exp (artinLSeries_6 (artinLSeries_3 H ψ) s) ≠ 0 := Complex.exp_ne_zero _
    refine ⟨?_, ?_⟩
    · rw [hSubIdentity_3 s hs]
      exact mul_ne_zero (pow_ne_zero _ hs1) hX
    · rw [logHeightLeFinrank.deriv_eq, hG.deriv, hSubIdentity_3 s hs]
      exact key _ _ _ _ hs1 hX
  have hFE : ∀ s : ℂ, 1 < s.re → deriv (F * E) s / (F * E) s =
      ∑ k, b k * (deriv (D.fn k) s / D.fn k s) + (fun _ => (0 : ℂ)) s := by
    intro s hs
    obtain ⟨hF0, finiteDimensionalInProof_43⟩ := hIdealIdentity_2 s hs
    have hAlgebraMapNeRatFunc : E s ≠ 0 := hE0 s (by linarith)
    have hsplit : deriv (F * E) s / (F * E) s = deriv F s / F s + deriv E s / E s := by
      rw [deriv_mul (hF s) (detFinThree_13 s), Pi.mul_apply]
      field_simp
    have hD : ∀ σ, primeDiscr_2 σ s = 1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s) :=
      fun σ => (D.rootIff σ s hs).tsum_eq
    have hsum := hEqImpl s hs
    simp only [hD] at hsum
    have h1 : ∑ σ, artinLSeries_3 H ψ σ * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s)) =
        (∑ σ, artinLSeries_3 H ψ σ) * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) -
          ∑ k, b k * (deriv (D.fn k) s / D.fn k s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, hb]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => by ring
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hc : ((Fintype.card Gal(M/ℚ) : ℂ) * (artinLSeries_14 ψ : ℂ)) *
        (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) = (artinLSeries_14 ψ : ℂ) / (s - 1) := by
      field_simp
    rw [h1, spanUniv_33, hc] at hsum
    rw [hsplit, finiteDimensionalInProof_43]
    linear_combination hsum
  have hz : (0 : ℝ) < (1 / 2 + γ * Complex.I : ℂ).re := by simp
  have hordImpl := analyticOrderNatAtIdentity (F * E) D.fn b (fun _ => 0) (hF.mul detFinThree_13) D.polynomialEqEval_2
    (differentiableOn_const 0)
    (fun s hs => mul_ne_zero (hIdealIdentity_2 s hs).1 (hE0 s (by linarith)))
    (fun k s hs => D.hValueNeZero_4 k s (by linarith)) hFE _ hz
  have hEa : AnalyticAt ℂ E (1 / 2 + γ * Complex.I) := detFinThree_13.analyticAt _
  have hFa : AnalyticAt ℂ F (1 / 2 + γ * Complex.I) := hF.analyticAt _
  have hmul : analyticOrderNatAt (F * E) (1 / 2 + γ * Complex.I) =
      analyticOrderNatAt F (1 / 2 + γ * Complex.I) := by
    simp only [analyticOrderNatAt, analyticOrderAt_mul hFa hEa,
      hEa.analyticOrderAt_eq_zero.mpr (hE0 _ hz), add_zero]
  rw [← hmul, hordImpl]
  simp only [hb, MatrixInProof_3.aevalIdentity_4, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => by ring

end ArtinLSeries.FiniteDimensionalSubalgebraCondition
