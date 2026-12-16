module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr
public import P.ArtinLFunctions.ArtinLSeriesFactorization.NormLeC
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ToFunIdentity
public import P.ArtinLFunctions.ArtinLSeriesFactorization.GalIdentity
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ArtinLSeries
public import P.ArtinLFunctions.ArtinLSeriesFactorization.HasSumGt
public import P.ArtinLFunctions.ArtinLSeriesFactorization.GalFixedField
public import P.ArtinLFunctions.ArtinLSeriesFactorization.HeightOneSpectrumEqAsIdeal
public import P.ArtinLFunctions.ArtinLSeriesFactorization.SummablePrimeDiscr
public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscrIdentity

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory

open NumberField IsDedekindDomain

open scoped Classical

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace PadicAlgClCondition_2

theorem hasSumGtIdeal_3 (φ : Gal(M/ℚ) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      if ¬ ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
        idealGalNcard (K := ℚ) φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
          (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
      else 0) (∑ σ, φ σ * primeDiscr_2 σ s) := by
  set F : ℕ × ℕ → ℂ := fun pj => ∑ σ, φ σ * primeLog (ZeroFreeHalfPlane.frobeniusWeight M) σ s pj with hArgIdentity
  have hF : HasSum F (∑ σ, φ σ * primeDiscr_2 σ s) :=
    hasSum_sum fun σ _ => (summablePrimeDiscr σ hs).hasSum.mul_left (φ σ)
  set e : HeightOneSpectrum (𝓞 ℚ) × ℕ → ℕ × ℕ :=
    fun vj => (Ideal.absNorm vj.1.asIdeal, vj.2 + 1) with hedef
  have he : Function.Injective e := by
    rintro ⟨v, j⟩ ⟨w, k⟩ h
    simp only [hedef, Prod.mk.injEq] at h
    exact Prod.ext (injectiveGtIdeal h.1) (by simpa using h.2)
  have hzeroImpl : ∀ x ∉ Set.range e, F x = 0 := by
    rintro ⟨p, j⟩ hx
    have hnot : ¬ (p.Prime ∧ 1 ≤ j) := by
      rintro ⟨hp, hj⟩
      obtain ⟨v, hvImpl⟩ := idealEqP_2 hp
      exact hx ⟨(v, j - 1), Prod.ext hvImpl (by simp only [hedef]; omega)⟩
    simp only [hArgIdentity, primeLog, hnot, if_false, mul_zero, Finset.sum_const_zero]
  have h2 := (he.hasSum_iff hzeroImpl).mpr hF
  convert h2 using 1
  funext ⟨v, j⟩
  have hp := idealAbsNorm_8 v
  simp only [Function.comp, hArgIdentity, hedef, primeLog, hp, true_and, le_add_iff_nonneg_left,
    zero_le, if_true]
  push_cast
  simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero,
    zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M
  · simp [hd, ZeroFreeHalfPlane.frobeniusWeight]
  · rw [if_pos hd, ← galIdentity_3 φ v hd (j + 1) (by omega), Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

theorem hasSumGtIdeal_2 (hR : NumberFieldIsGaloisCondition) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
        if ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
          idealGalNcard (K := ℚ) (artinLSeries_3 H ψ) vj.1 (vj.2 + 1) *
            Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
            (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
        else 0) (deriv E s / E s) := by
  obtain ⟨c, hc, -⟩ := hR (IntermediateField.fixedField H) M (galFixedField H ψ)
  have hrc : IdealIsMaximalCondition_2 (galFixedField H ψ) c := hc
  set B : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M} with hBdefImpl
  have hB : B.Finite := heightOneSpectrumDvdDiscr M
  set T := (heightOneSpectrumEqAsIdeal_3 (K := IntermediateField.fixedField H) hB).toFinset with hT
  have hN : ∀ w ∈ T, 2 ≤ Ideal.absNorm w.asIdeal := fun w _ => idealBound_3 w
  have ha : ∀ w ∈ T, ‖c.toFun w.asIdeal‖ ≤ 1 := fun w _ => c.norm_le_one _
  set E₀ := artinLSeries_57 T (fun w => Ideal.absNorm w.asIdeal) (fun w => c.toFun w.asIdeal) with distInProof_12
  refine ⟨E₀, differentiableInProof_13 _ _ _ hN, fun s hs => valueNeZero_254 _ _ _ hN ha hs,
    normLeC_16 _ _ _ hN ha, cLeNorm_2 _ _ _ hN ha, fun s hs => ?_⟩
  have h1 := hasSumGtLog_3 T (fun w => Ideal.absNorm w.asIdeal)
    (fun w => c.toFun w.asIdeal) hN ha (s := s) (by linarith)
  rw [fixedFieldIdentity H ψ]
  convert hasSumGt_2 (fun g => (galFixedField H ψ g : ℂ)) B (s := s)
    (t := deriv E₀ s / E₀ s) ?_ using 1
  · funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M
    · have h' : vj.1 ∈ B := h
      rw [if_pos h, if_pos h']
    · have h' : vj.1 ∉ B := h
      rw [if_neg h, if_neg h']
  have hinj : Function.Injective
      (fun matrixSingle : T × ℕ => ((matrixSingle.1 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H))), matrixSingle.2)) := by
    rintro ⟨⟨w, hw⟩, j⟩ ⟨⟨w', hw'⟩, j'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  refine (hinj.hasSum_iff ?_).mp ?_
  · rintro ⟨w, j⟩ hx
    rw [if_neg]
    intro hw
    exact hx ⟨(⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩, j), rfl⟩
  · convert h1 using 1
    funext ⟨⟨w, hw⟩, j⟩
    have hw' : ∃ v ∈ B, Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 (IntermediateField.fixedField H)))
        w.asIdeal = v.asIdeal := by
      have hw₁ := hw
      rw [hT, Set.Finite.mem_toFinset] at hw₁
      exact hw₁
    simp only [Function.comp]
    rw [if_pos hw', toFunIdentity_2 _ c hrc w (j + 1) (by omega)]

end PadicAlgClCondition_2

open PadicAlgClCondition_2 in
theorem sumEqDeriv (hR : NumberFieldIsGaloisCondition) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → ∑ σ, artinLSeries_3 H ψ σ * primeDiscr_2 σ s =
        -deriv (artinLSeries_6 (artinLSeries_3 H ψ)) s - deriv E s / E s := by
  obtain ⟨E, hE, hE0, hEb, hNormLeMul, submoduleSpanInProof_53⟩ := hasSumGtIdeal_2 hR H ψ
  refine ⟨E, hE, hE0, hEb, hNormLeMul, fun s hs => ?_⟩
  have hsum := (hasSumGtIdeal_3 (artinLSeries_3 H ψ) hs).add (submoduleSpanInProof_53 s hs)
  have hfull : HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      idealGalNcard (K := ℚ) (artinLSeries_3 H ψ) vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)))
      (∑ σ, artinLSeries_3 H ψ σ * primeDiscr_2 σ s + deriv E s / E s) := by
    convert hsum using 1
    funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M <;> simp [h]
  rw [(hasDerivAtHeightOneSpectrum (artinLSeries_3 H ψ) hs).deriv, hfull.tsum_eq]
  ring

theorem mulIdentity_822 (σ τ : Gal(M/ℚ)) (s : ℂ) :
    primeDiscr_2 (τ * σ * τ⁻¹) s = primeDiscr_2 σ s := by
  unfold primeDiscr_2
  congr 1
  funext pj
  unfold primeLog
  split_ifs with h
  · congr 3
    refine Finset.sum_bij' (fun c _ => τ⁻¹ * c * τ) (fun c _ => τ * c * τ⁻¹)
      (fun c hc => ?_) (fun c hc => ?_) (fun c _ => by group) (fun c _ => by group)
      (fun c _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hpowImpl : (τ⁻¹ * c * τ) ^ pj.2 = τ⁻¹ * c ^ pj.2 * τ := by
        simpa using conj_pow (a := τ⁻¹) (b := c) (i := pj.2)
      rw [hpowImpl, hc]
      group
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [conj_pow, hc]
    · rw [← PadicAlgClCondition_2.primeDiscrIdentity (τ⁻¹ * c * τ) τ]
      congr 1
      group
  · rfl

end ArtinLSeries.GalIsDedekindDomainTheory
