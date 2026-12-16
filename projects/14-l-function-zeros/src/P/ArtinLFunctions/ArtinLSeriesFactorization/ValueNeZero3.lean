module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.ArtinLSeriesCondition
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ArtinLSeriesEqOne
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ExpEqDedekindZeta2
public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.MellinIciIndicator

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition

open NumberField

private theorem idealEqRingOfIntegersEquiv_2 (a : 𝓞 ℚ) :
    Ideal.absNorm (Ideal.span {a}) = (Rat.ringOfIntegersEquiv a).natAbs := by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  have ha : ((Rat.ringOfIntegersEquiv a : ℤ) : 𝓞 ℚ) = a := by
    have h := map_intCast Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv a)
    rw [Int.cast_id, RingEquiv.symm_apply_apply] at h
    exact h.symm
  calc Algebra.norm ℤ a
      = Algebra.norm ℤ (algebraMap ℤ (𝓞 ℚ) (Rat.ringOfIntegersEquiv a)) := by simp [ha]
    _ = Rat.ringOfIntegersEquiv a ^ Module.finrank ℤ (𝓞 ℚ) := Algebra.norm_algebraMap _
    _ = Rat.ringOfIntegersEquiv a := by
        rw [NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem cardEqOne_6 {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  haveI : IsPrincipalIdealRing (𝓞 ℚ) := classNumber_eq_one_iff.mp Rat.classNumber_eq
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun I J => Subtype.ext ?_⟩, ⟨⟨Ideal.span {(n : 𝓞 ℚ)}, ?_⟩⟩⟩
  · obtain ⟨I, hI⟩ := I
    obtain ⟨J, hJImpl⟩ := J
    simp only
    rw [← Submodule.IsPrincipal.span_singleton_generator I,
      ← Submodule.IsPrincipal.span_singleton_generator J] at *
    rw [idealEqRingOfIntegersEquiv_2] at hI hJImpl
    rcases Int.natAbs_eq_natAbs_iff.mp (hI.trans hJImpl.symm) with h | h
    · rw [Rat.ringOfIntegersEquiv.injective h]
    · have h' : Submodule.IsPrincipal.generator I = -Submodule.IsPrincipal.generator J :=
        Rat.ringOfIntegersEquiv.injective (by rw [h, map_neg])
      rw [h']
      exact Ideal.span_singleton_neg _
  · rw [idealEqRingOfIntegersEquiv_2, map_natCast, Int.natAbs_natCast]

private theorem dedekindZetaEqRiemannZeta {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, dedekindZeta]
  refine LSeries_congr (fun {n} hn => ?_) s
  simp only [cardEqOne_6 hn, Nat.cast_one, Pi.one_apply]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem valueNeZero_270 (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hSubIdentity_3 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ artinLSeries_14 (1 : (⊤ : Subgroup Gal(M/ℚ)) →* ℂˣ) *
      Complex.exp (artinLSeries_6 (artinLSeries_3 (⊤ : Subgroup Gal(M/ℚ)) 1) s)) :
    F (1 / 2) ≠ 0 := by
  have hG : ∀ s : ℂ, 1 < s.re → F s = (s - 1) * riemannZeta s := by
    intro s hs
    have h1 : artinLSeries_14 (1 : (⊤ : Subgroup Gal(M/ℚ)) →* ℂˣ) = 1 := by simp [artinLSeries_14]
    have h2 : artinLSeries_3 (⊤ : Subgroup Gal(M/ℚ)) 1 = fun _ => (1 : ℂ) := funext subgroupEqOne
    rw [hSubIdentity_3 s hs, h1, pow_one, h2, ArtinLSeries.GalIsDedekindDomainTheory.expEqDedekindZeta (K := ℚ) (L := M) hs,
      dedekindZetaEqRiemannZeta hs]
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp) 1).isPreconnected
  have hFa : AnalyticOnNhd ℂ F ({1}ᶜ : Set ℂ) :=
    hF.differentiableOn.analyticOnNhd isOpen_compl_singleton
  have hPolynomialEqZero_2 : AnalyticOnNhd ℂ (fun s => (s - 1) * riemannZeta s) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd (fun s hs => ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hs))).differentiableWithinAt)
      isOpen_compl_singleton
  have h2U : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  have logHeightLeFinrank : F =ᶠ[nhds (2 : ℂ)] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    exact hG s hs
  have heq := hFa.eqOn_of_preconnected_of_eventuallyEq hPolynomialEqZero_2 hU h2U logHeightLeFinrank
  have hExpBound_9 : (1 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  rw [heq hExpBound_9]
  have hz : riemannZeta ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
    ZeroFreeHalfPlane.riemannZetaNeZero (by norm_num) (by norm_num)
  refine mul_ne_zero (by norm_num) ?_
  simpa using hz

end ArtinLSeries.FiniteDimensionalSubalgebraCondition
