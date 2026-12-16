import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal
import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights5

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.SchemeSettingImpl
open Arithmetic.AbelianHeights MvPolynomial

theorem continuousInProof_4 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 F p.1 p.2 := by
  simp only [mvPolynomialInProof_21, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finset_sum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

theorem subgroupSubDep : SubmoduleMatrixSpanBoundCondition := by
  intro differentiableAtGtTop κ _ P h n A hP hA htrImpl hclImpl zeroLocusInProof x hx hxh
  obtain ⟨d, 𝒢, hG⟩ := isPrimeGinj κ P hP h fun hh => hxh (hx h hh)
  obtain ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2, -, liftExistsNatGe, impLieMem, subDep_3, finrankPosTransLe⟩ := id hG
  have hAZ : A ⊆ zeroLocus ℂ P := fun a ha p hp => by rw [← hA] at hp; exact hp a ha
  have hd : d ≤ n := by
    by_contra hc
    have hle : n + 1 ≤ d := by omega
    obtain ⟨R, hR, hm⟩ := htrImpl fun i => 𝒢.coord (Fin.castLE hle i)
    refine subgroupInProof_2 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) (by rw [aeval_rename]; exact hm)
    exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  have hconn : IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0}) := by
    have h1 := (hconnReplace evalMvPolynomial_2 hdiffHbound
      d 𝒢.eqn 𝒢.metricStrictBound g1 g2 continuousLinearMapInProof finrankPosTransLe).isPreconnected.image
      (fun p i => mvPolynomialInProof_21 (𝒢.polynomialMvPolynomial_4 i) p.1 p.2 / eval p.1 𝒢.metricStrictBound)
      (continuousOn_pi.2 fun i => (continuousInProof_4 _).continuousOn.div
        ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1)
    have hinv : ∀ y ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound ≠ 0 →
        (fun i => mvPolynomialInProof_21 (𝒢.polynomialMvPolynomial_4 i) (𝒢.imLmEqReLm y) (eval y 𝒢.sep) / eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound) = y :=
      fun y hy h0 => funext fun i => by rw [← (impLieMem y hy h0).2 i, mul_div_cancel_left₀ _ h0]
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨hy, h0⟩
      exact ⟨(𝒢.imLmEqReLm y, eval y 𝒢.sep), ⟨h0, liftExistsNatGe y hy⟩, hinv y hy h0⟩
    · rintro ⟨⟨s, u⟩, ⟨h0, hu⟩, rfl⟩
      obtain ⟨y, hy, rfl, rfl⟩ := subDep_3 s u h0 hu
      simp only [hinv y hy h0]
      exact ⟨hy, h0⟩
  have hopen : ∀ y ∈ A, eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound ≠ 0 → y ∈ interior (A ∪ (zeroLocus ℂ P)ᶜ) := by
    intro y hy h0
    obtain ⟨Φ, r, hr, rfl, hΦ, hinj, hm⟩ := zeroLocusInProof y hy (impLieMem y (hAZ hy) h0).1
    obtain ⟨O, hO, hsub⟩ := hpresHdisc κ P h d 𝒢 hG (Fin n → ℂ) (by simpa using hd) Φ _ 0
      Metric.isOpen_ball (Metric.mem_ball_self hr) (differentiableAtGtTop n κ Φ _ Metric.isOpen_ball hΦ) hinj
      (fun w hw => hAZ (hm w hw)) h0
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hO fun z hz => ?_)
    by_cases hz' : z ∈ zeroLocus ℂ P
    · obtain ⟨w, hw, rfl⟩ := hsub ⟨hz', hz⟩
      exact Or.inl (hm w hw)
    · exact Or.inr hz'
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ A, eval (𝒢.imLmEqReLm a) 𝒢.metricStrictBound ≠ 0 := by
    by_contra hc
    push Not at hc
    refine subgroupInProof_2 𝒢.metricStrictBound continuousLinearMapInProof ?_
    rw [← hA]
    intro a ha
    rw [← hc a ha, ← AlgHom.comp_apply, comp_aeval]
    rfl
  have hsub : zeroLocus ℂ P ∩ {x | eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0} ⊆ closure A := by
    intro y hy
    by_contra hc
    obtain ⟨z, hz, z1Impl, z2Impl⟩ := hconn _ (closure A)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases hz' : z ∈ closure A
        · exact Or.inl (hopen z (hclImpl z hz' (impLieMem z hz.1 hz.2).1) hz.2)
        · exact Or.inr hz')
      ⟨a, ⟨hAZ ha, ha0⟩, hopen a ha ha0⟩ ⟨y, hy, hc⟩
    exact z2Impl (subset_closure ((interior_subset z1Impl).resolve_right fun hn => hn hz.1))
  exact hclImpl x (closure_minimal hsub isClosed_closure (hliftZeroLocus κ P h d 𝒢 hP hG hx)) hxh

end SiegelModularVarieties.SchemeSettingImpl
