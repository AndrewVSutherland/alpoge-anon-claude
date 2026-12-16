import Mathlib

namespace DeductionImpl

namespace SchemeSettingImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem isOpenIsOpenComplSingletonEq {F G : ℂ → ℂ} {a : ℂ}
    (hF : DifferentiableOn ℂ F {a}ᶜ) (hG : DifferentiableOn ℂ G {a}ᶜ)
    (h : ∀ s : ℂ, 1 < s.re → F s = G s) {s : ℂ} (hs : s ≠ a) : F s = G s := by
  have hU : IsOpen ({a}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({a}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) a).isPreconnected
  set z₀ : ℂ := ((max a.re 1 + 1 : ℝ) : ℂ) with hz₀
  have hMaxIdentity_43 : z₀.re = max a.re 1 + 1 := by simp [hz₀]
  have hLeMaxRightIdentity_41 : 1 < z₀.re := by rw [hMaxIdentity_43]; linarith [le_max_right a.re 1]
  have hByIdentity_798 : z₀ ∈ ({a}ᶜ : Set ℂ) := by
    intro hmem
    have he : z₀ = a := hmem
    have : z₀.re = a.re := by rw [he]
    rw [hMaxIdentity_43] at this
    linarith [le_max_left a.re 1]
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have logHeightLeFinrank : F =ᶠ[nhds z₀] G := Filter.eventually_of_mem (hopen.mem_nhds hLeMaxRightIdentity_41) (fun w hw => h w hw)
  exact (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hU) hconn hByIdentity_798 logHeightLeFinrank hs

theorem isOpenIsOpenLtEq_2 {F G : ℂ → ℂ} {σ : ℝ}
    (hF : DifferentiableOn ℂ F {s : ℂ | σ < s.re}) (hG : DifferentiableOn ℂ G {s : ℂ | σ < s.re})
    (h : ∀ s : ℂ, 1 < s.re → F s = G s) {s : ℂ} (hs : σ < s.re) : F s = G s := by
  have hU : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {w : ℂ | σ < w.re} := (convex_halfSpace_re_gt σ).isPreconnected
  set z₀ : ℂ := ((max σ 1 + 1 : ℝ) : ℂ) with hz₀
  have hMaxIdentity_43 : z₀.re = max σ 1 + 1 := by simp [hz₀]
  have hLeMaxRightIdentity_41 : 1 < z₀.re := by rw [hMaxIdentity_43]; linarith [le_max_right σ 1]
  have hByIdentity_208 : z₀ ∈ {w : ℂ | σ < w.re} := by
    show σ < z₀.re
    rw [hMaxIdentity_43]; linarith [le_max_left σ 1]
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have logHeightLeFinrank : F =ᶠ[nhds z₀] G := Filter.eventually_of_mem (hopen.mem_nhds hLeMaxRightIdentity_41) (fun w hw => h w hw)
  exact (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hU) hconn hByIdentity_208 logHeightLeFinrank hs

end SchemeSettingImpl

end DeductionImpl
