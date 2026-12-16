module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiEqPrimes2
public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.ArithmeticFunctionVonMangoldt

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology

open Set

noncomputable def derivRiemannZeta (h R : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = 1 then R 1 - h 1 else -deriv riemannZeta w / riemannZeta w - 1 / (w - 1) - h w

noncomputable def riemannZetaInProof (h R : ℂ → ℂ) (s : ℂ) : ℂ :=
  (derivRiemannZeta h R (s + 1) - s - 2) / (s + 1) ^ 2

variable {h R : ℂ → ℂ}

theorem analyticAtInProof_50 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    {w : ℂ} (hw1 : w ≠ 1) (hreImpl : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (derivRiemannZeta h R) w := by
  have logHeightLeFinrank : (fun z : ℂ => -(deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) - h z)
      =ᶠ[𝓝 w] derivRiemannZeta h R := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw1] with z hz1Impl
    have hz1' : z ≠ 1 := hz1Impl
    simp only [derivRiemannZeta, hz1', ↓reduceIte, neg_div]
  refine AnalyticAt.congr ?_ logHeightLeFinrank
  have h1 := analyticAtGtDeriv hw1 hz
  have h2 : AnalyticAt ℂ (fun z : ℂ => 1 / (z - 1)) w :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1)
  exact (h1.neg.sub h2).sub (hh w hreImpl)

theorem analyticAtInProof_59 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w) :
    AnalyticAt ℂ (derivRiemannZeta h R) 1 := by
  have logHeightLeFinrank : (fun w : ℂ => R w - h w) =ᶠ[𝓝 1] derivRiemannZeta h R := by
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [hR', self_mem_nhdsWithin] with w hw hw1
      have hw1Impl : w ≠ 1 := hw1
      simp only [derivRiemannZeta, hw1Impl, ↓reduceIte]
      rw [hw]
      ring
    · simp [derivRiemannZeta]
  exact (hR.sub (hh 1 (by norm_num))).congr logHeightLeFinrank

theorem analyticAtInProof_65 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {w : ℂ} (hreImpl : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (derivRiemannZeta h R) w := by
  by_cases hw1 : w = 1
  · subst hw1
    exact analyticAtInProof_59 hh hR hR'
  · exact analyticAtInProof_50 hh hw1 hreImpl hz

theorem primesEqAdd
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {w : ℂ} (hw : 1 < w.re) :
    ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) = 1 / (w - 1) + derivRiemannZeta h R w := by
  have hw1 : w ≠ 1 := by
    rintro rfl
    norm_num at hw
  simp only [derivRiemannZeta, hw1, ↓reduceIte]
  rw [hsum w hw]
  ring

theorem analyticAtInProof_14 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hreImpl : -1 / 2 < s.re) (hz : riemannZeta (s + 1) ≠ 0) :
    AnalyticAt ℂ (riemannZetaInProof h R) s := by
  have hByIdentity_7 : 1 / 2 < (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hs1 : (s + 1) ^ 2 ≠ 0 := by
    refine pow_ne_zero _ fun h0 => ?_
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hQ : AnalyticAt ℂ (fun z : ℂ => derivRiemannZeta h R (z + 1)) s :=
    AnalyticAt.comp (g := derivRiemannZeta h R) (f := fun z : ℂ => z + 1) (x := s)
      (analyticAtInProof_65 hh hR hR' hByIdentity_7 hz) (analyticAt_id.add analyticAt_const)
  exact ((hQ.sub analyticAt_id).sub analyticAt_const).div
    ((analyticAt_id.add analyticAt_const).pow 2) hs1

end ZeroFreeHalfPlane
