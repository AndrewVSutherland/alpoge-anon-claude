module

public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.TendstoAtTop2
public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.IntegrableOnGtRexp
public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.ValueEqZero

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem analyticAtInProof_25 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hs : 0 ≤ s.re) : AnalyticAt ℂ (riemannZetaInProof h R) s :=
  analyticAtInProof_14 hh hR hR' (by linarith)
    (riemannZeta_ne_zero_of_one_le_re (by simp only [Complex.add_re, Complex.one_re]; linarith))

theorem hREq (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    ((riemannZetaInProof h R 0).re : ℂ) = riemannZetaInProof h R 0 :=
  Complex.ext (by simp) (by simp [valueEqZero_718 hh hR hR' hsum])

theorem dslopeEqIoi (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {L : NNReal} (hL : LipschitzOnWith L iocPrimeExp (Ici 0)) {s : ℂ} (hs : 0 < s.re) :
    dslope (riemannZetaInProof h R) 0 s = ∫ t in Ioi (0 : ℝ),
      ((iocPrimeExp t - (riemannZetaInProof h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hi1 := integrableOnGtExp_2 hL hs
  have hi2Impl : IntegrableOn (fun t : ℝ => (((riemannZetaInProof h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _
  have hfunImpl : (fun t : ℝ => ((iocPrimeExp t - (riemannZetaInProof h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) = fun t : ℝ => (iocPrimeExp t : ℂ) * Complex.exp (-s * t) -
      (((riemannZetaInProof h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
    funext t
    push_cast
    ring
  rw [hfunImpl, integral_sub hi1 hi2Impl, integral_const_mul, ioiIdentity hsum hs,
    ioiIdentity_3 hs, hREq hh hR hR' hsum,
    dslope_of_ne _ hs0, slope_def_module, smul_eq_mul]
  field_simp
  ring

theorem tendstoAtTop_13 (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    Tendsto iocPrimeExp atTop (𝓝 (riemannZetaInProof h R 0).re) := by
  obtain ⟨L, hL⟩ := existsNNRealLipschitzOnWith
  have hG : LipschitzOnWith L (fun t => iocPrimeExp t - (riemannZetaInProof h R 0).re)
      (Ici 0) := by
    intro x hx y hy
    simpa [edist_sub_right] using hL hx hy
  have hF : ContinuousOn (dslope (riemannZetaInProof h R) 0) {s : ℂ | 0 ≤ s.re} := fun s hs =>
    (analyticAtDslope (analyticAtInProof_25 hh hR hR' (by simp))
      (analyticAtInProof_25 hh hR hR' hs)).continuousAt.continuousWithinAt
  have ht := tendstoAtTop_14 hG hF
    (fun s hs => dslopeEqIoi hh hR hR' hsum hL hs)
  simpa using ht.add_const (riemannZetaInProof h R 0).re

end ZeroFreeHalfPlane
