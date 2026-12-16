module

public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.AnalyticOnNhdGtIoi
public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.AtTopLeRexp
public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.MellinIciIndicator
public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.TendstoAtTop

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem riemannZetaNeZero_2 {σ : ℝ} (hσ : -1 / 2 < σ) :
    riemannZeta ((σ : ℂ) + 1) ≠ 0 := by
  rcases le_or_gt 0 σ with h0 | h0
  · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  · have hc : (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact riemannZetaNeZero (by linarith) (by                  linarith)

end ZeroFreeHalfPlane
