module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition2

public section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

private theorem analyticOnNhdGtEval_4 {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (hf : ∀ c, AnalyticOnNhd ℂ (f c) Set.univ)
    (Q : MvPolynomial σ L) :
    AnalyticOnNhd ℂ (fun z => eval₂ i (fun c => f c z) Q) Set.univ := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq =>
    simp only [eval₂_add]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p n hp =>
    simp only [eval₂_mul, eval₂_X]
    exact fun z hz => (hp z hz).mul (hf n z hz)

private theorem evalIdentity_308 {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (Q : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q z = eval₂ i (fun c => f c z) Q :=
  eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q

theorem evalNeEq : ArithmeticAbelianHeightsCondition_74 := by
  intro hAn reflInProof_12 g M τ hτ L _ i Q hQ
  have hClosedBallEqBy := analyticOnNhdGtEval_4 i (fun c z => expInProof_2 M τ z c)
    (fun c => hAn g M τ hτ c) Q
  have hNeInProof : ∃ z, eval₂ i (fun c => expInProof_2 M τ z c) Q ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    apply hQ
    rw [idealMvPolynomial_3, RingHom.mem_ker]
    funext z
    rw [evalIdentity_308]
    exact hcon z
  have hzeroImpl := reflInProof_12 g _ hClosedBallEqBy hNeInProof
  rw [ae_iff]
  simpa using hzeroImpl

end Arithmetic.AbelianHeights
