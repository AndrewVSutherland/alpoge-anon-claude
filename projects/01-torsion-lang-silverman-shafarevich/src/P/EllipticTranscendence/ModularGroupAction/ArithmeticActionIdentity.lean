import Mathlib
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem normLtOne_20 {u : ℂ} (hu : u ∈ HsInProof) : ‖eeImpl u‖ < 1 := by
  rw [normEqExp, ← Real.exp_zero]
  have h : 0 < u.im := hu
  exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])

theorem ballMembership_2 {u : ℂ} (hu : u ∈ HsInProof) : eeImpl u ∈ ball (0 : ℂ) 1 := by
  simpa [mem_ball, dist_zero_right] using normLtOne_20 hu

theorem ballMembershipMulNonnegLe {n : ℕ} (P : cardCharZero n) {u : ℂ} (hu : u ∈ HsInProof) (k : Fin n) :
    P.y0Impl ≤ (P.β u k).im := by
  have h1 := P.hBallBound k (eeImpl u) (ballMembership_2 hu)
  have h2 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hu)
  simp only [cardCharZero.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, add_zero]
  linarith

theorem ltOfLtOfLeMem {n : ℕ} (P : cardCharZero n) {u : ℂ} (hu : u ∈ HsInProof) (k : Fin n) : P.β u k ∈ HsInProof :=
  lt_of_lt_of_le P.hValuePos_16 (ballMembershipMulNonnegLe P hu k)

theorem algebraMapEqUpperHalfPlane (γ : SL(2, ℤ)) (τ : ℍ) : algebraMapInProof_7 γ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
  rw [coe_specialLinearGroup_apply]
  simp [algebraMapInProof_7]

theorem algebraMapIdentity_160 (hJ1 : LamAlgebraicNumbersCondition) (γ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ HsInProof) : upperHalfPlaneOfComplex (algebraMapInProof_7 γ w) = upperHalfPlaneOfComplex w := by
  let τ : ℍ := ⟨w, hw⟩
  have hτ : (τ : ℂ) = w := rfl
  have h := algebraMapEqUpperHalfPlane γ τ
  rw [hτ] at h
  rw [h, unfoldUpperHalfPlaneEq, (hJ1.2.1 γ τ).1, ← unfoldUpperHalfPlaneEq, hτ]

theorem arithmeticActionIdentity_47 (hJ1 : LamAlgebraicNumbersCondition) {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : ∀ k, z k ∈ HsInProof) :
    ballInProof (arithmeticActionImpl γ z) = ballInProof z := by
  funext k
  exact algebraMapIdentity_160 hJ1 (γ k) (hz k)

end JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory
