import P.MilnorWoodMethod.BranchedCoverFunctions.MatrixIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace LiouvillePowNonnegTheory

private def idealMvPolynomial_65 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (g : X → ℝ) : Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    matrixIdentity_3 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x}
  zero_mem' := ⟨0, 0, fun x _ => by simp⟩
  add_mem' := by
    rintro Q Q' ⟨a, C, h⟩ ⟨a', C', h'⟩
    obtain ⟨K, hK, k⟩ := matrixIdentityBound_2 U.Δ (Nat.le_add_right a a')
    obtain ⟨K', hK', k'⟩ := matrixIdentityBound_2 U.Δ (Nat.le_add_left a' a)
    refine ⟨a + a', K * C + K' * C', fun x hx => ?_⟩
    have h₀ := pow_nonneg (matrixIdentityNonneg U.Δ (U.p x)) (a + a')
    calc _ ≤ matrixIdentity_3 U.Δ (U.p x) ^ (a + a') *
          (‖MvPolynomial.eval (U.p x) Q‖ + ‖MvPolynomial.eval (U.p x) Q'‖) := by
          rw [map_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h₀
      _ ≤ K * matrixIdentity_3 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ +
          K' * matrixIdentity_3 U.Δ (U.p x) ^ a' * ‖MvPolynomial.eval (U.p x) Q'‖ := by
          rw [mul_add]; gcongr; exacts [k _, k' _]
      _ ≤ K * (C * g x) + K' * (C' * g x) := by
          rw [mul_assoc, mul_assoc]; gcongr K * ?_ + K' * ?_; exacts [h x hx, h' x hx]
      _ = _ := by ring
  smul_mem' := by
    rintro P Q ⟨a, C, h⟩
    obtain ⟨B, hB, b⟩ := spaceLeDetIdentity P
    obtain ⟨K, hK, k⟩ := matrixIdentityLeK U.Δ
    refine ⟨a + P.totalDegree, B * K ^ P.totalDegree * C, fun x hx => ?_⟩
    have h₀ := matrixIdentityNonneg U.Δ (U.p x)
    have h₁ := (detIdentityPos (U.p x)).le
    calc _ = matrixIdentity_3 U.Δ (U.p x) ^ P.totalDegree * ‖MvPolynomial.eval (U.p x) P‖ *
          (matrixIdentity_3 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by
          rw [smul_eq_mul, map_mul, norm_mul]; ring
      _ ≤ matrixIdentity_3 U.Δ (U.p x) ^ P.totalDegree * (B * (1 + detIdentity (U.p x)) ^ P.totalDegree) *
          (matrixIdentity_3 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by gcongr; exact b _
      _ = B * (matrixIdentity_3 U.Δ (U.p x) * (1 + detIdentity (U.p x))) ^ P.totalDegree *
          (matrixIdentity_3 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by rw [mul_pow]; ring
      _ ≤ B * K ^ P.totalDegree * (C * g x) := by gcongr B * ?_ ^ _ * ?_; exacts [k _, h x hx]
      _ = _ := by ring

theorem matrixIdentityLeMul {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) {g : X → ℝ}
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ),
      MvPolynomial.eval ξ Q ≠ 0 ∧ ∀ x ∈ U.Ω, matrixIdentity_3 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x) :
    ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω, matrixIdentity_3 U.Δ (U.p x) ^ a ≤ C * g x := by
  have hΔ : U.Δ ∈ (idealMvPolynomial_65 U g).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro ξ hξ
    by_contra hNeInProof
    obtain ⟨Q, a, C, hQ, hC⟩ := h ξ hNeInProof
    exact hQ (hξ Q ⟨a, C, hC⟩)
  obtain ⟨k, a, C, hC⟩ := hΔ
  refine ⟨a + k, C, fun x hx => le_trans ?_ (hC x hx)⟩
  have h₀ := matrixIdentityNonneg U.Δ (U.p x)
  rw [pow_add, map_pow, norm_pow]
  gcongr
  exact matrixIdentityLeMvPolynomial _ _

end LiouvillePowNonnegTheory

end Arithmetic.MilnorWood.BranchedCoverAnalysis
