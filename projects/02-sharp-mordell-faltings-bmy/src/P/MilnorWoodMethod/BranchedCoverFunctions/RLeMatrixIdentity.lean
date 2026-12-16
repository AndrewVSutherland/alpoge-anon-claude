import P.MilnorWoodMethod.BranchedCoverFunctions.ProdEqMvPolynomial
import P.MilnorWoodMethod.BranchedCoverFunctions.MatrixIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

variable {n : ℕ}

theorem ballNeMatrixIdentity (completionIdentity : FilterExpCondition_3) (Δ : MvPolynomial (Fin n) ℂ) : ∃ c > (0 : ℝ), ∃ K > (0 : ℝ),
    ∀ ξ, ∀ ζ ∈ ball ξ (c * matrixIdentity_3 Δ ξ), MvPolynomial.eval ζ Δ ≠ 0 ∧ matrixIdentity_3 Δ ξ ≤ K * matrixIdentity_3 Δ ζ := by
  obtain ⟨c, hc, h⟩ := completionIdentity n Δ
  refine ⟨c, hc, 2 * (2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1), by positivity, fun ξ ζ hζ => ?_⟩
  obtain ⟨h₁, h₂⟩ := h ξ
  have hξ := detIdentityPos ξ
  have hζ' := detIdentityPos ζ
  have hpos : 0 < matrixIdentity_3 Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball hζ)
  have hΔ : 0 < ‖MvPolynomial.eval ξ Δ‖ := norm_pos_iff.2 ((matrixIdentityIffMvPolynomial Δ ξ).1 hpos)
  have hr : c * matrixIdentity_3 Δ ξ ≤ c * ‖MvPolynomial.eval ξ Δ‖ / (1 + detIdentity ξ) ^ Δ.totalDegree := by
    rw [mul_div_assoc, matrixIdentity_3]
    gcongr
    · exact oneLeDetIdentity ξ
    · exact Nat.le_succ _
  have honeImpl : ‖ζ - ξ‖ ≤ 1 :=
    ((mem_ball_iff_norm.1 hζ).le.trans hr).trans ((div_le_one (by positivity)).2 h₁)
  have hExpBound_9 : ‖MvPolynomial.eval ξ Δ‖ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ := by
    have h₃ := h₂ ζ (ball_subset_closedBall (ball_subset_ball hr hζ))
    have h₄ := norm_sub_norm_le (MvPolynomial.eval ξ Δ) (MvPolynomial.eval ζ Δ)
    rw [norm_sub_rev] at h₄
    linarith
  refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
  have hw := pow_le_pow_left₀ hζ'.le (detIdentityLeCard_4 honeImpl) (Δ.totalDegree + 1)
  rw [mul_pow] at hw
  rw [matrixIdentity_3, matrixIdentity_3, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ * ((2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1) *
        (1 + detIdentity ξ) ^ (Δ.totalDegree + 1)) := by gcongr
    _ = _ := by ring

theorem rLeMatrixIdentity (sh : FderivMvPolynomialCondition) (completionIdentity : FilterExpCondition_3) {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n}
    (hU : U.MvPolynomialEvalCondition) {ι : Type*} [Finite ι] {F : ι → X → ℂ} (hF : ∀ i, U.MvPolynomialEvalCondition_3 (F i)) :
    ∃ a : ℕ, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ξ r σ, U.IsOpenDifferentiableOnCondition (ball ξ r) σ → r ≤ c * matrixIdentity_3 U.Δ ξ →
      ∀ i, ∀ ζ ∈ ball ξ r, matrixIdentity_3 U.Δ ξ ^ a * ‖F i (σ ζ) - F i (σ ξ)‖ ≤ C * ‖ζ - ξ‖ := by
  obtain ⟨c, hc, K, hK, hcKImpl⟩ := ballNeMatrixIdentity completionIdentity U.Δ
  obtain ⟨b, C, hC, hb⟩ := matrixIdentityGt hF
  refine ⟨b + 1, c, hc, 2 * (K ^ b * C) / c, by positivity, fun ξ r σ hσ hr i ζ hζ => ?_⟩
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  have hs : ball ξ r ⊆ ball ξ (c * matrixIdentity_3 U.Δ ξ) := ball_subset_ball hr
  have hρ : 0 < matrixIdentity_3 U.Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball (hs hζ))
  obtain ⟨hMem_42, hCardEqLeAddRight⟩ := hσ.2.2 ξ hξ
  obtain ⟨τ, hτ, e⟩ := xIdentity_88 sh hU isOpen_ball (convex_ball ξ (c * matrixIdentity_3 U.Δ ξ))
    (fun z hz => (hcKImpl ξ z hz).1) hMem_42 (hCardEqLeAddRight.symm ▸ hs hξ)
  rw [hCardEqLeAddRight] at e
  have heq : EqOn τ σ (ball ξ r) :=
    eqOnInProof sh hU (hOMono hτ isOpen_ball hs) hσ (convex_ball ξ r).isPreconnected hξ e
  have hbdImpl : ∀ z ∈ ball ξ (c * matrixIdentity_3 U.Δ ξ), matrixIdentity_3 U.Δ ξ ^ b * ‖F i (τ z)‖ ≤ K ^ b * C := fun z hz => by
    have h₁ := hb i (τ z) (hτ.2.2 z hz).1
    rw [(hτ.2.2 z hz).2] at h₁
    calc _ ≤ (K * matrixIdentity_3 U.Δ z) ^ b * ‖F i (τ z)‖ := by gcongr; exact (hcKImpl ξ z hz).2
      _ = K ^ b * (matrixIdentity_3 U.Δ z ^ b * ‖F i (τ z)‖) := by ring
      _ ≤ _ := by gcongr
  have hmaps : MapsTo (F i ∘ τ) (ball ξ (c * matrixIdentity_3 U.Δ ξ))
      (closedBall ((F i ∘ τ) ξ) (2 * (K ^ b * C) / matrixIdentity_3 U.Δ ξ ^ b)) := fun z hz => by
    rw [mem_closedBall_iff_norm, le_div_iff₀' (by positivity)]
    calc _ ≤ matrixIdentity_3 U.Δ ξ ^ b * (‖F i (τ z)‖ + ‖F i (τ ξ)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith [hbdImpl z hz, hbdImpl ξ (hs hξ)]
  have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF i).1 _ _ hτ) hmaps (hs hζ)
  simp only [Function.comp_apply, dist_eq_norm, heq hζ, e] at key
  calc _ ≤ matrixIdentity_3 U.Δ ξ ^ (b + 1) * (2 * (K ^ b * C) / matrixIdentity_3 U.Δ ξ ^ b / (c * matrixIdentity_3 U.Δ ξ) * ‖ζ - ξ‖) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end Arithmetic.MilnorWood.BranchedCoverAnalysis
