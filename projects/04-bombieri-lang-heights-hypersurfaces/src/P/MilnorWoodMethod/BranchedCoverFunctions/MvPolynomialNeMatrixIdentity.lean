import P.MilnorWoodMethod.BranchedCoverFunctions.ProdEqMvPolynomial
import P.MilnorWoodMethod.BranchedCoverFunctions.MatrixIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace LiouvillePowNonnegTheory

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}

theorem mvPolynomialNeMatrixIdentity (sh : FderivMvPolynomialCondition) (li : Liouville) (hU : U.MvPolynomialEvalCondition) {f : X → ℂ} (hf : U.MvPolynomialEvalCondition_3 f) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ), ∃ C > (0 : ℝ),
      (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ x ∈ U.detLogIff ξ, f x ≠ 0) → MvPolynomial.eval ξ Q ≠ 0) ∧
      ∀ x ∈ U.Ω, matrixIdentity_3 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * ‖f x‖ := by
  obtain ⟨differentiableAtGtTop, a, C₀, hC₀⟩ := hf
  set m := a * (U.Δ.totalDegree + 1)
  set F : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ a * f x with hF
  have hC : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
  set C := max C₀ 1
  have hIntermediateFieldIdentity_3 : ∀ x ∈ U.Ω, ‖F x‖ ≤ C * (1 + detIdentity (U.p x)) ^ m := fun x hx => by
    rw [hF, norm_mul, norm_pow]
    exact (hC₀ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos (detIdentityPos _) _).le)
  obtain ⟨Q, hQ⟩ := prodEqMvPolynomial sh li hU (hfMulApply (powApplyMulPow (analyticOnNhdGtEval U.Δ) a) differentiableAtGtTop) hIntermediateFieldIdentity_3
  obtain ⟨C', hC', hΔ⟩ := spaceLeDetIdentity U.Δ
  obtain ⟨K, hK, hKle⟩ := matrixIdentityLeK U.Δ
  refine ⟨Q, m * U.asIdealEqP + U.Δ.totalDegree * a, K ^ (m * U.asIdealEqP + U.Δ.totalDegree * a) * (C ^ U.asIdealEqP * C' ^ a),
    by positivity, fun ξ hξ hNeInProof => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hb⟩ := ballMembership sh hU hξ
    have hbij := hb ξ (mem_ball_self hr)
    rw [← hQ ξ hξ, prodIdentity_18 hbij]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have hi := hbij.mapsTo (mem_univ i)
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 _ hi.1)) (hNeInProof _ hi)
  · have hξ := hU.2.1 x hx
    obtain ⟨r, hr, σ, -, -, hb⟩ := ballMembership sh hU hξ
    have hbij := hb _ (mem_ball_self hr)
    obtain ⟨j, -, hj⟩ := hbij.surjOn (show x ∈ U.detLogIff (U.p x) from ⟨hx, rfl⟩)
    set T := 1 + detIdentity (U.p x)
    have hT : 1 ≤ T := oneLeDetIdentity _
    have hB : 1 ≤ C * T ^ m := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hT)
    have hrestImpl : ∏ i ∈ Finset.univ.erase j, ‖F (σ i (U.p x))‖ ≤ (C * T ^ m) ^ U.asIdealEqP := by
      refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (g := fun _ => C * T ^ m) fun i _ => ?_).trans ?_
      · have hi := hbij.mapsTo (mem_univ i)
        have := hIntermediateFieldIdentity_3 _ hi.1
        rwa [show U.p (σ i (U.p x)) = U.p x from hi.2] at this
      · rw [Finset.prod_const]
        exact pow_le_pow_right₀ hB ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)
    have hleInProof : ‖MvPolynomial.eval (U.p x) Q‖ ≤ (C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.asIdealEqP := by
      rw [← hQ _ hξ, prodIdentity_18 hbij, norm_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), show σ j (U.p x) = x from hj]
      refine mul_le_mul ?_ hrestImpl (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hΔ _) _) (norm_nonneg _)
    have hρ := matrixIdentityNonneg U.Δ (U.p x)
    calc matrixIdentity_3 U.Δ (U.p x) ^ (m * U.asIdealEqP + U.Δ.totalDegree * a) * ‖MvPolynomial.eval (U.p x) Q‖
        ≤ matrixIdentity_3 U.Δ (U.p x) ^ (m * U.asIdealEqP + U.Δ.totalDegree * a) *
          ((C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.asIdealEqP) :=
          mul_le_mul_of_nonneg_left hleInProof (pow_nonneg hρ _)
      _ = (matrixIdentity_3 U.Δ (U.p x) * T) ^ (m * U.asIdealEqP + U.Δ.totalDegree * a) * (C ^ U.asIdealEqP * C' ^ a * ‖f x‖) := by
          simp only [mul_pow, pow_add, pow_mul]; ring
      _ ≤ K ^ (m * U.asIdealEqP + U.Δ.totalDegree * a) * (C ^ U.asIdealEqP * C' ^ a * ‖f x‖) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hKle _) _) (by positivity)
      _ = _ := by ring

end LiouvillePowNonnegTheory

end Arithmetic.MilnorWood.BranchedCoverAnalysis
