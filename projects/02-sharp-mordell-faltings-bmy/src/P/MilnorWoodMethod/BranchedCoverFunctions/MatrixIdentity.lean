import P.MilnorWoodMethod.CoverReprojections.MvPolynomialGt

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

variable {n : ℕ}

def matrixIdentity_3 (Δ : MvPolynomial (Fin n) ℂ) (ξ : Space n) : ℝ :=
  ‖MvPolynomial.eval ξ Δ‖ / (1 + detIdentity ξ) ^ (Δ.totalDegree + 1)

section Polynomial
variable (Δ : MvPolynomial (Fin n) ℂ) (ξ : Space n)

theorem matrixIdentityNonneg : 0 ≤ matrixIdentity_3 Δ ξ :=
  div_nonneg (norm_nonneg _) (pow_pos (detIdentityPos ξ) _).le

theorem matrixIdentityIffMvPolynomial : 0 < matrixIdentity_3 Δ ξ ↔ MvPolynomial.eval ξ Δ ≠ 0 := by
  rw [matrixIdentity_3, div_pos_iff_of_pos_right (pow_pos (detIdentityPos ξ) _), norm_pos_iff]

theorem matrixIdentityLeMvPolynomial : matrixIdentity_3 Δ ξ ≤ ‖MvPolynomial.eval ξ Δ‖ :=
  div_le_self (norm_nonneg _) (one_le_pow₀ (oneLeDetIdentity ξ))

theorem mvPolynomialEqMatrixIdentity : ‖MvPolynomial.eval ξ Δ‖ = matrixIdentity_3 Δ ξ * (1 + detIdentity ξ) ^ (Δ.totalDegree + 1) :=
  (div_mul_cancel₀ _ (pow_pos (detIdentityPos ξ) _).ne').symm

theorem matrixIdentityIffMvPolynomial_2 (a : ℕ) (t C : ℝ) : matrixIdentity_3 Δ ξ ^ a * t ≤ C ↔
    ‖MvPolynomial.eval ξ Δ‖ ^ a * t ≤ C * (1 + detIdentity ξ) ^ (a * (Δ.totalDegree + 1)) := by
  rw [matrixIdentity_3, div_pow, div_mul_eq_mul_div, ← pow_mul', div_le_iff₀ (pow_pos (detIdentityPos ξ) _)]

theorem matrixIdentityLeK : ∃ K ≥ (1 : ℝ), ∀ ξ, matrixIdentity_3 Δ ξ * (1 + detIdentity ξ) ≤ K := by
  obtain ⟨C, -, hC⟩ := spaceLeDetIdentity Δ
  refine ⟨max C 1, le_max_right _ _, fun ξ => le_trans ?_ (le_max_left _ _)⟩
  have h := hC ξ
  rw [mvPolynomialEqMatrixIdentity, pow_succ', ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (pow_pos (detIdentityPos ξ) _)

theorem matrixIdentityLeK_2 : ∃ K ≥ (1 : ℝ), ∀ ξ, matrixIdentity_3 Δ ξ ≤ K := by
  obtain ⟨K, hK, h⟩ := matrixIdentityLeK Δ
  exact ⟨K, hK, fun ξ => (le_mul_of_one_le_right (matrixIdentityNonneg Δ ξ) (oneLeDetIdentity ξ)).trans (h ξ)⟩

theorem matrixIdentityBound_2 {a b : ℕ} (hab : a ≤ b) : ∃ K ≥ (1 : ℝ), ∀ ξ, matrixIdentity_3 Δ ξ ^ b ≤ K * matrixIdentity_3 Δ ξ ^ a := by
  obtain ⟨K, hK, h⟩ := matrixIdentityLeK_2 Δ
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hab
  refine ⟨K ^ c, one_le_pow₀ hK, fun ξ => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (matrixIdentityNonneg Δ ξ) (h ξ) c) (pow_nonneg (matrixIdentityNonneg Δ ξ) a)

end Polynomial

variable {X : Type} {U : SpaceMvPolynomialIsCoveringMapOnData X n}

theorem logEqTotalDegree {x : X} (hx : MvPolynomial.eval (U.p x) U.Δ ≠ 0) : -Real.log (matrixIdentity_3 U.Δ (U.p x)) =
    (U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  rw [matrixIdentity_3, Real.log_div (norm_ne_zero_iff.2 hx) (pow_pos (detIdentityPos _) _).ne', Real.log_pow, SpaceMvPolynomialIsCoveringMapOnData.α]
  push_cast
  ring

variable [TopologicalSpace X]

theorem arithmeticInProof_120 {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) {a : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, matrixIdentity_3 U.Δ (U.p x) ^ a * ‖f x‖ ≤ C) : U.MvPolynomialEvalCondition_3 f :=
  ⟨hf, a, C, fun x hx => (matrixIdentityIffMvPolynomial_2 _ _ _ _ _).1 (h x hx)⟩

theorem matrixIdentityGt {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.MvPolynomialEvalCondition_3 (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω, matrixIdentity_3 U.Δ (U.p x) ^ a * ‖F i x‖ ≤ C := by
  obtain ⟨a, C, hC, hb⟩ := mvPolynomialGt_9 h
  exact ⟨a, C, hC, fun i x hx => (matrixIdentityIffMvPolynomial_2 _ _ _ _ _).2 (hb i x hx)⟩

theorem matrixIdentityGt_2 (fl : TopologicalSpaceMvPolynomial_4) (hU : U.MvPolynomialEvalCondition) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.MvPolynomialEvalCondition_3 (W i)) (h : ∀ x ∈ U.Ω, 0 < sNeMass W x) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω, matrixIdentity_3 U.Δ (U.p x) ^ a ≤ C * sNeMass W x := by
  obtain ⟨a, C, hC⟩ := fl n X U r W hU hW h
  refine ⟨a, max C 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  have h₁ : matrixIdentity_3 U.Δ (U.p x) ^ a * 1 ≤ C * sNeMass W x := by
    rw [matrixIdentityIffMvPolynomial_2, mul_one, mul_right_comm]
    exact hC x hx
  rw [mul_one] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h x hx).le)

end Arithmetic.MilnorWood.BranchedCoverAnalysis
