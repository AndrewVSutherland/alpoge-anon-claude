import P.MilnorWoodMethod.BranchedCoverFunctions.MatrixIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace VolumePiBallVolumeBallTheory

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}

private def BallMatrixIdentityCondition (U : SpaceMvPolynomialIsCoveringMapOnData X n) (a : ℕ) (φ : X → ℝ) : Prop := ∃ c > (0 : ℝ), ∃ M : ℝ,
  ∀ ξ r σ, U.IsOpenDifferentiableOnCondition (ball ξ r) σ → r ≤ c * matrixIdentity_3 U.Δ ξ ^ a → ∀ ζ ∈ ball ξ r, |φ (σ ζ) - φ (σ ξ)| ≤ M

private theorem BallMatrixIdentityCondition.mono {a b : ℕ} {φ : X → ℝ} (h : BallMatrixIdentityCondition U a φ) (hab : a ≤ b) : BallMatrixIdentityCondition U b φ := by
  obtain ⟨c, hc, M, h⟩ := h
  obtain ⟨K, hK, hle⟩ := matrixIdentityBound_2 U.Δ hab
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨c / K, by positivity, M, fun ξ r σ hσ hr => h ξ r σ hσ (hr.trans ?_)⟩
  calc c / K * matrixIdentity_3 U.Δ ξ ^ b ≤ c / K * (K * matrixIdentity_3 U.Δ ξ ^ a) := by
        gcongr
        exact hle ξ
    _ = _ := by field_simp

private theorem onePos_6 (a : ℕ) : BallMatrixIdentityCondition U a 0 := ⟨1, one_pos, 0, fun _ _ _ _ _ _ _ => by simp⟩

private theorem BallMatrixIdentityCondition.add {a : ℕ} {φ ψ : X → ℝ} (h : BallMatrixIdentityCondition U a φ) (h' : BallMatrixIdentityCondition U a ψ) :
    BallMatrixIdentityCondition U a (φ + ψ) := by
  obtain ⟨c, hc, M, h⟩ := h
  obtain ⟨c', hc', M', h'⟩ := h'
  refine ⟨min c c', lt_min hc hc', M + M', fun ξ r σ hσ hr ζ hζ => ?_⟩
  have h0 : 0 ≤ matrixIdentity_3 U.Δ ξ ^ a := pow_nonneg (matrixIdentityNonneg _ _) _
  have h1 := h ξ r σ hσ (hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h0)) ζ hζ
  have h2 := h' ξ r σ hσ (hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h0)) ζ hζ
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem BallMatrixIdentityCondition.smul {a : ℕ} {φ : X → ℝ} (h : BallMatrixIdentityCondition U a φ) (t : ℝ) : BallMatrixIdentityCondition U a (t • φ) := by
  obtain ⟨c, hc, M, h⟩ := h
  refine ⟨c, hc, |t| * M, fun ξ r σ hσ hr ζ hζ => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h ξ r σ hσ hr ζ hζ) (abs_nonneg t)

theorem subLeM (hMap_291 : TopologicalSpaceBallCondition) (hU : U.MvPolynomialEvalCondition) {ι : Type} [Finite ι] {B : ι → X → ℝ}
    (hB : ∀ i, U.ContinuousOnClosedBallCondition (B i)) : ∃ a : ℕ, 1 ≤ a ∧ ∀ φ ∈ Submodule.span ℝ (range B), ∃ c > (0 : ℝ), ∃ M : ℝ,
      ∀ ξ r σ, U.IsOpenDifferentiableOnCondition (ball ξ r) σ → r ≤ c * matrixIdentity_3 U.Δ ξ ^ a → ∀ ζ ∈ ball ξ r, |φ (σ ζ) - φ (σ ξ)| ≤ M := by
  have h1 : ∀ i, ∃ a, BallMatrixIdentityCondition U a (B i) := fun i => by
    refine Submodule.span_induction (p := fun φ _ => ∃ a, BallMatrixIdentityCondition U a φ) ?_ ⟨0, onePos_6 0⟩ ?_ ?_ (hB i)
    · intro φ hφ
      obtain ⟨a, c, hc, h⟩ := hMap_291 n X U φ hU hφ
      exact ⟨a, c, hc, 1, h⟩
    · rintro φ ψ - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨max a b, (ha.mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))⟩
    · rintro t φ - ⟨a, ha⟩
      exact ⟨a, ha.smul t⟩
  choose a ha using h1
  obtain ⟨b, hb⟩ := Finite.bddAbove_range a
  refine ⟨b + 1, Nat.le_add_left _ _, fun φ hφ => ?_⟩
  refine Submodule.span_induction (p := fun φ _ => BallMatrixIdentityCondition U (b + 1) φ) ?_ (onePos_6 _)
    (fun _ _ _ _ => BallMatrixIdentityCondition.add) (fun t _ _ h => h.smul t) hφ
  rintro _ ⟨i, rfl⟩
  exact (ha i).mono ((hb (mem_range_self i)).trans (Nat.le_succ _))

end VolumePiBallVolumeBallTheory

end Arithmetic.MilnorWood.BranchedCoverAnalysis
