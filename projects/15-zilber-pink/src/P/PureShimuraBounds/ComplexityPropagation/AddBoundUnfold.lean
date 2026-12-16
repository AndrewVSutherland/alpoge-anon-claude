import Mathlib
import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixNatCastNatAbsTheory
open PureShimura PureShimura.RelAevalAllRelData Matrix

theorem fromBlocksApply_3 {K : Type} [CommRing K] {R R' : ℕ} {x : K} (h : IsAlgebraicSubringCondition R x) (l : R ≤ R') : IsAlgebraicSubringCondition R' x := by
  obtain ⟨P, p0, p1, p2, p3Impl⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), p3Impl⟩

theorem addBound_605 (R : ℕ) : 2 * R + 3 ≤ A 1 R := by
  show 2 * R + 3 ≤ ack 6 R
  rw [← ack_two]
  exact ack_le_ack (by norm_num) le_rfl

theorem addBoundUnfold : SubgroupZModSubringCondition := by
  intro D D' R ⟨b, ⟨n1, c1⟩, a1⟩ ⟨_, ⟨n2Impl, c2⟩, a2⟩
  have l := addBound_605 R
  unfold ContainsSpecialLinearImpl at b
  have hR : ((R : ℤ)) ≤ ((A 1 R : ℕ) : ℤ) := by exact_mod_cast (by omega : R ≤ A 1 R)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · show 65536 ≤ A 1 R
    omega
  · show D.n + D'.n ≤ A 1 R
    omega
  · intro i j k
    show |(lieInProof_7 D.L D'.L).c i j k| ≤ ((A 1 R : ℕ) : ℤ)
    obtain ⟨i, rfl⟩ := (eeImpl D.n D'.n).surjective i
    obtain ⟨j, rfl⟩ := (eeImpl D.n D'.n).surjective j
    obtain ⟨k, rfl⟩ := (eeImpl D.n D'.n).surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [lieInProof_7, elimBoundEqElim, Sum.elim_inl, Sum.elim_inr, fromBlocksIdentity_9, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero] <;>
      first | exact (c1 _ _ _).trans hR | exact (c2 _ _ _).trans hR | positivity
  · rintro ⟨p, u⟩
    obtain ⟨i, rfl⟩ := (eeImpl D.n D'.n).surjective (p : Fin (D.n + D'.n))
    rcases i with i | i
    · have e : LstSubgroupCondition.e (K := ℝ) (sumInProof D D').y₀ (eeImpl D.n D'.n (.inl i), u) = LstSubgroupCondition.e (K := ℝ) D.y₀ (i, u) := by
        show elimBound_2 D.y₀ D'.y₀ (eeImpl D.n D'.n (.inl i)) = D.y₀ i
        rw [elimBoundEqElim]; rfl
      rw [e]
      exact fromBlocksApply_3 (a1 (i, u)) (by omega)
    · have e : LstSubgroupCondition.e (K := ℝ) (sumInProof D D').y₀ (eeImpl D.n D'.n (.inr i), u) = LstSubgroupCondition.e (K := ℝ) D'.y₀ (i, u) := by
        show elimBound_2 D.y₀ D'.y₀ (eeImpl D.n D'.n (.inr i)) = D'.y₀ i
        rw [elimBoundEqElim]; rfl
      rw [e]
      exact fromBlocksApply_3 (a2 (i, u)) (by omega)

end PureShimuraBounds.MatrixNatCastNatAbsTheory
