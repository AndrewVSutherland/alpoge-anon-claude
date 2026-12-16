import P.ShafarevichVarieties.ModuliHyperbolicity.EuclideanSpaceLiouville

noncomputable section
open Matrix
open scoped InnerProductSpace
namespace SmoothHypersurfaces.Hodge
namespace modelInProof_2
variable {r : ℕ} (Y Z : Matrix (Fin r) (Fin r) ℂ)
theorem normedFieldEqNorm : ‖inlIdentity Y‖ ^ 2 = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl
theorem integralBound (β : Fin r → ℂ) : detIdentity (Y *ᵥ β) ≤ ‖inlIdentity Y‖ ^ 2 * detIdentity β := by
  rw [normedFieldEqNorm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun j _ => norm_mul_le (Y i j) (β j)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
theorem scalarColumnImage : ‖inlIdentity (Y * Z)‖ ^ 2 = ∑ j, detIdentity (Y *ᵥ fun i => Z i j) := by
  rw [normedFieldEqNorm, Finset.sum_comm]
  rfl
end modelInProof_2
open modelInProof_2

theorem matrixEuclideanSpace : BijectiveInlIdentityCondition := fun r => by
  refine ⟨⟨fun Y Z e => Matrix.ext fun i j => congrArg (fun v : EuclideanSpace ℂ (Fin r × Fin r) => v (i, j)) e,
    fun v => ⟨Matrix.of fun i j => v (i, j), rfl⟩⟩, fun Y Z => ⟨?_, (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_,
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_, modelInProof_2.scalarColumnImage Y Z, integralBound Y, fun a h => ?_⟩⟩
  · rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [modelInProof_2.scalarColumnImage, mul_pow, normedFieldEqNorm Z, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => integralBound Y _
  · rw [normedFieldEqNorm, normedFieldEqNorm, Finset.sum_comm]
    simp
  rcases r.eq_zero_or_pos with rfl | p
  · simp [Subsingleton.elim Y 0]
  have a0 := (norm_nonneg _).trans (h ⟨0, p⟩ ⟨0, p⟩)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ((normedFieldEqNorm Y).trans_le ((Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2).trans_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end SmoothHypersurfaces.Hodge
