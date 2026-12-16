module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups

variable {F : Type} [Field F]

private def baseChangeToAffine_2 (W : WeierstrassCurve F) : AlgebraMapCarrier W → Set (AlgebraicClosure F)
  | 0 => ∅
  | .some x y _ => {x, y}

private lemma corollariesInProof_171 (W : WeierstrassCurve F) (T : AlgebraMapCarrier W) :
    (baseChangeToAffine_2 W T).Finite := by
  cases T <;> simp [baseChangeToAffine_2]

private lemma iffIffOfTrueAffine (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (T : AlgebraMapCarrier W) :
    pointsAlgebraicClosure W σ T = T ↔ ∀ x ∈ baseChangeToAffine_2 W T, σ x = x := by
  cases T with
  | zero => exact iff_of_true rfl (by simp [baseChangeToAffine_2])
  | some h => simp [baseChangeToAffine_2, pointsAlgebraicClosure, Affine.Point.map_some]

private lemma gEqOne_2 {p : ℕ} (g : GL (Fin 2) (ZMod p))
    (hg : ∀ v, (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = v) : g = 1 := by
  ext i j
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm]
    using congrFun (hg (Pi.single j 1)) i

theorem hbasisHdich_2 : CorollariesCondition_385 := by
  classical
  intro hrep hkerImpl hbasis hdich hLogBound_36 hprime
  obtain ⟨C₁, hC₁⟩ := hLogBound_36
  obtain ⟨C₂, hC₂⟩ := hprime
  refine ⟨max C₁ C₂, fun F _ _ W p hΔ hp h3 hbig ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := hbasis F W p hΔ h3
  obtain ⟨r, hr⟩ := hrep F W p e he
  by_cases hG : p ∣ Nat.card r.range
  · rcases hdich p r.range hG with ⟨v, hvImpl, hfix⟩ | hslImpl
    · have hT : addOrderOf (e v) = p := by
        refine addOrderOf_eq_prime ?_ fun h ↦ hvImpl (he.1 (h.trans (map_zero e).symm))
        rw [← map_nsmul]
        convert map_zero e
        ext i
        simp
      refine (hC₁ F W p (e v) hΔ hp h3 hT fun σ ↦ ?_).trans (by linarith [le_max_left C₁ C₂])
      obtain ⟨c, hc⟩ := hfix (r σ) (MonoidHom.mem_range.mpr ⟨σ, rfl⟩)
      rw [hr, hc, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
      exact nsmul_mem (AddSubgroup.mem_zmultiples _) _
    · refine absurd ⟨e, he, fun g ↦ ?_⟩ hbig
      obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (hslImpl g)
      exact ⟨σ, fun v ↦ by rw [hr, hσ]; rfl⟩
  · set S := ⋃ v, baseChangeToAffine_2 W (e v)
    have hS : S.Finite := Set.finite_iUnion fun v ↦ corollariesInProof_171 W (e v)
    have hSubgroupAbcAndLogarithmic : ∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x := by
      intro σ
      simp only [S, Set.mem_iUnion, forall_exists_index]
      rw [forall_comm]
      simp_rw [← iffIffOfTrueAffine]
      refine ⟨fun h v ↦ by simp [hr, h], fun h ↦ ?_⟩
      exact gEqOne_2 _ fun v ↦ he.1 ((hr σ v).symm.trans (h v))
    obtain ⟨L, hfd, hMem_20, hdegImpl, hL⟩ := hkerImpl F _ r S hS hSubgroupAbcAndLogarithmic
    have hbound := hC₂ F W p L hΔ hp h3 hfd hMem_20 (hdegImpl ▸ hG) fun σ hσ T hT ↦ by
      obtain ⟨v, rfl⟩ := he.2 T hT
      rw [hL] at hσ
      simp [hr, MonoidHom.mem_ker.mp hσ]
    have hh : 0 ≤ ht (jInv W) := by unfold ht; positivity
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hpq : 1 / (p : ℝ) ≤ 2 / (p + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_right hpq hh, le_max_right C₁ C₂]

end Corollaries
