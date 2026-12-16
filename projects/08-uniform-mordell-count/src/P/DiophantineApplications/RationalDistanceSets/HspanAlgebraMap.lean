module
public import P.DiophantineApplications.RationalDistanceSets.LiftCondition5

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open Polynomial IntermediateField Corollaries.Curves

private theorem algebraMapEqSubalgebraMetric {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    [Algebra k E] [Algebra K E] [IsScalarTower k K E] (φ : k[X][X]) (t y : K) :
    algebraMap K E (subalgebraMetric φ t y) = subalgebraMetric φ (algebraMap K E t) (algebraMap K E y) := by
  unfold subalgebraMetric
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => (aeval_algebraMap_apply E t p).symm

private theorem bMemSubmodule_4 {k E : Type} [Field k] [Field E] [Algebra k E] {t b c : E}
    {s : Set E} (hc : c ∈ k⟮t⟯) (hc0 : c ≠ 0) (hb : c * b ∈ Submodule.span k⟮t⟯ s) :
    b ∈ Submodule.span k⟮t⟯ s := by
  have := Submodule.smul_mem _ ((⟨c, hc⟩ : k⟮t⟯)⁻¹) hb
  rwa [Algebra.smul_def, map_inv₀, IntermediateField.algebraMap_apply, inv_mul_cancel_left₀ hc0]
    at this

theorem hspanAlgebraMap_2 : CorollariesCondition_353 := by
  intro hspanImpl hint hgen n k K E _ _ _ _ _ _ _ _ G φ t y r hG hPolynomialDvdG hSSupIdentity hr hr2Impl
  obtain ⟨htrImpl, hspImpl⟩ := hspanImpl k K E G t y _ r n hG hPolynomialDvdG.1 hr hr2Impl
  set t' := algebraMap K E t
  set y' := algebraMap K E y
  set ℓ := aeval t' G.leadingCoeff
  have hG0Impl : G ≠ 0 := ne_zero_of_natDegree_gt hG.natDegree_pos
  have hℓ : ℓ ≠ 0 := fun h => htrImpl ⟨_, leadingCoeff_ne_zero.2 hG0Impl, h⟩
  have ht : t' ≠ 0 := fun h => htrImpl (by rw [h]; exact isAlgebraic_zero)
  have hByIdentity_815 : ℓ ∈ k⟮t'⟯ := by
    have : ℓ = algebraMap k⟮t'⟯ E (aeval (AdjoinSimple.gen k t') G.leadingCoeff) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [this]
    exact Subtype.mem _
  have oneLeExpExp : subalgebraMetric G t' y' = 0 := by
    rw [← algebraMapEqSubalgebraMetric, show subalgebraMetric G t y = 0 from hG.root, map_zero]
  rw [algebraMapEqSubalgebraMetric] at hr2Impl
  have h := hgen k E t' (Fin n × Fin 2)
    (fun p => (ℓ * y') ^ (p.1 : ℕ) * (ℓ ^ n * r) ^ (p.2 : ℕ)) (2 * n ^ 2) htrImpl
    (eq_top_iff.2 <| hspImpl ▸ Submodule.span_le.2 ?_)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht hG0Impl hPolynomialDvdG hSSupIdentity oneLeExpExp hr2Impl p.1.2 p.2.2).1)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht hG0Impl hPolynomialDvdG hSSupIdentity oneLeExpExp hr2Impl p.1.2 p.2.2).2)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h.trans_eq (by ring)
  · rintro _ ⟨p, rfl⟩
    refine bMemSubmodule_4 (pow_mem hByIdentity_815 ((p.1 : ℕ) + n * p.2))
      (pow_ne_zero _ hℓ) (Submodule.subset_span ⟨p, ?_⟩)
    simp only [mul_pow, pow_add, pow_mul]
    ring

end Corollaries.RationalDistanceSets
