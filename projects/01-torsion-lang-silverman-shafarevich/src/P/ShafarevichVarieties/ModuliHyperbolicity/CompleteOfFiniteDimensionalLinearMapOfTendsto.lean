import P.ShafarevichVarieties.ModuliHyperbolicity.KahlerInnerProductSpace
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace SmoothHypersurfaces.Hodge
namespace BinaryPolynomialImpl
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h : ConeFintypeDecEqLabelData S)

theorem traceLeCard (u : S) : h.H (h.H u) = h.H u := by
  have e : h.H * (h.H + (h.D * h.D' + h.D' * h.D) * h.G) = h.H * 1 := by rw [h.split]
  rw [mul_add, ← mul_assoc, mul_add, ← mul_assoc, ← mul_assoc, h.HD, h.hMulEqZero_3, zero_mul, zero_mul, add_zero, zero_mul, add_zero, mul_one] at e
  exact LinearMap.congr_fun e u

theorem le (u : S) : ‖h.H u‖ ≤ ‖u‖ := by
  have a := norm_inner_le_norm (𝕜 := ℂ) u (h.H (h.H u))
  rw [← h.kahlerInProof, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm, traceLeCard] at a
  rcases (norm_nonneg (h.H u)).eq_or_lt with z | z
  · rw [← z]; exact norm_nonneg u
  · exact le_of_mul_le_mul_right a z
end BinaryPolynomialImpl

theorem starIdentityFinMap : NormedAddCommGroupInnerProduct_4 → NormedAddCommGroupInnerProduct_15 := by
  intro starIdentity_2 S _ _ h h₁ P P' x x' A A' δ N
  have := h₁.fin
  refine ⟨?_, fun u u1 u0 => ?_⟩
  · have ex : ∀ β, ∃ w ∈ (LinearMap.range h₁.H : Set S), BoxCondition h h₁ A (h.H β) w := fun β =>
      cauchySeq_tendsto_of_isComplete (LinearMap.range h₁.H).complete_of_finiteDimensional (fun n => ⟨_, rfl⟩)
        (cauchySeq_of_le_geometric δ ‖h.H β‖ (by linarith [N.small]) fun n => by
          have b := ((starIdentity_2 S h h₁ P P' x x' A A' δ N _ (BinaryPolynomialImpl.traceLeCard h β)).1 n).2.2.2
          rw [dist_comm, dist_eq_norm, ← map_sub, Finset.sum_range_succ, add_sub_cancel_left, mul_comm]
          refine (BinaryPolynomialImpl.le h₁ _).trans (le_trans ?_ b)
          rw [valuationLeOne, add_assoc]
          exact le_add_of_nonneg_right (by positivity))
    choose w w1Impl w2Impl using ex
    refine ⟨linearMapOfTendsto (l := atTop) w (fun n => h₁.H ∘ₗ (∑ k ∈ Finset.range n, h.term A k) ∘ₗ h.H) (tendsto_pi_nhds.2 fun β => ?_), fun β hβ => ⟨?_, ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearMap.sum_apply]
      exact w2Impl β
    · have := w2Impl β
      rwa [hβ] at this
    · obtain ⟨v, hvImpl⟩ := w1Impl β
      show h₁.H (w β) = w β
      rw [← hvImpl, BinaryPolynomialImpl.traceLeCard]
  have d : h.D u + A u = 0 := by
    have := LinearMap.congr_fun h₁.hMulEqZero_2 u
    rwa [Module.End.mul_apply, u1, N.algebraMapIdentity_36] at this
  have d' : h.D' u + A' u = 0 := by
    have := LinearMap.congr_fun h₁.hMulEqZero_4 u
    rwa [Module.End.mul_apply, u1, N.hAddIdentity_5] at this
  have g := h.completionIdentity u
  have b := N.bound u
  have b' := N.bound' u
  rw [u0, sub_zero] at g
  rw [eq_neg_of_add_eq_zero_right d, norm_neg] at b
  rw [eq_neg_of_add_eq_zero_right d', norm_neg] at b'
  have p : 0 ≤ valuationLeOne h.D h.D' u := by rw [valuationLeOne]; positivity
  have q := mul_le_mul_of_nonneg_right N.small p
  rw [valuationLeOne] at *
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg (h.D u), norm_nonneg (h.D' u)])
end SmoothHypersurfaces.Hodge
