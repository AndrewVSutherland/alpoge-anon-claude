import P.ShafarevichVarieties.ModuliHyperbolicity.KahlerInnerProductSpace

set_option autoImplicit false
open scoped InnerProductSpace

namespace SmoothHypersurfaces.Hodge

theorem rootIff : NormedAddCommGroupInnerProduct_4 := by
  intro S _ _ h h₁ P P' x x' A A' δ N β hβ
  have K := N.kahler
  have T := N.shift
  have ap : ∀ {X Y : Module.End ℂ S}, X * Y = 0 → ∀ u, X (Y u) = 0 := fun e u => LinearMap.congr_fun e u
  have cm : ∀ {X Y : Module.End ℂ S}, Commute X Y → ∀ u, X (Y u) = Y (X u) := fun e u => LinearMap.congr_fun e.eq u
  have analyticAtGtPolynomial : ∀ {X Y : Module.End ℂ S}, X * Y + Y * X = 0 → ∀ u, Y (X u) = -X (Y u) := fun e u =>
    eq_neg_of_add_eq_zero_right (LinearMap.congr_fun e u)
  have c0 : ∀ {X Y : Module.End ℂ S}, X * X = 0 → Commute X (X * Y + Y * X) := fun {X Y} e => by
    change X * _ = _ * X
    rw [mul_add, add_mul, ← mul_assoc, e, mul_assoc Y, e, zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  have countablePolynomial := h.comm P (K.relativeInequalityAtDet ▸ c0 K.Psq)
  have hCommIdentity := h.comm P' (K.relativeInequalityAtDet ▸ add_comm (P' * P) (P * P') ▸ c0 K.hMulEqZero_5)
  have continuousGtFderiv := h.comm h.D (c0 h.sq)
  have sp : ∀ u, h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := fun u => LinearMap.congr_fun h.split u
  have lp : ∀ u, P (P' u) + P' (P u) = h.D (h.D' u) + h.D' (h.D u) := fun u => LinearMap.congr_fun K.relativeInequalityAtDet u
  have polynomialMvPolynomial_31 : ∀ u, P (h.H u) = 0 ∧ P' (h.H u) = 0 := fun u => by
    have e := congrArg (fun v => RCLike.re ⟪h.H u, v⟫_ℂ) (lp (h.H u))
    simp only [ap h.hMulEqZero_2, ap h.hMulEqZero_4, map_zero, add_zero, inner_zero_right, inner_add_right, ← K.kahlerInProof_2 (h.H u),
      ← K.kahlerInProof_2.symm (h.H u), map_add, inner_self_eq_norm_sq] at e
    exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖P (h.H u)‖, sq_nonneg ‖P' (h.H u)‖])),
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖P (h.H u)‖, sq_nonneg ‖P' (h.H u)‖]))⟩
  have HP : ∀ u, h.H (P u) = 0 := fun u => (cm countablePolynomial.1 u).symm.trans (polynomialMvPolynomial_31 u).1
  have eA : ∀ u, A u = P (x u) - x (P u) := fun u => LinearMap.congr_fun T.singleIdentity_29 u
  have b1Impl : h.D β = 0 := hβ ▸ ap h.hMulEqZero_2 β
  have b2Impl : h.D' β = 0 := hβ ▸ ap h.hMulEqZero_4 β
  have b3Impl : P β = 0 := hβ ▸ (polynomialMvPolynomial_31 β).1
  have b4Impl : P' β = 0 := hβ ▸ (polynomialMvPolynomial_31 β).2
  have st : ∀ u, P u = 0 → A (h.D u) = 0 → h.D (h.D' (h.G (A u))) = A u ∧ P (h.D' (h.G (A u))) = 0 := fun u p a => by
    have e : A u = P (x u) := by rw [eA, p, map_zero, sub_zero]
    have d : h.D (A u) = 0 := by
      rw [eA, analyticAtGtPolynomial K.MvPolynomialDerivationCarrier, p, map_zero, neg_zero, map_zero, sub_zero, ← cm T.rangeNatDegree_2, analyticAtGtPolynomial K.MvPolynomialDerivationCarrier, neg_eq_zero, ← e] at a
      exact a
    have s := sp (A u)
    rw [cm continuousGtFderiv.2, d, map_zero, map_zero, add_zero, (congrArg h.H e).trans (HP _), zero_add] at s
    refine ⟨s, ?_⟩
    rw [analyticAtGtPolynomial K.hAddEqZero_5, cm countablePolynomial.2, e, ap K.Psq, map_zero, map_zero, neg_zero]
  have t1 : ∀ k, h.term A (k + 1) β = -h.D' (h.G (A (h.term A k β))) := fun k => by
    rw [ConeFintypeDecEqLabelData.term, pow_succ']
    rfl
  have lieLeNorm : ∀ k, P (h.term A k β) = 0 ∧ A (h.D (h.term A k β)) = 0 := fun k => by
    induction k with
    | zero => exact ⟨b3Impl, (congrArg A b1Impl).trans (map_zero A)⟩
    | succ k ih =>
      obtain ⟨a, b⟩ := st _ ih.1 ih.2
      rw [t1, map_neg, map_neg, map_neg, a, b, ap T.hMulEqZero_6, neg_zero]
      exact ⟨rfl, rfl⟩
  have r1 : ∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) := fun k => by rw [t1, map_neg, (st _ (lieLeNorm k).1 (lieLeNorm k).2).1]
  have r2 : ∀ k, h.D' (h.term A (k + 1) β) = 0 := fun k => by rw [t1, map_neg, ap h.sq', neg_zero]
  have addBound : ∀ k, h.H (h.term A (k + 1) β) = 0 := fun k => by rw [t1, map_neg, ap h.hMulEqZero_3, neg_zero]
  refine ⟨fun k => ⟨r1 k, ?_, addBound k, ?_⟩, ?_⟩
  · cases k with
    | zero => exact b2Impl
    | succ k => exact r2 k
  · induction k with
    | zero =>
      change valuationLeOne h.D h.D' β ≤ _
      simp [valuationLeOne, b1Impl, b2Impl]
    | succ k ih =>
      have g := h.completionIdentity (h.term A (k + 1) β)
      have b := N.bound (h.term A k β)
      have m := mul_le_mul_of_nonneg_left ih N.nonneg
      rw [r1, r2, addBound, sub_zero, norm_neg, norm_zero] at g
      rw [valuationLeOne, r1, r2, norm_neg, norm_zero, pow_succ']
      linarith
  obtain ⟨y, hy⟩ : ∃ y, y = x β - h.H (x β) := ⟨_, rfl⟩
  have y1Impl : h.H y = 0 := by
    have := congrArg h.H (sp (x β))
    rw [map_add, map_add, ap h.HD, ap h.hMulEqZero_3, add_zero, add_zero] at this
    rw [hy, map_sub, this, sub_self]
  have y2 : P' y = 0 := by rw [hy, map_sub, cm T.MvPolynomialCarrier_2, b4Impl, map_zero, (polynomialMvPolynomial_31 _).2, sub_zero]
  have hRLeY : A β = P y := by rw [hy, map_sub, eA, b3Impl, map_zero, (polynomialMvPolynomial_31 _).1]
  have maxInProof := sp y
  rw [y1Impl, zero_add, ← lp, cm hCommIdentity.2, y2, map_zero, map_zero, zero_add] at maxInProof
  have s := (st β b3Impl ((congrArg A b1Impl).trans (map_zero A))).1
  have n : ⟪h.D' (h.G (A β)), h.D' (h.G (A β))⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [h.adj.symm, s, hRLeY, ← cm countablePolynomial.2, ← K.kahlerInProof_2.symm, maxInProof]
  have n' := congrArg RCLike.re n
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at n'
  have o := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) y (h.H (x β)) (by
    rw [← h.kahlerInProof, y1Impl, inner_zero_left])
  rw [show y + h.H (x β) = x β by rw [hy, sub_add_cancel]] at o
  have t : h.term A 1 β = -h.D' (h.G (A β)) := t1 0
  rw [t, norm_neg, n']
  linarith

end SmoothHypersurfaces.Hodge
