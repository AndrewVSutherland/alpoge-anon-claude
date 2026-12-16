import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.ProdApplySpanMulSpan
set_option autoImplicit false

open Matrix CanonicalHeights.P.ZetaCarrier_2 in
theorem CanonicalHeights.P.canonicalHeights_14 (chartAtEqFderiv : CanonicalHeights.SubmoduleFiniteDimensionalCondition) : CanonicalHeights.SubmoduleCardCondition_9 := by
  intro ι κ T _ _ _ x y L L' e e' p S ofRealIdentity subIffAsIdeal h
  obtain ⟨U, fd, rk, hU⟩ := box (K := Q) (fun i a => x a i) (fun j a => y a j) (2 * e) (2 * e')
  refine chartAtEqFderiv T U {a | p ⬝ᵥ evalEqSum (optionEquivLeftEqZero e (x a)) (optionEquivLeftEqZero e' (y a)) = 0} S _ fd rk (fun b => ?_) h
  refine ⟨Set.range fun q : ι × κ => fun a => ∑ w, p w * ((∏ s, castGtNeSec L (x a) (x b) (w.1 s, q.1)) *
    ∏ s, castGtNeSec L' (y a) (y b) (w.2 s, q.2)), ?_, fun a => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact natDegreeIdentity U p (fun l a => castGtNeSec L (x a) (x b) (l, q.1)) (fun l a => castGtNeSec L' (y a) (y b) (l, q.2)) fun w =>
      hU _ (prodMemSubmodule_4 e _ fun s => distBound_4 x (L (w.1 s, q.1)) (optionEquivLeftEqZero 2 (x b))) _
        (prodMemSubmodule_4 e' _ fun s => distBound_4 y (L' (w.2 s, q.2)) (optionEquivLeftEqZero 2 (y b)))
  · obtain ⟨c, c0, hc⟩ := ofRealIdentity.add a b
    obtain ⟨c', hValueNonneg_32, hc'⟩ := subIffAsIdeal.add a b
    have e1 : ∀ l i, castGtNeSec L (x a) (x b) (l, i) = c * x (a - b) i * x (a + b) l := fun l i => by
      rw [hc]
      show c * (x (a + b) l * x (a - b) i) = _
      ring
    have e2 : ∀ l i, castGtNeSec L' (y a) (y b) (l, i) = c' * y (a - b) i * y (a + b) l := fun l i => by
      rw [hc']
      show c' * (y (a + b) l * y (a - b) i) = _
      ring
    have v : ∀ q : ι × κ, ∑ w, p w * ((∏ s, castGtNeSec L (x a) (x b) (w.1 s, q.1)) * ∏ s, castGtNeSec L' (y a) (y b) (w.2 s, q.2)) =
        (c * x (a - b) q.1) ^ e * (c' * y (a - b) q.2) ^ e' * p ⬝ᵥ evalEqSum (optionEquivLeftEqZero e (x (a + b))) (optionEquivLeftEqZero e' (y (a + b))) := fun q => by
      simp only [e1, e2]
      exact val p _ _ _ _
    constructor
    · rintro z _ ⟨q, rfl⟩
      exact (v q).trans (mul_eq_zero_of_right _ z)
    · intro z
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (ofRealIdentity.ne (a - b))
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (subIffAsIdeal.ne (a - b))
      exact (mul_eq_zero.1 ((v (i, j)).symm.trans (z _ ⟨(i, j), rfl⟩))).resolve_left
        (mul_ne_zero (pow_ne_zero _ (mul_ne_zero c0 hi)) (pow_ne_zero _ (mul_ne_zero hValueNonneg_32 hj)))
