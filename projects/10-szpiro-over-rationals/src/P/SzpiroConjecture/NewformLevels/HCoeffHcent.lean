module

public import P.SzpiroConjecture.NewformLevels.ComputableMaxCondition

@[expose] public section

namespace Corollaries

open Real

private theorem oneLeLog_15 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (maxInProof_4 (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have hLe_59 : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : maxInProof_4 (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [maxInProof_4, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have hbig : (864 : ℝ) ≤ maxInProof_4 (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private theorem nBound_4 (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ ShortWeierstrassPoint A B) (N : ℕ)
    (hN : ∀ s : Finset (ShortWeierstrassPoint A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    cardTorsion W ≤ N := by
  unfold cardTorsion
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private theorem addIdentity_648 (n : ℕ) :
    1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 1) / 2 := by
  push_cast
  field_simp
  ring

theorem hCoeffHcent : CorollariesCondition_185 := by
  intro C P R s t hCoeffInProof_10 hCoeff hCoeffInProof_14 hCoeffInProof_15 hCoeffInProof_17 hCompInProof_8 stdAddCharInProof_10 updateInProof_19 r k n W L M f G θ
    hCoeffInProof_9 hG hθ Q hQ
  obtain ⟨hΔ, hminImpl, -, hM, hf⟩ := hCoeffInProof_9
  have hE := hCoeffInProof_10 W hΔ hminImpl
  have hcent := hCoeffInProof_15 r (2 * n + 1) M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := hCoeffInProof_14 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hCompInProof_8 W hΔ hminImpl
  have hT : cardTorsion (W.baseChange ℚ) ≤ t := nBound_4 _ e t (stdAddCharInProof_10 A B hdisc)
  have mvPowerSeriesPderiv := (hCoeffInProof_17 (2 * n + 1) W hΔ hminImpl).1
  have hR := updateInProof_19 k W hΔ hminImpl Q hQ
  have differentiableOnEqExp := oneLeLog_15 W hΔ
  rw [addIdentity_648] at hcent mvPowerSeriesPderiv
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hValueNonneg : 0 ≤ δ := by rw [hδ]; positivity
  have hM0Impl : 0 < M := hM
  have hMPos : (0 : ℝ) < M := by exact_mod_cast hM0Impl
  have hNpos : (0 : ℝ) < corollariesInProof_3 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM0Impl
  have hNM : (corollariesInProof_3 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM0Impl hdvd
  have hpowImpl : (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + δ / 2)) :=
    Real.rpow_le_rpow_of_nonpos hNpos hNM (by linarith)
  have hsplit :
      (M : ℝ) ^ (1 / 2 + θ + δ) = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) := by
    rw [← Real.rpow_add hMPos]
    congr 1
    ring
  have hinv : (M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2)) = 1 := by
    rw [← Real.rpow_add hMPos, add_neg_cancel, Real.rpow_zero]
  have hOneBound_33 : 1 ≤ (P (2 * n + 1) : ℝ) * twoCubicInProof (W.map (Int.castRingHom ℝ)) *
      (M : ℝ) ^ (1 / 2 + δ / 2) := by
    calc (1 : ℝ) = (M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2)) := hinv.symm
      _ ≤ (M : ℝ) ^ (1 / 2 + δ / 2) *
            ((P (2 * n + 1) : ℝ) * twoCubicInProof (W.map (Int.castRingHom ℝ))) :=
          mul_le_mul_of_nonneg_left (hpowImpl.trans mvPowerSeriesPderiv) (by positivity)
      _ = _ := by ring
  have hR1 : 1 ≤ (R k : ℝ) * canonicalHeightsPoly (W.baseChange ℚ) Q := (one_le_pow₀ differentiableOnEqExp).trans hR
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : ‖iteratedDeriv r G 1‖ / r.factorial ≤
      (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) :=
    (div_le_self (norm_nonneg _) hfac).trans hcent
  have h2 : (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hx : 0 ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 := by positivity
  calc ‖iteratedDeriv r G 1‖ / r.factorial * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2
      ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 *
          (((P (2 * n + 1) : ℝ) * twoCubicInProof (W.map (Int.castRingHom ℝ)) *
            (M : ℝ) ^ (1 / 2 + δ / 2)) * ((R k : ℝ) * canonicalHeightsPoly (W.baseChange ℚ) Q)) :=
        le_mul_of_one_le_right hx (one_le_mul_of_one_le_of_one_le hOneBound_33 hR1)
    _ = _ := by
        rw [hsplit]
        unfold corollariesInProof_106
        push_cast
        ring

end Corollaries
