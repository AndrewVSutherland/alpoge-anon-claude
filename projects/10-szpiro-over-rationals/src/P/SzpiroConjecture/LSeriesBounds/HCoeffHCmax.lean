module

public import P.SzpiroConjecture.LSeriesBounds.CorollariesCondition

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

theorem hCoeffHCmax : CorollariesCondition_108 := by
  intro hCoeffInProof_10 hCoeff hCoeffInProof_14 hCoeffInProof_15 hCoeffInProof_17 hCompInProof_8 stdAddCharInProof_10 updateInProof_19 r k δ hδ
  obtain ⟨C₁, hC₁⟩ := hCoeffInProof_15 r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := hCoeffInProof_17 (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, hValuePos_31⟩ := updateInProof_19 k
  obtain ⟨N₀, hN₀⟩ := stdAddCharInProof_10
  obtain ⟨_, _, hSM⟩ := hCompInProof_8
  have hCmax : 0 ≤ max C₁ 0 := le_max_right _ _
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro W L M f G θ hCoeffInProof_9 hG hθ P hP
  obtain ⟨hΔ, hminImpl, -, hM, hf⟩ := hCoeffInProof_9
  have hE := hCoeffInProof_10 W hΔ hminImpl
  have hcent := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := hCoeffInProof_14 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ hminImpl
  have hT : cardTorsion (W.baseChange ℚ) ≤ N₀ := nBound_4 _ e N₀ (hN₀ A B hdisc)
  have mvPowerSeriesPderiv := (hC₂ W hΔ hminImpl).1
  have hR := hValuePos_31 W hΔ hminImpl P hP
  have differentiableOnEqExp := oneLeLog_15 W hΔ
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
  have hp1 : 0 < (M : ℝ) ^ (θ + δ / 2) := Real.rpow_pos_of_pos hMPos _
  have isSymmInProof_34 : c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ twoCubicInProof (W.map (Int.castRingHom ℝ)) :=
    (mul_le_mul_of_nonneg_left hpowImpl hc₂.le).trans mvPowerSeriesPderiv
  have hR' : c₃ ≤ canonicalHeightsPoly (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (maxInProof_4 (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ differentiableOnEqExp
    nlinarith
  have hA : c₂ * (M : ℝ) ^ (θ + δ / 2) ≤
      (M : ℝ) ^ (1 / 2 + θ + δ) * twoCubicInProof (W.map (Int.castRingHom ℝ)) := by
    calc c₂ * (M : ℝ) ^ (θ + δ / 2)
        = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) *
            (c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [show (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) *
              (c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2))) = (M : ℝ) ^ (θ + δ / 2) * c₂ *
              ((M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2))) by ring, hinv]
          ring
      _ ≤ _ := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left isSymmInProof_34 (by positivity)
  have hkeyImpl : c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2) ≤
      (M : ℝ) ^ (1 / 2 + θ + δ) * twoCubicInProof (W.map (Int.castRingHom ℝ)) *
        canonicalHeightsPoly (W.baseChange ℚ) P := by
    have hPowIdentity_491 : 0 ≤ c₂ * (M : ℝ) ^ (θ + δ / 2) := by positivity
    calc c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2) = (c₂ * (M : ℝ) ^ (θ + δ / 2)) * c₃ := by ring
      _ ≤ _ := mul_le_mul hA hR' hc₃.le (hPowIdentity_491.trans hA)
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : ‖iteratedDeriv r G 1‖ / r.factorial ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ / 2) :=
    (div_le_self (norm_nonneg _) hfac).trans
      (hcent.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp1.le))
  have h2 : (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hPowEqPowLePowRight_16 : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  calc ‖iteratedDeriv r G 1‖ / r.factorial * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ / 2) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (mul_nonneg hCmax hp1.le)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2)) := by
        rw [div_mul_eq_mul_div, eq_div_iff hPowEqPowLePowRight_16.ne']
        ring
    _ ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * ((M : ℝ) ^ (1 / 2 + θ + δ) *
          twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P) :=
        mul_le_mul_of_nonneg_left hkeyImpl (div_nonneg (mul_nonneg hCmax (sq_nonneg _)) hPowEqPowLePowRight_16.le)
    _ = _ := by ring

end Corollaries
