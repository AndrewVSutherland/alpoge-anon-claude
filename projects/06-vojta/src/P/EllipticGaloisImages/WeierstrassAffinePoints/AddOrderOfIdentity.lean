module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Subgroup
public import P.EllipticGaloisImages.WeierstrassAffinePoints.AddEquivOfBijective
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HprodIco

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

private lemma twoCubicIdentity_6 {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (x : K) :
    twoCubic W ((C.u : K) ^ 2 * x + C.r) = (C.u : K) ^ 6 * twoCubic (C • W) x := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [twoCubic, variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

open Classical in
private lemma hprodIcoEq {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (e : (C • W).toAffine.Point ≃+ W.toAffine.Point)
    (he : ∀ P, P ≠ 0 → (e P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r) (p : ℕ)
    (T : (C • W).toAffine.Point) (hT : addOrderOf T = p) :
    icoTwoCubic W p (e T) = icoTwoCubic (C • W) p T := by
  have hprodImpl : ∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • e T).xRep 0) =
      ((C.u : K) ^ 6) ^ (p - 1) * ∏ k ∈ Finset.Ico 1 p, twoCubic (C • W) ((k • T).xRep 0) := by
    rw [← Nat.card_Ico 1 p, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hkT : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (hT ▸ hk.2)
    rw [← map_nsmul, he _ hkT, twoCubicIdentity_6]
  rw [icoTwoCubic, icoTwoCubic, hprodImpl, variableChange_Δ, Units.val_inv_eq_inv_val]
  have hu : (C.u : K) ^ 12 ≠ 0 := pow_ne_zero _ C.u.ne_zero
  generalize ∏ k ∈ Finset.Ico 1 p, twoCubic (C • W) ((k • T).xRep 0) = P
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, inv_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, inv_inv]
  ring

private lemma xLeOne_3 {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n ≤ 1) : x ≤ 1 :=
  le_of_not_gt fun hx => (one_lt_pow' hx hn).not_ge h

open Classical in
theorem addOrderOfIdentity {K : Type} [Field K]
    (val : Valuation K (WithZero (Multiplicative ℤ))) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (u : K) (hu : u ^ 12 = W.Δ) (hj : val (jInv W) ≤ 1) (h2 : val (2 : K) = 1)
    (h3 : val (3 : K) = 1) :
    ∃ (W' : WeierstrassCurve K) (φ : W'.toAffine.Point ≃+ W.toAffine.Point),
      ValuationWithZeroMultiplicativeData val W' ∧
      (∀ T : W.toAffine.Point, T ≠ 0 → (φ.symm T).xRep 0 = (36 * T.xRep 0 + 3 * W.b₂) / u ^ 2) ∧
      ∀ (p : ℕ) (T : W'.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
        icoTwoCubic W p (φ T) = icoTwoCubic W' p T := by
  have hNeInProof : ∀ x : K, val x = 1 → x ≠ 0 := fun x hx h0 => by simp [h0] at hx
  have h2' := hNeInProof 2 h2
  have h3Impl := hNeInProof 3 h3
  have h6Impl : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero h2' h3Impl
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hΔ (by rw [← hu]; ring)
  let C : VariableChange K :=
    ⟨Units.mk0 (u / 6) (div_ne_zero hu0 h6Impl), -W.b₂ / 12, -W.a₁ / 2,
      -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2⟩
  have hCuImpl : (C.u : K) = u / 6 := rfl
  have hCr : C.r = -W.b₂ / 12 := rfl
  have hCs : C.s = -W.a₁ / 2 := rfl
  have hCt : C.t = -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 := rfl
  obtain ⟨e, he⟩ := addEquivOfBijective K W C
  have h12 : (12 : K) ≠ 0 := by
    have : (12 : K) = 2 * 6 := by norm_num
    rw [this]
    exact mul_ne_zero h2' h6Impl
  have ha₁ : (C • W).a₁ = 0 := by
    rw [variableChange_a₁, hCs]
    apply mul_eq_zero_of_right
    field_simp
    ring
  have ha₂ : (C • W).a₂ = 0 := by
    rw [variableChange_a₂, hCs, hCr]
    apply mul_eq_zero_of_right
    simp only [b₂]
    field_simp
    ring
  have ha₃ : (C • W).a₃ = 0 := by
    rw [variableChange_a₃, hCt, hCr]
    apply mul_eq_zero_of_right
    field_simp
    ring
  have zMod_269 : (48 : K) ≠ 0 := by
    rw [show (48 : K) = 2 ^ 4 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2') h3Impl
  have hVariableChangeB : (864 : K) ≠ 0 := by
    rw [show (864 : K) = 2 ^ 5 * 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2') (pow_ne_zero _ h3Impl)
  have hLattice_4 : val (-27 : K) = 1 := by
    rw [Valuation.map_neg, show (27 : K) = 3 ^ 3 by norm_num, map_pow, h3, one_pow]
  have hVariableChangeB_2 : val (-54 : K) = 1 := by
    rw [Valuation.map_neg, show (54 : K) = 2 * 3 ^ 3 by norm_num, map_mul, map_pow, h2, h3,
      one_pow, one_mul]
  have hValuationIdentity_17 : val (1728 : K) = 1 := by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3, one_pow,
      one_pow, one_mul]
  have hjc : jInv W = (W.c₄ / u ^ 4) ^ 3 := by
    rw [jInv, ← hu, div_pow, ← pow_mul]
  have hJInvEqPow_2 : jInv W - 1728 = (W.c₆ / u ^ 6) ^ 2 := by
    have hr := W.c_relation
    rw [jInv, ← hu]
    rw [← hu] at hr
    field_simp
    linear_combination -hr
  have hc4Impl : val (W.c₄ / u ^ 4) ≤ 1 := xLeOne_3 (n := 3) (by norm_num) (by
    rw [← map_pow, ← hjc]
    exact hj)
  have hc6Impl : val (W.c₆ / u ^ 6) ≤ 1 := xLeOne_3 (n := 2) (by norm_num) (by
    rw [← map_pow, ← hJInvEqPow_2]
    exact (Valuation.map_sub _ _ _).trans (max_le hj hValuationIdentity_17.le))
  have hHahnSeriesIdentity_3 : (C • W).a₄ = -27 * (W.c₄ / u ^ 4) := by
    have hc : (C • W).c₄ = -48 * (C • W).a₄ := by
      simp only [c₄, b₂, b₄, ha₁, ha₂, ha₃]
      ring
    have h : (C • W).a₄ = -(C • W).c₄ / 48 := by
      rw [hc]
      field_simp
    rw [h, variableChange_c₄, Units.val_inv_eq_inv_val, hCuImpl]
    field_simp
    ring
  have hHahnSeriesIdentity_4 : (C • W).a₆ = -54 * (W.c₆ / u ^ 6) := by
    have hc : (C • W).c₆ = -864 * (C • W).a₆ := by
      simp only [c₆, b₂, b₄, b₆, ha₁, ha₂, ha₃]
      ring
    have h : (C • W).a₆ = -(C • W).c₆ / 864 := by
      rw [hc]
      field_simp
    rw [h, variableChange_c₆, Units.val_inv_eq_inv_val, hCuImpl]
    field_simp
    ring
  have hValueNeZero_15 : (C • W).Δ = 6 ^ 12 := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, hCuImpl, ← hu]
    field_simp
  refine ⟨C • W, e, ⟨ha₁, ha₂, ha₃, ?_, ?_, ?_, h2, h3⟩, fun T hT => ?_,
    fun p T _ _ hT => hprodIcoEq W C e he p T hT⟩
  · rw [hHahnSeriesIdentity_3, map_mul, hLattice_4, one_mul]
    exact hc4Impl
  · rw [hHahnSeriesIdentity_4, map_mul, hVariableChangeB_2, one_mul]
    exact hc6Impl
  · rw [hValueNeZero_15, show (6 : K) = 2 * 3 by norm_num, map_pow, map_mul, h2, h3, one_mul, one_pow]
  · have hP : e.symm T ≠ 0 := fun h => hT (by simpa using congrArg e h)
    have h := he _ hP
    rw [AddEquiv.apply_symm_apply, hCuImpl, hCr] at h
    rw [h]
    field_simp
    ring

end Corollaries
