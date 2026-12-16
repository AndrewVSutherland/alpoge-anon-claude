module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma oneBound_109 (hvImpl : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 :=
  hvImpl.apply_natCast_le_one (by simp) (map_one v)

private lemma mulBoundInProof_419 (hvImpl : IsNonarchimedean v) (n : ℕ) (x : K) : v (n * x) ≤ v x := by
  rw [map_mul]
  exact mul_le_of_le_one_left (v.nonneg x) (oneBound_109 hvImpl n)

private lemma existsVariableChange [IsAlgClosed K] {W W' : WeierstrassCurve K}
    (hΔ : W.Δ ≠ 0) (hValueNeZero_15 : W'.Δ ≠ 0) (hj : jInv W = jInv W') :
    ∃ C : VariableChange K, C • W = W' := by
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  have : W'.IsElliptic := ⟨hValueNeZero_15.isUnit⟩
  refine exists_variableChange_of_j_eq W W' ?_
  rwa [j_eq, j_eq, inv_mul_eq_div, inv_mul_eq_div]

open Classical in
private lemma addOrderOfIdentity_3 (hV : WeierstrassCurveVariableChange_6) (W : WeierstrassCurve K)
    (C : VariableChange K) {p : ℕ} (hp : p.Prime) (T : W.toAffine.Point) (hT : addOrderOf T = p) :
    ∃ T' : (C • W).toAffine.Point,
      addOrderOf T' = p ∧ icoTwoCubic W p T = icoTwoCubic (C • W) p T' := by
  obtain ⟨e, he⟩ := hV K W C
  have hT' : addOrderOf (e.symm T) = p := by rw [AddEquiv.addOrderOf_eq, hT]
  exact ⟨e.symm T, hT', by rw [← he p _ hp hT', e.apply_symm_apply]⟩

private lemma jInvIdentity_10 [CharZero K] (hvImpl : IsNonarchimedean v) {a b : K}
    (hab : a ^ 3 - b ^ 2 = 1728) (ha : v (a ^ 3) ≤ 1) :
    ∃ W : WeierstrassCurve K, W.Δ = 6 ^ 12 ∧ jInv W = a ^ 3 ∧ v W.b₂ ≤ 1 ∧ v W.b₄ ≤ 1 ∧
      v W.b₆ ≤ 1 ∧ v W.b₈ ≤ 1 := by
  have ha1Impl : v a ≤ 1 := by
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg a) three_ne_zero] at ha
  have hb1 : v b ≤ 1 := by
    have h1728 : v (-1728 : K) ≤ 1 := by
      rw [map_neg_eq_map]
      exact_mod_cast oneBound_109 hvImpl 1728
    have hb : v (b ^ 2) ≤ 1 := by
      rw [show b ^ 2 = a ^ 3 + -1728 by linear_combination -hab]
      exact (hvImpl _ _).trans (max_le ha h1728)
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg b) two_ne_zero] at hb
  let W : WeierstrassCurve K := ⟨0, 0, 0, -27 * a, -54 * b⟩
  have hΔ : W.Δ = 6 ^ 12 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    linear_combination 1259712 * hab
  refine ⟨W, hΔ, ?_, by simp [W, b₂], ?_, ?_, ?_⟩
  · rw [jInv, hΔ]
    simp only [W, c₄, b₂, b₄]
    ring
  · rw [show W.b₄ = -(54 * a) by simp only [W, b₄]; ring, map_neg_eq_map]
    exact (by exact_mod_cast mulBoundInProof_419 hvImpl 54 a : v (54 * a) ≤ v a).trans ha1Impl
  · rw [show W.b₆ = -(216 * b) by simp only [W, b₆]; ring, map_neg_eq_map]
    exact (by exact_mod_cast mulBoundInProof_419 hvImpl 216 b : v (216 * b) ≤ v b).trans hb1
  · rw [show W.b₈ = -(729 * a ^ 2) by simp only [W, b₈]; ring, map_neg_eq_map]
    have h : v ((729 : ℕ) * a ^ 2) ≤ v (a ^ 2) := mulBoundInProof_419 hvImpl 729 _
    rw [Nat.cast_ofNat, map_pow] at h
    refine h.trans ?_
    exact pow_le_one₀ (v.nonneg a) ha1Impl

private lemma jInvDistinct_5 (hvImpl : IsNonarchimedean v) {j : K} (hj : 1 < v j) :
    ∃ W : WeierstrassCurve K, W.Δ ≠ 0 ∧ jInv W = j ∧ CorollariesCondition_8 v W ∧ v W.b₈ = (v j)⁻¹ := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [map_zero] at hj
    linarith
  have hvj : v (j - 1728) = v j := by
    have h : v (-1728 : K) < v j := by
      rw [map_neg_eq_map]
      exact (by exact_mod_cast oneBound_109 hvImpl 1728 : v (1728 : K) ≤ 1).trans_lt hj
    rw [sub_eq_add_neg]
    exact hvImpl.add_eq_left_of_lt v.map_neg h
  have hd0Impl : j - 1728 ≠ 0 := by
    intro h
    rw [h, map_zero] at hvj
    linarith
  obtain ⟨τ, rfl⟩ : ∃ τ : K, τ⁻¹ + 1728 = j := ⟨(j - 1728)⁻¹, by rw [inv_inv, sub_add_cancel]⟩
  have inlInProof_57 : τ ≠ 0 := by
    rintro rfl
    simp at hd0Impl
  have hAddSubCancelRightIdentity : v τ = (v (τ⁻¹ + 1728))⁻¹ := by rw [← hvj, add_sub_cancel_right, map_inv₀, inv_inv]
  have hByIdentity_72 : v τ < 1 := by
    rw [hAddSubCancelRightIdentity]
    exact inv_lt_one_of_one_lt₀ hj
  have hAddIdentity_208 : v (1 + 1296 * τ) = 1 := by
    have h : v (1296 * τ) < v 1 := by
      rw [map_one]
      exact (by exact_mod_cast mulBoundInProof_419 hvImpl 1296 τ : v (1296 * τ) ≤ v τ).trans_lt hByIdentity_72
    exact (hvImpl.add_eq_left_of_lt v.map_neg h).trans (map_one v)
  let W : WeierstrassCurve K := ⟨1, 0, 0, -36 * τ, -τ⟩
  have hNormLtOne_3 : W.b₈ = -τ * (1 + 1296 * τ) := by
    simp only [W, b₈]
    ring
  have hMapMulIdentity_6 : v W.b₈ = v τ := by rw [hNormLtOne_3, map_mul, map_neg_eq_map, hAddIdentity_208, mul_one]
  have hGermIdentity : (τ⁻¹ + 1728) * τ = 1 + 1728 * τ := by rw [add_mul, inv_mul_cancel₀ inlInProof_57]
  have hΔ : W.Δ = (τ⁻¹ + 1728) ^ 2 * τ ^ 3 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    linear_combination (-τ * ((τ⁻¹ + 1728) * τ + 1 + 1728 * τ)) * hGermIdentity
  have hc₄ : W.c₄ = (τ⁻¹ + 1728) * τ := by
    simp only [W, c₄, b₂, b₄]
    linear_combination -hGermIdentity
  refine ⟨W, ?_, ?_, ⟨by simp [W, b₂], ?_, ?_, ?_, ?_⟩, hMapMulIdentity_6.trans hAddSubCancelRightIdentity⟩
  · rw [hΔ]
    exact mul_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ inlInProof_57)
  · rw [jInv, hΔ, hc₄]
    field_simp
  · rw [hMapMulIdentity_6, show W.b₄ = -(72 * τ) by simp only [W, b₄]; ring, map_neg_eq_map]
    exact_mod_cast mulBoundInProof_419 hvImpl 72 τ
  · rw [hMapMulIdentity_6, show W.b₆ = -(4 * τ) by simp only [W, b₆]; ring, map_neg_eq_map]
    exact_mod_cast mulBoundInProof_419 hvImpl 4 τ
  · rwa [hMapMulIdentity_6]
  · rw [hNormLtOne_3]
    refine mul_ne_zero (neg_ne_zero.mpr inlInProof_57) fun h ↦ ?_
    rw [h, map_zero] at hAddIdentity_208
    exact zero_ne_one hAddIdentity_208

theorem isAlgClosedExistsPowNatEq : CorollariesCondition_304 := by
  intro hV hN hI K _ _ _ v W hvImpl hΔ p T hp hp3 hT
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq W.Δ (by norm_num : 0 < 12)
    have h4 : (u ^ 4) ^ 3 = W.Δ := by rw [← hu]; ring
    have h6Impl : (u ^ 6) ^ 2 = W.Δ := by rw [← hu]; ring
    have ha : (W.c₄ / u ^ 4) ^ 3 = jInv W := by rw [jInv, div_pow, h4]
    have hab : (W.c₄ / u ^ 4) ^ 3 - (W.c₆ / u ^ 6) ^ 2 = 1728 := by
      rw [div_pow, div_pow, h4, h6Impl, div_sub_div_same, ← W.c_relation, mul_div_cancel_right₀ _ hΔ]
    obtain ⟨W', hValueNeZero_15, hj', hb₂, hNormLtOne, hNormLtOne_2, hNormLtOne_3⟩ := jInvIdentity_10 hvImpl hab (by rwa [ha])
    have hMapZeroDistinct_4 : W'.Δ ≠ 0 := by
      rw [hValueNeZero_15]
      exact pow_ne_zero _ (by norm_num)
    obtain ⟨C, rfl⟩ := existsVariableChange hΔ hMapZeroDistinct_4 (hj'.trans ha).symm
    obtain ⟨T', hT', hR⟩ := addOrderOfIdentity_3 hV W C hp T hT
    calc v 6 ^ (12 * (p - 1)) = v (C • W).Δ ^ (p - 1) := by rw [hValueNeZero_15, map_pow, ← pow_mul]
      _ ≤ v (icoTwoCubic W p T) := hR ▸ hI K v (C • W) hvImpl hMapZeroDistinct_4 hb₂ hNormLtOne hNormLtOne_2 hNormLtOne_3 p T' hp hp3 hT'
  · obtain ⟨W', hValueNeZero_15, hj', hN', hNormLtOne_3⟩ := jInvDistinct_5 hvImpl hj
    obtain ⟨C, rfl⟩ := existsVariableChange hΔ hValueNeZero_15 hj'.symm
    obtain ⟨T', hT', hR⟩ := addOrderOfIdentity_3 hV W C hp T hT
    have hj0 : 0 < v (jInv W) ^ (p - 1) := pow_pos (by linarith) _
    rw [hR]
    rcases hN K v (C • W) hvImpl hN' p T' hp hp3 hT' with h | h <;> rw [hNormLtOne_3, inv_pow] at h
    · exact Or.inl (by simpa only [one_mul] using (le_mul_inv_iff₀ hj0).mp h)
    · exact Or.inr (by rw [h, inv_mul_cancel₀ hj0.ne'])

end Corollaries
