module
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold


private lemma cexpLtOne_2 (w : ℂ) (hw : 0 < w.im) : ‖cexp (2 * π * Complex.I * w)‖ < 1 :=
  norm_exp_two_pi_I_lt_one ⟨w, hw⟩

private lemma cexpIdentity_13 (N : ℕ) (x : ℂ) :
    cexp (2 * π * Complex.I * (N * x)) = cexp (2 * π * Complex.I * x) ^ N := by
  rw [← Complex.exp_nat_mul]
  ring_nf

private lemma hasSumGtCexp_3 (w : ℂ) (hw : 0 < w.im) :
    HasSum (fun m : ℤ => 1 / (w + m) ^ 2)
      (-(4 * (π : ℂ) ^ 2) * ∑' k : ℕ, (k : ℂ) * cexp (2 * π * Complex.I * w) ^ k) := by
  have hs : Summable (fun m : ℤ => 1 / (w + m) ^ 2) := by
    have := EisensteinSeries.linear_right_summable w 1 (k := 2) le_rfl
    simpa [one_div] using this
  refine hs.hasSum_iff.mpr ?_
  have h := EisensteinSeries.qExpansion_identity (k := 1) le_rfl ⟨w, hw⟩
  simp only [pow_one] at h
  rw [h]
  congr 1
  simp only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, div_one]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma hasSumGtCexp_4 (w : ℂ) (hw : 0 < w.im) :
    HasSum (fun m : ℤ => 1 / (w - m) ^ 2)
      (-(4 * (π : ℂ) ^ 2) * ∑' k : ℕ, (k : ℂ) * cexp (2 * π * Complex.I * w) ^ k) := by
  have h := ((Equiv.neg ℤ).hasSum_iff (f := fun m : ℤ => 1 / (w + m) ^ 2)).mpr
    (hasSumGtCexp_3 w hw)
  convert h using 1
  funext m
  simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, sub_eq_add_neg]

private lemma hasSumGtPow_6 :
    HasSum (fun m : ℤ => 1 / (m : ℂ) ^ 2) ((π : ℂ) ^ 2 / 3) := by
  have h6Impl : HasSum (fun n : ℕ => 1 / ((n : ℤ) : ℂ) ^ 2) ((π : ℂ) ^ 2 / 6) := by
    have := Complex.hasSum_ofReal.mpr hasSum_zeta_two
    push_cast at this
    simpa only [Int.cast_natCast] using this
  have hMulLeOne_2 : HasSum (fun n : ℕ => 1 / ((-((n : ℤ) + 1) : ℤ) : ℂ) ^ 2) ((π : ℂ) ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr h6Impl
    have e : ∀ n : ℕ, 1 / ((-((n : ℤ) + 1) : ℤ) : ℂ) ^ 2 = 1 / (((n + 1 : ℕ) : ℤ) : ℂ) ^ 2 := by
      intro n
      push_cast
      ring
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Int.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h
    simpa only [e] using h
  have h := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => 1 / (m : ℂ) ^ 2) h6Impl hMulLeOne_2
  convert h using 1
  ring

private lemma normLePow_34 {y : ℂ} {a b : ℝ} (n k : ℕ) (ha0 : 0 ≤ a) (ha1Impl : a ≤ 1)
    (hb : 0 ≤ b) (hy : ‖y‖ ≤ b * a ^ n) : ‖y ^ (k + 1)‖ ≤ b ^ (k + 1) * a ^ n := by
  rw [norm_pow]
  calc ‖y‖ ^ (k + 1) ≤ (b * a ^ n) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hy _
    _ = b ^ (k + 1) * (a ^ n) ^ (k + 1) := mul_pow _ _ _
    _ ≤ b ^ (k + 1) * a ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one (pow_nonneg ha0 _) (pow_le_one₀ ha0 ha1Impl)
        (Nat.succ_ne_zero k)) (pow_nonneg hb _)

private lemma summableGtMulIdentity_2 {u q : ℂ} (hu : ‖u‖ < 1) (hb : ‖u⁻¹ * q‖ < 1)
    (hu0 : u ≠ 0) :
    Summable (fun mulIdentity_16 : ℕ × ℕ => ((mulIdentity_16.2 + 1 : ℕ) : ℂ) *
      (u ^ (mulIdentity_16.2 + 1) + u⁻¹ ^ (mulIdentity_16.2 + 1) - 2) * q ^ ((mulIdentity_16.1 + 1) * (mulIdentity_16.2 + 1))) := by
  have ha0 : 0 ≤ ‖q‖ := norm_nonneg _
  have hb0Impl : 0 ≤ ‖u⁻¹ * q‖ := norm_nonneg _
  have hab : ‖q‖ ≤ ‖u⁻¹ * q‖ := by
    have e : ‖q‖ = ‖u‖ * ‖u⁻¹ * q‖ := by
      rw [← norm_mul, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    rw [e]
    exact mul_le_of_le_one_left hb0Impl hu.le
  have ha1Impl : ‖q‖ < 1 := hab.trans_lt hb
  have hS : Summable (fun mulIdentity_16 : ℕ × ℕ =>
      ‖q‖ ^ mulIdentity_16.1 * (4 * ((mulIdentity_16.2 + 1 : ℕ) : ℝ) * ‖u⁻¹ * q‖ ^ (mulIdentity_16.2 + 1))) := by
    refine Summable.mul_of_nonneg (f := fun n => ‖q‖ ^ n)
      (g := fun k => 4 * ((k + 1 : ℕ) : ℝ) * ‖u⁻¹ * q‖ ^ (k + 1)) ?_ ?_ ?_ ?_
    · exact summable_geometric_of_lt_one ha0 ha1Impl
    · have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one 1
        (r := ‖u⁻¹ * q‖) (by rw [Real.norm_eq_abs, abs_of_nonneg hb0Impl]; exact hb))
      convert h.mul_left 4 using 1
      funext k
      simp only [pow_one]
      ring
    · exact fun n => pow_nonneg ha0 n
    · exact fun k => mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg hb0Impl _)
  refine Summable.of_norm_bounded hS ?_
  rintro ⟨n, k⟩
  dsimp only
  have e : ((k + 1 : ℕ) : ℂ) * (u ^ (k + 1) + u⁻¹ ^ (k + 1) - 2) * q ^ ((n + 1) * (k + 1)) =
      ((k + 1 : ℕ) : ℂ) * ((u * q ^ (n + 1)) ^ (k + 1) + (u⁻¹ * q ^ (n + 1)) ^ (k + 1) -
        2 * (q ^ (n + 1)) ^ (k + 1)) := by
    rw [pow_mul, mul_pow, mul_pow]
    ring
  have h2 : ‖u * q ^ (n + 1)‖ ≤ ‖u⁻¹ * q‖ * ‖q‖ ^ n := by
    rw [norm_mul, norm_pow, pow_succ]
    calc ‖u‖ * (‖q‖ ^ n * ‖q‖) ≤ 1 * (‖q‖ ^ n * ‖q‖) :=
          mul_le_mul_of_nonneg_right hu.le (by positivity)
      _ = ‖q‖ * ‖q‖ ^ n := by ring
      _ ≤ ‖u⁻¹ * q‖ * ‖q‖ ^ n := mul_le_mul_of_nonneg_right hab (by positivity)
  have h1 : ‖u⁻¹ * q ^ (n + 1)‖ ≤ ‖u⁻¹ * q‖ * ‖q‖ ^ n := by
    rw [show u⁻¹ * q ^ (n + 1) = (u⁻¹ * q) * q ^ n by ring, norm_mul, norm_pow]
  have h0 : ‖q ^ (n + 1)‖ ≤ ‖u⁻¹ * q‖ * ‖q‖ ^ n := by
    rw [norm_pow, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hab (by positivity)
  have t2 := normLePow_34 n k ha0 ha1Impl.le hb0Impl h2
  have t1 := normLePow_34 n k ha0 ha1Impl.le hb0Impl h1
  have t0 := normLePow_34 n k ha0 ha1Impl.le hb0Impl h0
  rw [e, norm_mul, Complex.norm_natCast]
  have tt : ‖(u * q ^ (n + 1)) ^ (k + 1) + (u⁻¹ * q ^ (n + 1)) ^ (k + 1) -
      2 * (q ^ (n + 1)) ^ (k + 1)‖ ≤ 4 * (‖u⁻¹ * q‖ ^ (k + 1) * ‖q‖ ^ n) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := norm_add_le ((u * q ^ (n + 1)) ^ (k + 1)) ((u⁻¹ * q ^ (n + 1)) ^ (k + 1))
    linarith
  calc (((k + 1 : ℕ) : ℝ)) * ‖(u * q ^ (n + 1)) ^ (k + 1) + (u⁻¹ * q ^ (n + 1)) ^ (k + 1) -
      2 * (q ^ (n + 1)) ^ (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * (4 * (‖u⁻¹ * q‖ ^ (k + 1) * ‖q‖ ^ n)) :=
        mul_le_mul_of_nonneg_left tt (Nat.cast_nonneg _)
    _ = ‖q‖ ^ n * (4 * ((k + 1 : ℕ) : ℝ) * ‖u⁻¹ * q‖ ^ (k + 1)) := by ring

private lemma hasSumGtSum_4 {u q : ℂ} (n : ℕ) (h2 : ‖u * q ^ (n + 1)‖ < 1)
    (h1 : ‖u⁻¹ * q ^ (n + 1)‖ < 1) (h0 : ‖q ^ (n + 1)‖ < 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * (u ^ (k + 1) + u⁻¹ ^ (k + 1) - 2) *
        q ^ ((n + 1) * (k + 1)))
      ((∑' k : ℕ, (k : ℂ) * (u * q ^ (n + 1)) ^ k) + (∑' k : ℕ, (k : ℂ) * (u⁻¹ * q ^ (n + 1)) ^ k) -
        2 * ∑' k : ℕ, (k : ℂ) * (q ^ (n + 1)) ^ k) := by
  have s2 := (summable_pow_mul_geometric_of_norm_lt_one 1 h2).hasSum
  have s1 := (summable_pow_mul_geometric_of_norm_lt_one 1 h1).hasSum
  have s0 := (summable_pow_mul_geometric_of_norm_lt_one 1 h0).hasSum
  simp only [pow_one] at s2 s1 s0
  have G := (hasSum_nat_add_iff' 1).mpr ((s2.add s1).sub (s0.mul_left 2))
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero, mul_zero,
    sub_zero] at G
  convert G using 1
  funext k
  rw [pow_mul, mul_pow, mul_pow]
  ring

private noncomputable def corollariesInProof_351 (τ : ℍ) (z : ℂ) (x : ℤ × ℤ) : ℂ :=
  1 / (z - ((x.1 : ℂ) + (x.2 : ℂ) * τ)) ^ 2 - 1 / ((x.1 : ℂ) + (x.2 : ℂ) * τ) ^ 2

private lemma hasSumGtCexp (τ : ℍ) (z : ℂ) (h0 : 0 < z.im) :
    HasSum (fun m : ℤ => corollariesInProof_351 τ z (m, 0)) (-(4 * (π : ℂ) ^ 2) *
      (1 / 12 + cexp (2 * π * Complex.I * z) / (1 - cexp (2 * π * Complex.I * z)) ^ 2)) := by
  have hA := hasSumGtCexp_4 z h0
  rw [(hasSum_coe_mul_geometric_of_norm_lt_one (cexpLtOne_2 z h0)).tsum_eq] at hA
  convert hA.sub hasSumGtPow_6 using 1
  · funext m
    simp [corollariesInProof_351]
  · ring

private lemma hasSumGtCexp_2 (τ : ℍ) (z : ℂ) (h1 : z.im < τ.im) (n : ℕ) :
    HasSum (fun m : ℤ => corollariesInProof_351 τ z (m, ((n + 1 : ℕ) : ℤ))) (-(4 * (π : ℂ) ^ 2) *
      ((∑' k : ℕ, (k : ℂ) * ((cexp (2 * π * Complex.I * z))⁻¹ *
          cexp (2 * π * Complex.I * τ) ^ (n + 1)) ^ k) -
        ∑' k : ℕ, (k : ℂ) * (cexp (2 * π * Complex.I * τ) ^ (n + 1)) ^ k)) := by
  have hτ := τ.im_pos
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hAddEqBy_5 : 0 < (((n + 1 : ℕ) : ℂ) * τ).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
      UpperHalfPlane.coe_im]
    push_cast
    positivity
  have hAddEqBy_137 : 0 < (((n + 1 : ℕ) : ℂ) * τ - z).im := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero, UpperHalfPlane.coe_im]
    push_cast
    nlinarith
  have hA := hasSumGtCexp_3 _ hAddEqBy_137
  have hB := hasSumGtCexp_3 _ hAddEqBy_5
  rw [mul_sub, Complex.exp_sub, cexpIdentity_13, div_eq_inv_mul] at hA
  rw [cexpIdentity_13] at hB
  convert hA.sub hB using 1
  · funext m
    simp only [corollariesInProof_351]
    push_cast
    ring
  · ring

private lemma hasSumGtCexp_5 (τ : ℍ) (z : ℂ) (h0 : 0 < z.im) (n : ℕ) :
    HasSum (fun m : ℤ => corollariesInProof_351 τ z (m, -((n + 1 : ℕ) : ℤ))) (-(4 * (π : ℂ) ^ 2) *
      ((∑' k : ℕ, (k : ℂ) * (cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * τ) ^ (n + 1)) ^ k) -
        ∑' k : ℕ, (k : ℂ) * (cexp (2 * π * Complex.I * τ) ^ (n + 1)) ^ k)) := by
  have hτ := τ.im_pos
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hAddEqBy_5 : 0 < (((n + 1 : ℕ) : ℂ) * τ).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
      UpperHalfPlane.coe_im]
    push_cast
    positivity
  have hAddEqBy_227 : 0 < (z + ((n + 1 : ℕ) : ℂ) * τ).im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero, UpperHalfPlane.coe_im]
    push_cast
    positivity
  have hA := hasSumGtCexp_4 _ hAddEqBy_227
  have hB := hasSumGtCexp_4 _ hAddEqBy_5
  rw [mul_add, Complex.exp_add, cexpIdentity_13] at hA
  rw [cexpIdentity_13] at hB
  convert hA.sub hB using 1
  · funext m
    simp only [corollariesInProof_351]
    push_cast
    ring
  · ring

theorem summableEqCexp_2 (τ : ℍ) (z : ℂ) (h0 : 0 < z.im) (h1 : z.im < τ.im) :
    Summable (fun mulIdentity_16 : ℕ × ℕ => ((mulIdentity_16.2 + 1 : ℕ) : ℂ) *
        (cexp (2 * π * Complex.I * z) ^ (mulIdentity_16.2 + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (mulIdentity_16.2 + 1) - 2) *
        cexp (2 * π * Complex.I * τ) ^ ((mulIdentity_16.1 + 1) * (mulIdentity_16.2 + 1))) ∧
    (periodPair_3 τ).weierstrassP z = -(4 * (π : ℂ) ^ 2) * (1 / 12 +
      cexp (2 * π * Complex.I * z) / (1 - cexp (2 * π * Complex.I * z)) ^ 2 +
      ∑' mulIdentity_16 : ℕ × ℕ, ((mulIdentity_16.2 + 1 : ℕ) : ℂ) *
        (cexp (2 * π * Complex.I * z) ^ (mulIdentity_16.2 + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (mulIdentity_16.2 + 1) - 2) *
        cexp (2 * π * Complex.I * τ) ^ ((mulIdentity_16.1 + 1) * (mulIdentity_16.2 + 1))) := by
  have hu := cexpLtOne_2 z h0
  have hu0 : cexp (2 * π * Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have hLogBound_46 : (cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ) =
      cexp (2 * π * Complex.I * ((τ : ℂ) - z)) := by
    rw [mul_sub, Complex.exp_sub, div_eq_inv_mul]
  have hSubgroupIdentity : 0 < ((τ : ℂ) - z).im := by
    simp only [Complex.sub_im, UpperHalfPlane.coe_im]
    linarith
  have hb : ‖(cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ)‖ < 1 := by
    rw [hLogBound_46]
    exact cexpLtOne_2 _ hSubgroupIdentity
  have hF := summableGtMulIdentity_2 hu hb hu0
  refine ⟨hF, ?_⟩
  have hP := (periodPair_3 τ).hasSum_weierstrassP z
  have hf : HasSum (corollariesInProof_351 τ z) ((periodPair_3 τ).weierstrassP z) := by
    have h := ((periodPair_3 τ).latticeEquivProd.symm.toEquiv.hasSum_iff
      (f := fun l : (periodPair_3 τ).lattice => 1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)).mpr hP
    convert h using 1
    funext x
    have e1 : (periodPair_3 τ).ω₁ = 1 := rfl
    have e2 : (periodPair_3 τ).ω₂ = τ := rfl
    simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, PeriodPair.latticeEquiv_symm_apply,
      e1, e2, mul_one, corollariesInProof_351]
  have hg := ((Equiv.prodComm ℤ ℤ).hasSum_iff (f := corollariesInProof_351 τ z)).mpr hf
  have hR : HasSum (fun n : ℤ => ∑' m : ℤ, corollariesInProof_351 τ z (m, n)) ((periodPair_3 τ).weierstrassP z) :=
    hg.prod_fiberwise fun n => (hg.summable.prod_factor n).hasSum
  have h3 := (hasSum_nat_add_iff' 1).mpr hR.nat_add_neg
  have hR0Impl := (hasSumGtCexp τ z h0).tsum_eq
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, hR0Impl] at h3
  have hCorollaries : ∀ n : ℕ, ∑' m : ℤ, corollariesInProof_351 τ z (m, ((n + 1 : ℕ) : ℤ)) +
      ∑' m : ℤ, corollariesInProof_351 τ z (m, -((n + 1 : ℕ) : ℤ)) = -(4 * (π : ℂ) ^ 2) *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (cexp (2 * π * Complex.I * z) ^ (k + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (k + 1) - 2) *
          cexp (2 * π * Complex.I * τ) ^ ((n + 1) * (k + 1)) := by
    intro n
    have hq1Impl : ‖cexp (2 * π * Complex.I * τ) ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (cexpLtOne_2 _ τ.im_pos) (Nat.succ_ne_zero n)
    have hq2Impl : ‖cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * τ) ^ (n + 1)‖ < 1 := by
      rw [norm_mul]
      calc ‖cexp (2 * π * Complex.I * z)‖ * ‖cexp (2 * π * Complex.I * τ) ^ (n + 1)‖
          ≤ ‖cexp (2 * π * Complex.I * z)‖ * 1 := mul_le_mul_of_nonneg_left hq1Impl.le (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hu
    have hq3 : ‖(cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ) ^ (n + 1)‖ < 1 := by
      rw [show (cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ) ^ (n + 1) =
          ((cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ)) *
            cexp (2 * π * Complex.I * τ) ^ n by ring, norm_mul, norm_pow]
      calc ‖(cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ)‖ *
            ‖cexp (2 * π * Complex.I * τ)‖ ^ n
          ≤ ‖(cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ)‖ * 1 :=
            mul_le_mul_of_nonneg_left
              (pow_le_one₀ (norm_nonneg _) (cexpLtOne_2 _ τ.im_pos).le) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hb
    rw [(hasSumGtCexp_2 τ z h1 n).tsum_eq, (hasSumGtCexp_5 τ z h0 n).tsum_eq,
      (hasSumGtSum_4 n hq2Impl hq3 hq1Impl).tsum_eq]
    ring
  simp only [hCorollaries] at h3
  have h4 := h3.tsum_eq
  rw [tsum_mul_left] at h4
  rw [hF.tsum_prod' fun n => hF.prod_factor n]
  linear_combination -h4

end Corollaries
