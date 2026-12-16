module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve

private lemma unfoldWeierstrassCurveEq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrassCurve_2 j₀ t).map f = weierstrassCurve_2 j₀ (f t) := by
  unfold weierstrassCurve_2
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private lemma twoCubicIdentity_3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (x : R) : twoCubic (W.map f) (f x) = f (twoCubic W x) := by
  simp [twoCubic, map_b₂, map_b₄, map_b₆, map_ofNat]

open Classical in
private lemma icoXRepEqIco_2 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ)
    (P : W.toAffine.Point) (xs : ℕ → F) (hxs : ∀ k ∈ Finset.Ico 1 p, (k • P).xRep 0 = xs k)
    (hΔ : W.Δ ≠ 0) (hp : 0 < p) :
    icoXRep W p P * W.Δ ^ p =
      (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * xs k ^ 2 + W.b₂ * xs k + W.b₄)) ^ 3 *
        (∏ k ∈ Finset.Ico 1 p, twoCubic W (xs k)) ^ 2 := by
  unfold icoXRep icoTwoCubic
  rw [Finset.sum_congr rfl fun k hk => by rw [hxs k hk],
    Finset.prod_congr rfl fun k hk => by rw [hxs k hk]]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  field_simp
  ring

private lemma valueNeZero_160 (K : Type) [Field K] [CharZero K] (j₀ : ℤ) :
    (weierstrassCurve_2 j₀ (0 : K)).Δ ≠ 0 := by
  unfold weierstrassCurve_2
  split_ifs <;> simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

open Classical in
private lemma constantCoeffEqIcoXRep {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (hp : 0 < p) (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point)
    (T₀ : (weierstrassCurve_2 j₀ (0 : K)).toAffine.Point) (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (icoConstantCoeff : ∀ k ∈ Finset.Ico 1 p, constantCoeff (xs k) = (k • T₀).xRep 0) (J : K⟦X⟧)
    (hJImpl : icoXRep (weierstrassCurveLaurentSeries K j₀) p T = HahnSeries.ofPowerSeries ℤ K J) :
    constantCoeff J = icoXRep (weierstrassCurve_2 j₀ (0 : K)) p T₀ := by
  set ψ := HahnSeries.ofPowerSeries ℤ K
  set W₀ : WeierstrassCurve K⟦X⟧ := weierstrassCurve_2 j₀ (X : K⟦X⟧)
  have hE : weierstrassCurveLaurentSeries K j₀ = W₀.map ψ := by
    rw [unfoldWeierstrassCurveEq, HahnSeries.ofPowerSeries_X]
  have distInProof_12 : weierstrassCurve_2 j₀ (0 : K) = W₀.map constantCoeff := by
    rw [unfoldWeierstrassCurveEq, constantCoeff_X]
  have weierstrassCurve_32 : constantCoeff W₀.Δ ≠ 0 := by
    rw [← map_Δ, ← distInProof_12]; exact valueNeZero_160 K j₀
  have hMapZeroDistinct_15 : W₀.Δ ≠ 0 := fun h => weierstrassCurve_32 (by rw [h, map_zero])
  have hc₄ : (weierstrassCurveLaurentSeries K j₀).c₄ = ψ W₀.c₄ := by rw [hE, map_c₄]
  have hb₂ : (weierstrassCurveLaurentSeries K j₀).b₂ = ψ W₀.b₂ := by rw [hE, map_b₂]
  have hNormLtOne : (weierstrassCurveLaurentSeries K j₀).b₄ = ψ W₀.b₄ := by rw [hE, map_b₄]
  have hΔ : (weierstrassCurveLaurentSeries K j₀).Δ = ψ W₀.Δ := by rw [hE, map_Δ]
  have htc : ∀ x, twoCubic (weierstrassCurveLaurentSeries K j₀) (ψ x) = ψ (twoCubic W₀ x) := by
    intro x; rw [hE, twoCubicIdentity_3]
  have hCast_2 : ψ W₀.Δ ≠ 0 := by
    rw [ne_eq, ← map_zero ψ]
    exact fun h => hMapZeroDistinct_15 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h)
  have hL := icoXRepEqIco_2 (weierstrassCurveLaurentSeries K j₀) p T (fun k => ψ (xs k)) hxs
    (by rw [hΔ]; exact hCast_2) hp
  rw [hJImpl, hc₄, hb₂, hNormLtOne, hΔ, Finset.prod_congr rfl fun k _ => htc (xs k)] at hL
  have hN : J * W₀.Δ ^ p = (W₀.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + W₀.b₂ * xs k + W₀.b₄)) ^ 3 *
        (∏ k ∈ Finset.Ico 1 p, twoCubic W₀ (xs k)) ^ 2 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simpa [map_mul, map_pow, map_add, map_sum, map_prod, map_ofNat] using hL
  have hc := congrArg constantCoeff hN
  simp only [map_mul, map_pow, map_add, map_sum, map_prod, map_ofNat] at hc
  have hR := icoXRepEqIco_2 (weierstrassCurve_2 j₀ (0 : K)) p T₀ (fun k => constantCoeff (xs k))
    (fun k hk => (icoConstantCoeff k hk).symm) (valueNeZero_160 K j₀) hp
  have hConstantCoeffIdentity_4 : (weierstrassCurve_2 j₀ (0 : K)).c₄ = constantCoeff W₀.c₄ := by rw [distInProof_12, map_c₄]
  have hConstantCoeffIdentity_6 : (weierstrassCurve_2 j₀ (0 : K)).b₂ = constantCoeff W₀.b₂ := by rw [distInProof_12, map_b₂]
  have hConstantCoeffIdentity_2 : (weierstrassCurve_2 j₀ (0 : K)).b₄ = constantCoeff W₀.b₄ := by rw [distInProof_12, map_b₄]
  have hConstantCoeffIdentity_7 : (weierstrassCurve_2 j₀ (0 : K)).Δ = constantCoeff W₀.Δ := by rw [distInProof_12, map_Δ]
  have hTwoCubicIdentity : ∀ x, twoCubic (weierstrassCurve_2 j₀ (0 : K)) (constantCoeff x) =
      constantCoeff (twoCubic W₀ x) := by
    intro x; rw [distInProof_12, twoCubicIdentity_3]
  rw [hConstantCoeffIdentity_4, hConstantCoeffIdentity_6, hConstantCoeffIdentity_2, hConstantCoeffIdentity_7, Finset.prod_congr rfl fun k _ => hTwoCubicIdentity (xs k)] at hR
  exact mul_right_cancel₀ (pow_ne_zero p weierstrassCurve_32) (hc.trans hR.symm)

private lemma valueNeZero_648 (K : Type) [Field K] [CharZero K] (j₀ : ℤ) :
    (weierstrassCurve_2 j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
  intro h
  apply valueNeZero_160 K j₀
  have e : weierstrassCurve_2 j₀ (0 : K) = (weierstrassCurve_2 j₀ (X : K⟦X⟧)).map constantCoeff := by
    rw [unfoldWeierstrassCurveEq, constantCoeff_X]
  rw [e, map_Δ, h, map_zero]

private lemma polynomialIdentity_91 (K : Type) [Field K] (j₀ : ℤ) :
    weierstrassCurveLaurentSeries K j₀ = (weierstrassCurve_2 j₀ (X : K⟦X⟧)).map (HahnSeries.ofPowerSeries ℤ K) := by
  rw [unfoldWeierstrassCurveEq, HahnSeries.ofPowerSeries_X]

private lemma jInvEqHahnSeries_4 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (S : K⟦X⟧)
    (h : (weierstrassCurve_2 j₀ (X : K⟦X⟧)).c₄ ^ 3 = (S + (j₀ : K⟦X⟧)) * (weierstrassCurve_2 j₀ (X : K⟦X⟧)).Δ) :
    jInv (weierstrassCurveLaurentSeries K j₀) - (j₀ : LaurentSeries K) = HahnSeries.ofPowerSeries ℤ K S := by
  have hΔ : HahnSeries.ofPowerSeries ℤ K (weierstrassCurve_2 j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
    rw [ne_eq, ← map_zero (HahnSeries.ofPowerSeries ℤ K)]
    exact fun h' => valueNeZero_648 K j₀
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h')
  unfold jInv
  rw [polynomialIdentity_91, map_c₄, map_Δ, sub_eq_iff_eq_add, div_eq_iff hΔ, ← map_pow, h,
    map_mul, map_add, map_intCast]

private lemma jInvEqHahnSeries_6 (K : Type) [Field K] [CharZero K] :
    jInv (weierstrassCurveLaurentSeries K 1728) - ((1728 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K ((1728 : K) • (X ^ 2 * (1 - X ^ 2)⁻¹)) := by
  apply jInvEqHahnSeries_4
  have hvImpl : (1 - X ^ 2 : K⟦X⟧) * (1 - X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simp only [weierstrassCurve_2, ite_true, WeierstrassCurve.c₄, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈,
    smul_eq_C_mul, map_ofNat]
  push_cast
  linear_combination (-(2176782336 : K⟦X⟧) * X ^ 2) * hvImpl

private lemma jInvEqHahnSeries_5 (K : Type) [Field K] [CharZero K] :
    jInv (weierstrassCurveLaurentSeries K 0) - ((0 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K ((-1728 : K) • (X ^ 3 * (1 - X ^ 3)⁻¹)) := by
  apply jInvEqHahnSeries_4
  have hvImpl : (1 - X ^ 3 : K⟦X⟧) * (1 - X ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simp only [weierstrassCurve_2, show ((0 : ℤ) = 1728) = False by decide, ite_false,
    WeierstrassCurve.c₄, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, smul_eq_C_mul, map_neg, map_ofNat]
  push_cast
  linear_combination (-(2176782336 : K⟦X⟧) * X ^ 3) * hvImpl

private lemma subEqPowerSeries {K : Type} [Field K] (J : K⟦X⟧) (ζ : K) (e : ℕ) (he : e ≠ 0)
    (j : K) (hJImpl : rescale ζ J = J) (hζ : ∀ n, ¬ e ∣ n → ζ ^ n ≠ 1) (h0 : constantCoeff J = j) :
    J - C j =
      (PowerSeries.mk fun m => if m = 0 then 0 else coeff (e * m) J).subst ((X : K⟦X⟧) ^ e) := by
  ext n
  rw [coeff_subst_X_pow he, map_sub, coeff_C]
  by_cases hn : e ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [ite_eq_left_of_eq_true _ _ (eq_true (dvd_mul_right e m)), coeff_mk,
      Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero he)]
    by_cases hm : m = 0
    · subst hm; simp [h0]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm),
        ite_eq_right_of_eq_false _ _ (eq_false (mul_ne_zero he hm)), sub_zero]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h : n = 0 => hn (h ▸ dvd_zero e))), sub_zero]
    have h1 := congrArg (coeff n) hJImpl
    rw [coeff_rescale] at h1
    have h2 : (ζ ^ n - 1) * coeff n J = 0 := by rw [sub_mul, h1]; ring
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (hζ n hn))

private lemma truncIdentity_15 {K : Type} [Field K] (φ : K⟦X⟧) (μ : ℕ) :
    φ = (trunc μ φ : K⟦X⟧) + X ^ μ * PowerSeries.mk fun n => coeff (n + μ) φ := by
  ext n
  rw [map_add, Polynomial.coeff_coe, coeff_trunc, coeff_X_pow_mul', coeff_mk]
  by_cases h : n < μ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega)), zero_add, Nat.sub_add_cancel (by omega)]

private lemma polynomialEqPowerSeries {K : Type} [Field K] (φ S : K⟦X⟧) (hS : HasSubst S)
    (μ : ℕ) : φ.subst S - Polynomial.aeval S (trunc μ φ) =
      S ^ μ * (PowerSeries.mk fun n => coeff (n + μ) φ).subst S := by
  nth_rw 1 [truncIdentity_15 φ μ]
  rw [subst_add hS, subst_mul hS, subst_pow hS, subst_X hS, subst_coe hS]
  ring

private lemma constantCoeffEqHasSubst {K : Type} [Field K] (J : K⟦X⟧) (j c ζ : K) (e : ℕ)
    (he : e ≠ 0) (hc : c ≠ 0) (hJImpl : rescale ζ J = J) (hζ : ∀ n, ¬ e ∣ n → ζ ^ n ≠ 1)
    (h0 : constantCoeff J = j) :
    ∃ φ : K⟦X⟧, constantCoeff φ = 0 ∧ HasSubst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) ∧
      φ.subst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) = J - C j := by
  have hvImpl : (1 - X : K⟦X⟧) * (1 - X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  set σ : K⟦X⟧ := c • (X * (1 - X)⁻¹) with hRoots_5
  have algebraMapInProof_146 : constantCoeff σ = 0 := by simp [σ]
  have hCoeffIdentity_78 : coeff 1 σ = c := by
    simp [σ, coeff_succ_X_mul]
  have hσ1 : IsUnit (coeff 1 σ) := by rw [hCoeffIdentity_78]; exact hc.isUnit
  have hXe : HasSubst ((X : K⟦X⟧) ^ e) := HasSubst.X_pow he
  have hw : (1 - X ^ e : K⟦X⟧) * (1 - X ^ e)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [zero_pow he])
  have hValueNonneg_75 : σ.subst ((X : K⟦X⟧) ^ e) = c • (X ^ e * (1 - X ^ e)⁻¹) := by
    have h1 : σ * (1 - X) = c • X := by
      rw [hRoots_5, smul_mul_assoc, mul_assoc, mul_comm _ (1 - X), hvImpl, mul_one]
    clear_value σ
    have h2 := congrArg (substAlgHom hXe) h1
    simp only [map_mul, map_sub, map_one, map_smul, substAlgHom_X, coe_substAlgHom] at h2
    calc σ.subst ((X : K⟦X⟧) ^ e)
        = σ.subst ((X : K⟦X⟧) ^ e) * (1 - X ^ e) * (1 - X ^ e)⁻¹ := by rw [mul_assoc, hw, mul_one]
      _ = c • (X ^ e * (1 - X ^ e)⁻¹) := by rw [h2, smul_mul_assoc]
  have hSsubImpl : HasSubst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp [zero_pow he])
  set H : K⟦X⟧ := PowerSeries.mk fun m => if m = 0 then 0 else coeff (e * m) J
  have hH := subEqPowerSeries J ζ e he j hJImpl hζ h0
  refine ⟨H.subst (σ.substInvOfIsUnit hσ1), ?_, hSsubImpl, ?_⟩
  · exact constantCoeff_subst_eq_zero (constantCoeff_substInvOfIsUnit _ _) H (by simp [H])
  · rw [← hValueNonneg_75, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' algebraMapInProof_146) hXe,
      subst_comp_subst_apply (HasSubst.substInvOfIsUnit σ hσ1)
        (HasSubst.of_constantCoeff_zero' algebraMapInProof_146),
      subst_substInvOfIsUnit_left σ algebraMapInProof_146 hσ1, X_subst, hH]

private lemma polynomialEqHahnSeries {K : Type} [Field K] (S : K⟦X⟧) (P : Polynomial K) :
    Polynomial.aeval (HahnSeries.ofPowerSeries ℤ K S) P =
      HahnSeries.ofPowerSeries ℤ K (Polynomial.aeval S P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1

private lemma powNeOne_4 {K : Type} [Field K] [CharZero K] (θ : K)
    (hθ : θ ^ 2 + θ + 1 = 0) : ∀ n, ¬ 3 ∣ n → θ ^ n ≠ 1 := by
  have h3 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
  intro n hn h
  have hmodImpl : θ ^ n = θ ^ (n % 3) := by
    conv_lhs => rw [← Nat.mod_add_div n 3]
    rw [pow_add, pow_mul, h3, one_pow, mul_one]
  have hNeInProof_9 : (3 : K) ≠ 0 := by norm_num
  rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with hr | hr
  · rw [hmodImpl, hr, pow_one] at h
    exact hNeInProof_9 (by linear_combination hθ - (θ + 2) * h)
  · rw [hmodImpl, hr] at h
    exact hNeInProof_9 (by linear_combination (θ - 1) * h - (θ - 2) * hθ)

private lemma powNeOne_5 {K : Type} [Field K] [CharZero K] :
    ∀ n, ¬ 2 ∣ n → (-1 : K) ^ n ≠ 1 := by
  intro n hn
  rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
  norm_num

open Classical in
theorem hPBound_3 : CorollariesCondition_281 := by
  intro hPBound_6 withTopInProof_4 existsOfLeOne K _ _ p j₀ a b l θ T x₁ toAffinePoint_54 hp hPBound hπ hT h₁ hₗ matrixZMod_46
  obtain ⟨T₀, hT₀, hk⟩ := hPBound_6 K j₀ p T x₁ hp hPBound hT h₁
  choose! xs hxs icoConstantCoeff using hk
  obtain ⟨J, hJImpl, hHPBound⟩ := withTopInProof_4 K p j₀ a b l θ T x₁ toAffinePoint_54 hp hPBound hπ hT h₁ hₗ matrixZMod_46
    fun k hk hkp => ⟨xs k, (hxs k hk hkp)⟩
  have hinj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
  have hlpImpl : 0 < l % p := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hdl : (p : ℤ) ∣ l := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
    have h1 : (p : ℤ) ∣ 1 := by
      rcases hπ.1 with ⟨-, -, -, hd⟩ | ⟨-, -, -, hd⟩
      · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
      · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
    have : p ∣ 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hArithmeticRothIdentity_4 : xs 1 = x₁ := by
    apply hinj
    rw [← hxs 1 one_pos hp.one_lt, one_smul, h₁]
  have hHasSubst : xs (l % p) = toAffinePoint_54 := by
    apply hinj
    rw [← hxs (l % p) hlpImpl (Nat.mod_lt _ hp.pos), ← hT, mod_addOrderOf_nsmul, hₗ]
  have hXRepIdentity_2 : (l • T₀).xRep 0 = corollariesInProof_9 j₀ θ (T₀.xRep 0) := by
    have e1 := icoConstantCoeff 1 one_pos hp.one_lt
    have el := icoConstantCoeff (l % p) hlpImpl (Nat.mod_lt _ hp.pos)
    rw [hArithmeticRothIdentity_4, one_smul] at e1
    rw [hHasSubst, ← hT₀, mod_addOrderOf_nsmul] at el
    rw [← el, ← e1]
    exact matrixZMod_46
  have hJ0Impl : constantCoeff J = j₀ := by
    rw [constantCoeffEqIcoXRep j₀ p hp.pos T T₀ xs (fun k hk => hxs k (by
        simp at hk; omega) (by simp at hk; omega)) (fun k hk => icoConstantCoeff k (by
        simp at hk; omega) (by simp at hk; omega)) J hJImpl]
    exact existsOfLeOne K p j₀ a b l θ T₀ hp hPBound hπ hT₀ hXRepIdentity_2
  obtain ⟨c, ζ, e, he, hc, hArithmeticIdentity_4, hζ, hHasSubst_2⟩ : ∃ (c ζ : K) (e : ℕ), e ≠ 0 ∧ c ≠ 0 ∧
      rescale ζ J = J ∧ (∀ n, ¬ e ∣ n → ζ ^ n ≠ 1) ∧
      jInv (weierstrassCurveLaurentSeries K j₀) - (j₀ : LaurentSeries K) =
        HahnSeries.ofPowerSeries ℤ K (c • (X ^ e * (1 - X ^ e)⁻¹)) := by
    rcases hπ.1 with ⟨rfl, -, -, -⟩ | ⟨rfl, hθ, -, -⟩
    · exact ⟨1728, -1, 2, two_ne_zero, by norm_num, by simpa using hHPBound,
        powNeOne_5, jInvEqHahnSeries_6 K⟩
    · exact ⟨-1728, θ, 3, three_ne_zero, by norm_num, by simpa using hHPBound,
        powNeOne_4 θ hθ, jInvEqHahnSeries_5 K⟩
  obtain ⟨φ, hConstantCoeffEqZero, hS, hAbcAndLogarithmicRadicalBound⟩ := constantCoeffEqHasSubst J (j₀ : K) c ζ e he hc hArithmeticIdentity_4 hζ hJ0Impl
  refine ⟨φ, hConstantCoeffEqZero, fun μ => ⟨(PowerSeries.mk fun n => coeff (n + μ) φ).subst
    (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧), ?_⟩⟩
  have key := polynomialEqPowerSeries φ _ hS μ
  rw [hAbcAndLogarithmicRadicalBound] at key
  simp only [map_intCast] at key
  rw [hJImpl, hHasSubst_2, polynomialEqHahnSeries, ← map_pow, ← map_mul, ← key, map_sub, map_sub, map_intCast]

end Corollaries
