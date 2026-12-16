module

public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition4

@[expose] public section

namespace Corollaries.DoublingEmodEqZeroOfDvdTheory

open Corollaries AbcStatement IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

section Transport

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

lemma valuationStrictBound_17 {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal.LiesOver v.asIdeal) {z : F} (hz : v.valuation F z ≤ 1) :
    w.valuation L (algebraMap F L z) ≤ 1 ∧
      (v.valuation F z < 1 → w.valuation L (algebraMap F L z) < 1) := by
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := F) z hz
  have hcomm : ∀ r : 𝓞 F, algebraMap F L (algebraMap (𝓞 F) F r) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) r) := fun r => rfl
  have hDistBound_9 : algebraMap (𝓞 F) (𝓞 L) d ∉ w.asIdeal := by
    intro h
    apply hd
    rw [hvw.over]
    exact h
  have hRangeNotMem : w.valuation L (algebraMap F L (algebraMap (𝓞 F) F d)) = 1 := by
    rw [hcomm]
    exact le_antisymm (w.valuation_le_one _)
      (not_lt.mp fun h => hDistBound_9 ((w.valuation_lt_one_iff_mem _).mp h))
  have hmul : w.valuation L (algebraMap F L z) =
      w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) n)) := by
    rw [← hcomm, ← hnd, map_mul, map_mul, hRangeNotMem, mul_one]
  refine ⟨hmul ▸ w.valuation_le_one _, fun hlt => ?_⟩
  rw [hmul, w.valuation_lt_one_iff_mem]
  have hMapDvdIdentity : v.valuation F (algebraMap (𝓞 F) F d) = 1 :=
    le_antisymm (v.valuation_le_one _) (not_lt.mp fun h => hd ((v.valuation_lt_one_iff_mem _).mp h))
  have hn' : v.valuation F (algebraMap (𝓞 F) F n) < 1 := by
    rw [← hnd, map_mul]
    simpa [hMapDvdIdentity] using hlt
  have hn : n ∈ v.asIdeal := (v.valuation_lt_one_iff_mem (K := F) n).mp hn'
  rw [hvw.over] at hn
  exact hn

end Transport

section Local

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma valuationLeOne_12 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

lemma aEqOne_5 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (by
    calc (1 : Γ) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a)

lemma valuationIdentity_93 {p : ℕ} (valuationInProof_87 : w.valuation L (6 * p : L) = 1) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 := by
  have h2 : w.valuation L (2 : L) ≤ 1 := by simpa using valuationLeOne_12 w 2
  have h3 : w.valuation L (3 : L) ≤ 1 := by simpa using valuationLeOne_12 w 3
  have hp := valuationLeOne_12 w p
  have h6Impl : w.valuation L (6 * p : L) = w.valuation L (2 : L) * w.valuation L (3 : L) *
      w.valuation L (p : L) := by
    rw [← map_mul, ← map_mul]; norm_num
  rw [h6Impl] at valuationInProof_87
  have h23 := aEqOne_5 (mul_le_one' h2 h3) hp valuationInProof_87
  refine ⟨aEqOne_5 h2 h3 h23, ?_⟩
  rw [mul_comm] at h23
  exact aEqOne_5 h3 h2 h23


lemma valuationLtOne_122 {a b : L} (ha : w.valuation L a ≤ 1)
    (hb : w.valuation L b < 1) : w.valuation L (a * b) < 1 := by
  rw [Valuation.map_mul]
  calc w.valuation L a * w.valuation L b ≤ 1 * w.valuation L b := by gcongr
    _ < 1 := by simpa using hb

lemma valuationLtOne_199 {a b c d : L} (ha : w.valuation L a ≤ 1)
    (hd : w.valuation L d ≤ 1) (hac : w.valuation L (a - c) < 1)
    (hbdImpl : w.valuation L (b - d) < 1) : w.valuation L (a * b - c * d) < 1 := by
  have e : a * b - c * d = a * (b - d) + d * (a - c) := by ring
  rw [e]
  exact Valuation.map_add_lt _ (valuationLtOne_122 w ha hbdImpl)
    (valuationLtOne_122 w hd hac)

lemma valuationEqOne_149 {a b : L} (hb : w.valuation L b = 1)
    (hab : w.valuation L (a - b) < 1) : w.valuation L a = 1 := by
  have e : a = (a - b) + b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (hab.trans_eq hb.symm), hb]

lemma valuationLtOne_170 {a b : L} (ha : w.valuation L a = 1) (hb : w.valuation L b = 1)
    (hab : w.valuation L (a - b) < 1) (n : ℤ) : w.valuation L (a ^ n - b ^ n) < 1 := by
  have hnatImpl : ∀ m : ℕ, w.valuation L (a ^ m - b ^ m) < 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + b ^ m * (a - b) := by ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ ?_
      · exact valuationLtOne_122 w ha.le ih
      · exact valuationLtOne_122 w (by simp [Valuation.map_pow, hb]) hab
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0Impl : b ≠ 0 := by rintro rfl; simp at hb
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hnatImpl m
  · have e : a ^ (-(m : ℤ)) - b ^ (-(m : ℤ)) = (b ^ m - a ^ m) * (a ^ m * b ^ m)⁻¹ := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp
    rw [e, Valuation.map_mul, Valuation.map_inv, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, ha, hb, Valuation.map_sub_swap]
    simpa using hnatImpl m

lemma valuationIdentity_74 {ζ : L} {d : ℕ} (hd : 0 < d) (hζ : w.valuation L (ζ ^ d - 1) < 1)
    (hprim : ∀ i : ℕ, 0 < i → i < d → w.valuation L (ζ ^ i - 1) = 1) (n : ℤ) :
    w.valuation L ζ = 1 ∧ ((d : ℤ) ∣ n → w.valuation L (ζ ^ n - 1) < 1) ∧
      (¬ (d : ℤ) ∣ n → w.valuation L (ζ ^ n - 1) = 1) := by
  have hd1Impl : w.valuation L (ζ ^ d) = 1 :=
    valuationEqOne_149 w (by simp) hζ
  have hz : w.valuation L ζ = 1 := by
    rw [Valuation.map_pow] at hd1Impl
    rcases lt_trichotomy (w.valuation L ζ) 1 with h | h | h
    · exact absurd hd1Impl (pow_lt_one₀ zero_le h hd.ne').ne
    · exact h
    · exact absurd hd1Impl (one_lt_pow₀ h hd.ne').ne'
  have hValueNonneg_2 : ζ ≠ 0 := by rintro rfl; simp at hz
  have hDistStrictBound : (0 : ℤ) < d := by exact_mod_cast hd
  set q := n / d
  set r := n % d
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hDistStrictBound.ne'
  have hrd : r < d := Int.emod_lt_of_pos _ hDistStrictBound
  have hsplit : ζ ^ n = (ζ ^ d) ^ q * ζ ^ r := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hValueNonneg_2, Int.mul_ediv_add_emod]
  have hnr : w.valuation L (ζ ^ n - ζ ^ r) < 1 := by
    have e : ζ ^ n - ζ ^ r = ζ ^ r * ((ζ ^ d) ^ q - 1 ^ q) := by rw [hsplit, one_zpow]; ring
    rw [e]
    refine valuationLtOne_122 w (by rw [map_zpow₀, hz, one_zpow]) ?_
    exact valuationLtOne_170 w hd1Impl (by simp) (by simpa using hζ) q
  refine ⟨hz, fun hdn => ?_, fun hdn => ?_⟩
  · have : r = 0 := Int.emod_eq_zero_of_dvd hdn
    simpa [this] using hnr
  · have hr : r ≠ 0 := fun h => hdn (Int.dvd_of_emod_eq_zero h)
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hr0
    have hi0Impl : 0 < i := by omega
    have hidImpl : i < d := by omega
    have e : ζ ^ n - 1 = (ζ ^ n - ζ ^ r) + (ζ ^ r - 1) := by ring
    have hri : w.valuation L (ζ ^ r - 1) = 1 := by
      rw [hi, zpow_natCast]; exact hprim i hi0Impl hidImpl
    rw [e, Valuation.map_add_eq_of_lt_right _ (hnr.trans_eq hri.symm), hri]

lemma valuationLeOne_87 {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L}
    (hσ : ValuationCondition_9 w σ) {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have e : σ x = x + (σ x - x) := by ring
  rw [e]
  exact Valuation.map_add_le _ hx (hσ x hx).le

lemma valuationCondition_42 {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L} (hσ : ValuationCondition_9 w σ)
    (j : ℕ) : ValuationCondition_9 w (σ ^ j) := by
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    rw [pow_succ, AlgEquiv.mul_apply]
    have e : (σ ^ j) (σ x) - x = ((σ ^ j) (σ x) - σ x) + (σ x - x) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (ih _ (valuationLeOne_87 w hσ hx)) (hσ x hx)

lemma valuationStrictBound_14 {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L}
    (hσ : ValuationCondition_9 w σ) {ϖ ζ : L} (hϖ : ϖ ≠ 0) (hζ : w.valuation L ζ = 1)
    (valuationInProof_98 : w.valuation L (σ ϖ - ζ * ϖ) < w.valuation L ϖ)
    (j : ℕ) (n : ℤ) (t : L) (ht : t ≠ 0) (htv : w.valuation L t = w.valuation L ϖ ^ n) :
    w.valuation L ((σ ^ j) t - ζ ^ ((j : ℤ) * n) * t) < w.valuation L t := by
  have hv0Impl : w.valuation L ϖ ≠ 0 := by simpa using hϖ
  have hValuationEqZeroLtIff_3 : 0 < w.valuation L ϖ := zero_lt_iff.mpr hv0Impl
  set r₁ := σ ϖ / ϖ with hr₁
  have hValuationEqBy_67 : w.valuation L (r₁ - ζ) < 1 := by
    have e : σ ϖ - ζ * ϖ = ϖ * (r₁ - ζ) := by rw [hr₁]; field_simp
    rw [e, Valuation.map_mul] at valuationInProof_98
    exact lt_of_mul_lt_mul_left (valuationInProof_98.trans_eq (mul_one _).symm) zero_le
  have hValuationIdentity_98 : w.valuation L r₁ ≤ 1 := (valuationEqOne_149 w hζ hValuationEqBy_67).le
  have hstepImpl : ∀ j : ℕ, ∃ r : L, (σ ^ j) ϖ = ϖ * r ∧ w.valuation L (r - ζ ^ j) < 1 := by
    intro j
    induction j with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨r, hr, hNegY_2⟩ := ih
      refine ⟨r * (σ ^ j) r₁, ?_, ?_⟩
      · have e : σ ϖ = ϖ * r₁ := by rw [hr₁]; field_simp
        rw [pow_succ, AlgEquiv.mul_apply, e, map_mul, hr, mul_assoc]
      · rw [pow_succ]
        refine valuationLtOne_199 w
          (valuationEqOne_149 w (by simp [Valuation.map_pow, hζ]) hNegY_2).le hζ.le hNegY_2 ?_
        have e : (σ ^ j) r₁ - ζ = ((σ ^ j) r₁ - r₁) + (r₁ - ζ) := by ring
        rw [e]
        exact Valuation.map_add_lt _ (valuationCondition_42 w hσ j r₁ hValuationIdentity_98) hValuationEqBy_67
  obtain ⟨r, hr, hNegY_2⟩ := hstepImpl j
  have hValuationIdentity_63 : w.valuation L (ζ ^ j) = 1 := by simp [Valuation.map_pow, hζ]
  have hrv : w.valuation L r = 1 := valuationEqOne_149 w hValuationIdentity_63 hNegY_2
  set u := t / ϖ ^ n with hu
  have htu : t = ϖ ^ n * u := by rw [hu]; field_simp
  have huv : w.valuation L u = 1 := by
    have hn0Impl : w.valuation L ϖ ^ n ≠ 0 := zpow_ne_zero _ hv0Impl
    rw [hu, Valuation.map_div, map_zpow₀, ← htv, div_self (htv ▸ hn0Impl)]
  have hMapMulIdentity : w.valuation L ((σ ^ j) u - u) < 1 := valuationCondition_42 w hσ j u huv.le
  have hmainImpl : w.valuation L (r ^ n * (σ ^ j) u - (ζ ^ j) ^ n * u) < 1 :=
    valuationLtOne_199 w (by rw [map_zpow₀, hrv, one_zpow]) huv.le
      (valuationLtOne_170 w hrv hValuationIdentity_63 hNegY_2 n) hMapMulIdentity
  have e : (σ ^ j) t - ζ ^ ((j : ℤ) * n) * t =
      ϖ ^ n * (r ^ n * (σ ^ j) u - (ζ ^ j) ^ n * u) := by
    rw [htu, map_mul, map_zpow₀, hr, zpow_mul, zpow_natCast, mul_zpow]
    ring
  rw [e, Valuation.map_mul, htu, Valuation.map_mul, huv, mul_one, map_zpow₀]
  exact mul_lt_of_lt_one_right (zpow_pos hValuationEqZeroLtIff_3 n) hmainImpl

end Local

section MvPolynomialPolynomialConstBallData

variable {L : Type} [Field L] (W : WeierstrassCurve L)

lemma powIdentity_778 {x y : L} (h : W.toAffine.Equation x y) :
    432 * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
  rw [Affine.equation_iff] at h
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.c₄,
    WeierstrassCurve.c₆]
  linear_combination 1728 * h

end MvPolynomialPolynomialConstBallData

section Doubling

open WeierstrassCurve

variable {K : Type} [Field K] (W : WeierstrassCurve K)

lemma toAffineEqPow_4 [CharZero K] {x y : K} (hY : 2 * y + W.a₁ * x + W.a₃ ≠ 0) :
    12 * W.toAffine.addX x x (W.toAffine.slope x x y y) + W.b₂ =
      ((12 * x + W.b₂) ^ 2 - W.c₄) ^ 2 / (192 * (2 * y + W.a₁ * x + W.a₃) ^ 2) -
        2 * (12 * x + W.b₂) := by
  have hNeInProof : y ≠ W.toAffine.negY x y := by
    intro h
    apply hY
    rw [Affine.negY] at h
    linear_combination h
  have hℓ : W.toAffine.slope x x y y * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [Affine.slope_of_Y_ne rfl hNeInProof,
      show y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ hY]
  rw [Affine.addX]
  generalize W.toAffine.slope x x y y = ℓ at hℓ ⊢
  rw [eq_sub_iff_add_eq, eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hY))]
  simp only [b₂, b₄, c₄]
  linear_combination (2304 * (ℓ * (2 * y + W.a₁ * x + W.a₃) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ -
    W.a₁ * y)) + 2304 * W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * hℓ

lemma rEqZero_14 {p : ℕ} (hp : p.Prime) (hPBound : 5 ≤ p) (R : W.toAffine.Point)
    (hR : p • R = 0) (h : R + R = 0 ∨ R + R + R = 0) : R = 0 := by
  have hdpImpl : addOrderOf R ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hR
  have finsuppSingle_53 : ∃ k, k ≤ 3 ∧ addOrderOf R ∣ k ∧ 0 < k := by
    rcases h with h | h
    · exact ⟨2, by norm_num, addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact h),
        by norm_num⟩
    · refine ⟨3, le_rfl, addOrderOf_dvd_of_nsmul_eq_zero ?_, by norm_num⟩
      rw [succ_nsmul, two_nsmul]; exact h
  obtain ⟨k, hk3, hdk, hk0Impl⟩ := finsuppSingle_53
  rcases hp.eq_one_or_self_of_dvd _ hdpImpl with h1 | h1
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h1
  · have := Nat.le_of_dvd hk0Impl hdk
    omega

end Doubling

section FiniteDimensionalSubalgebraCondition

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma mulStrictBound_6 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ}
    (hc : c ≠ 0) (h : a < b) : c * a < c * b := by
  exact mul_lt_mul_of_pos_left h (zero_lt_iff.mpr hc)

lemma powStrictBound_31 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (h : a < b)
    (n : ℕ) (hn : n ≠ 0) : a ^ n < b ^ n := by
  exact pow_lt_pow_left₀ h zero_le hn

lemma valuationLtD_6 {n : ℕ} {a b : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D)
    (hb : w.valuation L (b ^ n) < D) : w.valuation L ((a + b) ^ n) < D := by
  rw [map_pow] at *
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (Valuation.map_add_le _ h le_rfl) n) hb
  · exact lt_of_le_of_lt (pow_le_pow_left' (Valuation.map_add_le _ le_rfl h) n) ha

lemma valuationLtD_3 {n : ℕ} {a : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D) :
    w.valuation L ((-a) ^ n) < D := by
  rwa [map_pow, Valuation.map_neg, ← map_pow]

lemma valuationLtD_2 {n : ℕ} {a b : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D)
    (hb : w.valuation L (b ^ n) < D) : w.valuation L ((a - b) ^ n) < D := by
  rw [sub_eq_add_neg]
  exact valuationLtD_6 w ha (valuationLtD_3 w hb)

lemma valuationIdentity_198 {n : ℕ} {u a : L} (hu : w.valuation L u = 1) :
    w.valuation L ((u * a) ^ n) = w.valuation L (a ^ n) := by
  rw [map_pow, map_pow, map_mul, hu, one_mul]

lemma valuationLtD_5 {c X : L} {D : WithZero (Multiplicative ℤ)} (hc : w.valuation L (c ^ 3) ≤ D)
    (hX : w.valuation L (X ^ 6) < D) : w.valuation L ((c * X) ^ 2) < D := by
  have hD : D ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hX)
  rw [map_pow] at hc hX ⊢
  rw [map_mul]
  refine lt_of_pow_lt_pow_left' 3 ?_
  calc ((w.valuation L c * w.valuation L X) ^ 2) ^ 3 =
        (w.valuation L c ^ 3) ^ 2 * w.valuation L X ^ 6 := by
        simp only [← pow_mul, mul_pow]
    _ ≤ D ^ 2 * w.valuation L X ^ 6 := by gcongr
    _ < D ^ 2 * D := mulStrictBound_6 (pow_ne_zero 2 hD) hX
    _ = D ^ 3 := (pow_succ D 2).symm

end FiniteDimensionalSubalgebraCondition

section Exact

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma valuationIdentity_118 (hInt : NumberFieldWeierstrassCurveCondition_20) (hInj : NumberFieldWeierstrassCurveCondition_21)
    (W : WeierstrassCurve L) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime) (hPBound : 5 ≤ p)
    (valuationInProof_87 : w.valuation L (6 * p : L) = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ w.valuation L W.Δ)
    {x y : L} (h : W.toAffine.Nonsingular x y)
    (hR : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L ((2 * y + W.a₁ * x + W.a₃) ^ 4) = w.valuation L W.Δ := by
  have hPowStrictBound_3 := (hInt L W w p x y h hΔ hp valuationInProof_87 hc hR).2
  refine le_antisymm hPowStrictBound_3 (not_lt.mp fun hlt => ?_)
  have h' : W.toAffine.Nonsingular x (W.toAffine.negY x y) := (Affine.nonsingular_neg x y).mpr h
  have hR' : p • (Affine.Point.some x (W.toAffine.negY x y) h' : W.toAffine.Point) = 0 := by
    rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
  have hD0 : w.valuation L W.Δ ≠ 0 := by simpa using hΔ
  have hyyImpl := (hInj L W w p x y x (W.toAffine.negY x y) h h' hΔ hp valuationInProof_87 hc hR hR'
    (by rw [sub_self, mul_zero, zero_pow (by norm_num), map_zero]; exact zero_lt_iff.mpr hD0)
    (by
      have e : 2 * (y - W.toAffine.negY x y) + W.a₁ * (x - x) =
          2 * (2 * y + W.a₁ * x + W.a₃) := by simp only [Affine.negY]; ring
      rw [e, valuationIdentity_198 w (valuationIdentity_93 w valuationInProof_87).1]
      exact hlt)).2
  have hneg : (Affine.Point.some x y h : W.toAffine.Point) = -Affine.Point.some x y h := by
    rw [Affine.Point.neg_some]
    simp only [Affine.Point.some.injEq, true_and]
    exact hyyImpl
  have h2 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h = 0 := by
    nth_rewrite 2 [hneg]
    exact add_neg_cancel _
  exact absurd (rEqZero_14 W hp hPBound _ hR (Or.inl h2)) (by rintro ⟨⟩)

lemma valuationIdentity_81 (hInt : NumberFieldWeierstrassCurveCondition_20) (hInj : NumberFieldWeierstrassCurveCondition_21)
    (W : WeierstrassCurve L) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime) (hPBound : 5 ≤ p)
    (valuationInProof_87 : w.valuation L (6 * p : L) = 1)
    (hc : (w.valuation L (W.c₆ ^ 2) < w.valuation L W.Δ ∧
        w.valuation L (W.c₄ ^ 3) = w.valuation L W.Δ) ∨
      (w.valuation L (W.c₄ ^ 3) < w.valuation L W.Δ ∧
        w.valuation L (W.c₆ ^ 2) = w.valuation L W.Δ))
    {x y : L} (h : W.toAffine.Nonsingular x y)
    (hR : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L ((12 * x + W.b₂) ^ 6) = w.valuation L W.Δ := by
  have hc' : w.valuation L (W.c₄ ^ 3) ≤ w.valuation L W.Δ := by
    rcases hc with hc | hc
    · exact hc.2.le
    · exact hc.1.le
  refine le_antisymm (hInt L W w p x y h hΔ hp valuationInProof_87 hc' hR).1 (not_lt.mp fun hX => ?_)
  obtain ⟨h2, h3⟩ := valuationIdentity_93 w valuationInProof_87
  have hD0 : w.valuation L W.Δ ≠ 0 := by simpa using hΔ
  have hPowStrictBound_3 := valuationIdentity_118 w hInt hInj W hΔ hp hPBound valuationInProof_87 hc' h hR
  have hLogIdentity_47 : w.valuation L (432 : L) = 1 := by
    rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have hMulBound_47 : w.valuation L (192 : L) = 1 := by
    rw [show (192 : L) = 2 ^ 6 * 3 by norm_num, map_mul, map_pow, h2, h3]
    simp
  have hrhs : ∀ X' : L, w.valuation L (X' ^ 6) < w.valuation L W.Δ →
      w.valuation L ((X' ^ 3 - 3 * W.c₄ * X') ^ 2) < w.valuation L W.Δ := by
    intro X' hX'
    refine valuationLtD_2 w (by rw [← pow_mul]; exact hX') ?_
    rw [mul_assoc, valuationIdentity_198 w h3]
    exact valuationLtD_5 w hc' hX'
  have hValuationIdentity_69 : w.valuation L (((2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2) = w.valuation L W.Δ := by
    rw [← pow_mul]; exact hPowStrictBound_3
  rcases hc with ⟨hc6Impl, -⟩ | ⟨hc4Impl, -⟩
  · have e := powIdentity_778 W h.1
    have finsuppSingle_53 : w.valuation L ((432 * (2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2) <
        w.valuation L W.Δ := by
      rw [e]
      refine valuationLtD_2 w (hrhs _ hX) ?_
      rw [valuationIdentity_198 w h2]
      exact hc6Impl
    rw [valuationIdentity_198 w hLogIdentity_47, hValuationIdentity_69] at finsuppSingle_53
    exact lt_irrefl _ finsuppSingle_53
  · have hY0Impl : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num), map_zero] at hPowStrictBound_3
      exact hD0 hPowStrictBound_3.symm
    have hNeInProof : y ≠ W.toAffine.negY x y := by
      intro h'
      apply hY0Impl
      rw [Affine.negY] at h'
      linear_combination h'
    have h₂ := Affine.nonsingular_add h h (fun hxy => hNeInProof hxy.right)
    have haddImpl : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
        Affine.Point.some _ _ h₂ := Affine.Point.add_self_of_Y_ne hNeInProof
    have hX₂ := toAffineEqPow_4 W hY0Impl
    generalize W.toAffine.addY x x y (W.toAffine.slope x x y y) = y₂ at h₂ haddImpl
    generalize W.toAffine.addX x x (W.toAffine.slope x x y y) = x₂ at h₂ haddImpl hX₂
    have hR₂ : p • (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0 := by
      rw [← haddImpl, nsmul_add, hR, add_zero]
    have hA : w.valuation L (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3) < w.valuation L W.Δ :=
      valuationLtD_2 w (by rw [← pow_mul]; exact hX) hc4Impl
    have hT : w.valuation L ((((12 * x + W.b₂) ^ 2 - W.c₄) ^ 2 /
        (192 * (2 * y + W.a₁ * x + W.a₃) ^ 2)) ^ 6) < w.valuation L W.Δ := by
      have hidImpl : ∀ A B : L, B ≠ 0 → (A ^ 2 / (192 * B ^ 2)) ^ 6 * ((192 : L) ^ 6 * (B ^ 4) ^ 3) =
          (A ^ 3) ^ 4 := by
        intro A B hB
        field_simp
      have hvImpl := congrArg (w.valuation L) (hidImpl ((12 * x + W.b₂) ^ 2 - W.c₄) _ hY0Impl)
      rw [map_mul, map_mul, map_pow (w.valuation L) (192 : L), hMulBound_47, one_pow, one_mul,
        map_pow (w.valuation L) ((2 * y + W.a₁ * x + W.a₃) ^ 4), hPowStrictBound_3,
        map_pow (w.valuation L) (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3)] at hvImpl
      by_contra hgeImpl
      push Not at hgeImpl
      have hle : w.valuation L W.Δ ^ 4 ≤
          w.valuation L (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3) ^ 4 := by
        rw [← hvImpl, pow_succ']
        exact mul_le_mul' hgeImpl le_rfl
      exact absurd hle (not_le.mpr (powStrictBound_31 hA 4 (by norm_num)))
    have hValuationEqBy_35 : w.valuation L ((12 * x₂ + W.b₂) ^ 6) < w.valuation L W.Δ := by
      rw [hX₂]
      refine valuationLtD_2 w hT ?_
      rw [valuationIdentity_198 w h2]
      exact hX
    have e₁ := powIdentity_778 W h.1
    have e₂ := powIdentity_778 W h₂.1
    have hz : w.valuation L (((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) *
        (2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃))) ^ 2) < w.valuation L W.Δ := by
      rw [← valuationIdentity_198 w hLogIdentity_47]
      have e : 432 * ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) *
          (2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃))) =
          ((12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂)) -
            ((12 * x₂ + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x₂ + W.b₂)) := by
        linear_combination e₁ - e₂
      rw [e]
      exact valuationLtD_2 w (hrhs _ hX) (hrhs _ hValuationEqBy_35)
    have aMemB : w.valuation L ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ 4) <
          w.valuation L W.Δ ∨
        w.valuation L ((2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ 4) <
          w.valuation L W.Δ := by
      by_contra hno
      push Not at hno
      have h4 := powStrictBound_31 hz 2 (by norm_num)
      rw [← map_pow, ← pow_mul, mul_pow, map_mul] at h4
      have hle : w.valuation L W.Δ ^ 2 ≤
          w.valuation L ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ (2 * 2)) *
            w.valuation L ((2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ (2 * 2)) := by
        rw [sq]
        exact mul_le_mul' hno.1 hno.2
      exact absurd h4 (not_lt.mpr hle)
    have hDerivativeIdentity_3 : w.valuation L ((12 * (x₂ - x)) ^ 6) < w.valuation L W.Δ := by
      rw [show 12 * (x₂ - x) = (12 * x₂ + W.b₂) - (12 * x + W.b₂) by ring]
      exact valuationLtD_2 w hValuationEqBy_35 hX
    have hPNeBot : (Affine.Point.some x y h : W.toAffine.Point) ≠ 0 := by rintro ⟨⟩
    rcases aMemB with hm | hm
    · obtain ⟨ex, eyImpl⟩ := hInj L W w p x₂ y₂ x y h₂ h hΔ hp valuationInProof_87 hc' hR₂ hR hDerivativeIdentity_3 (by
        rw [show 2 * (y₂ - y) + W.a₁ * (x₂ - x) =
          -(2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) by ring]
        exact valuationLtD_3 w hm)
      subst x₂ y₂
      have hself : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
          Affine.Point.some x y h := haddImpl
      simp at hself
    · have h' : W.toAffine.Nonsingular x (W.toAffine.negY x y) :=
        (Affine.nonsingular_neg x y).mpr h
      have hR' : p • (Affine.Point.some x (W.toAffine.negY x y) h' : W.toAffine.Point) = 0 := by
        rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
      obtain ⟨ex, eyImpl⟩ := hInj L W w p x₂ y₂ x (W.toAffine.negY x y) h₂ h' hΔ hp valuationInProof_87 hc' hR₂ hR'
        hDerivativeIdentity_3 (by
          rw [show 2 * (y₂ - W.toAffine.negY x y) + W.a₁ * (x₂ - x) =
            2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃) by simp only [Affine.negY]; ring]
          exact hm)
      subst x₂ y₂
      have hneg : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
          -Affine.Point.some x y h := by
        rw [haddImpl, Affine.Point.neg_some]
      have hAffinePoint : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h +
          Affine.Point.some x y h = 0 := by
        rw [hneg, neg_add_cancel]
      exact hPNeBot (rEqZero_14 W hp hPBound _ hR (Or.inr hAffinePoint))

end Exact


section PrimeAlgebraicNumbersPadicAlgClMul

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma valuationStrictBound_16 {t s η ε : L} (ht : t ≠ 0)
    (h1 : w.valuation L (s - η * t) < w.valuation L t) (h2 : w.valuation L (η - ε) < 1) :
    w.valuation L (s - ε * t) < w.valuation L t := by
  have e1 : s - ε * t = (s - η * t) + (η - ε) * t := by ring
  have ht0Impl : w.valuation L t ≠ 0 := by simpa using ht
  rw [e1]
  refine Valuation.map_add_lt _ h1 ?_
  rw [map_mul, mul_comm]
  simpa using mulStrictBound_6 ht0Impl h2

end PrimeAlgebraicNumbersPadicAlgClMul

end Corollaries.DoublingEmodEqZeroOfDvdTheory
