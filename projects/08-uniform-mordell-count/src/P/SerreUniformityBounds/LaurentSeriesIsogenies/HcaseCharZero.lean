module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve


private lemma truncEqPolynomial_2 {K : Type} [Field K] (φ : K⟦X⟧) (h : constantCoeff φ = 0) :
    trunc 2 φ = Polynomial.C (coeff 1 φ) * Polynomial.X := by
  ext m
  rw [coeff_trunc, Polynomial.coeff_C_mul_X]
  rcases m with _ | _ | m
  · simp [h]
  · simp
  · simp

private lemma hahnSeriesNeZero {K : Type} [Field K] {f : K⟦X⟧} (h : constantCoeff f ≠ 0) :
    HahnSeries.ofPowerSeries ℤ K f ≠ 0 := by
  intro h0
  apply h
  have : f = 0 := HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero])
  simp [this]

open Classical in
private lemma icoIdentity_5 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) : (weierstrassCurve_4 W p T).c₄ = W.c₄ +
      120 * ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) := by
  simp only [weierstrassCurve_4, icoXRep_2, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  field_simp
  ring

open Classical in
private lemma icoXRepEqXRep {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0) (hp : 1 ≤ p)
    (h : (weierstrassCurve_4 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0)) ^ 2 =
      W.Δ ^ p) :
    icoXRep W p T = (weierstrassCurve_4 W p T).c₄ ^ 3 / (weierstrassCurve_4 W p T).Δ := by
  have hp' : W.Δ ^ p ≠ 0 := pow_ne_zero _ hΔ
  have hD : (weierstrassCurve_4 W p T).Δ ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h
    exact hp' h.symm
  have hP : (∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0)) ^ 2 ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at h
    exact hp' h.symm
  have hpowImpl : W.Δ ^ (p - 1) * W.Δ = W.Δ ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  unfold icoXRep icoTwoCubic
  rw [← icoIdentity_5]
  field_simp
  rw [mul_assoc _ (W.Δ ^ (p - 1)), hpowImpl, ← h]
  ring

open Classical in
private lemma valueNeZero_384 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0)
    (h : (weierstrassCurve_4 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0)) ^ 2 =
      W.Δ ^ p) : (weierstrassCurve_4 W p T).Δ ≠ 0 := by
  rintro h0
  rw [h0, zero_mul] at h
  exact pow_ne_zero _ hΔ h.symm

private lemma hahnSeriesIdentity_6 (K : Type) [Field K] :
    (weierstrassCurveLaurentSeries K 1728).c₄ = 1296 ∧ (weierstrassCurveLaurentSeries K 1728).Δ =
      1259712 * (1 - HahnSeries.ofPowerSeries ℤ K X ^ 2) := by
  refine ⟨?_, ?_⟩ <;>
    simp [weierstrassCurveLaurentSeries, weierstrassCurve_2, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      ← HahnSeries.ofPowerSeries_X] <;> ring

private lemma jInvEqHahnSeries_3 (K : Type) [Field K] [CharZero K] :
    jInv (weierstrassCurveLaurentSeries K 1728) - ((1728 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K (X ^ 2 * (1728 * (1 - X ^ 2)⁻¹)) := by
  have h1 : constantCoeff (1 - X ^ 2 : K⟦X⟧) ≠ 0 := by simp
  have hu := hahnSeriesNeZero h1
  have hinv : HahnSeries.ofPowerSeries ℤ K ((1 - X ^ 2)⁻¹) =
      (HahnSeries.ofPowerSeries ℤ K (1 - X ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel _ h1, map_one])
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨hc, hΔ⟩ := hahnSeriesIdentity_6 K
  simp only [map_sub, map_one, map_pow] at hu hinv
  unfold jInv
  rw [hc, hΔ, map_mul, map_pow, map_mul, hinv]
  simp only [map_ofNat, Int.cast_ofNat]
  field_simp
  ring

private lemma coeffEqPow_14 {K : Type} [Field K] [CharZero K] (p : ℕ) (a b : ℤ) (θ' : K)
    (T : (weierstrassCurveLaurentSeries K 1728).toAffine.Point) (φ C A : K⟦X⟧) (hp : (p : K) ≠ 0)
    (hQ : icoXRep (weierstrassCurveLaurentSeries K 1728) p T =
      (weierstrassCurve_4 (weierstrassCurveLaurentSeries K 1728) p T).c₄ ^ 3 /
        (weierstrassCurve_4 (weierstrassCurveLaurentSeries K 1728) p T).Δ)
    (hD : (weierstrassCurve_4 (weierstrassCurveLaurentSeries K 1728) p T).Δ ≠ 0)
    (hC : (weierstrassCurve_4 (weierstrassCurveLaurentSeries K 1728) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (weierstrassCurve_4 (weierstrassCurveLaurentSeries K 1728) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A)
    (hab : (a : K) ^ 2 + b ^ 2 = p) (hIcoMembership : θ' ^ 2 + 1 = 0)
    (hC0Impl : constantCoeff C = (a + b * θ') ^ 4 * 1296) (hA0Impl : constantCoeff A = 0)
    (hrel : (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656)
    (hφ : ConstantCoeffIcoXRepCondition p 1728 T φ) : coeff 1 φ * p ^ 2 = (a + b * θ') ^ 4 := by
  obtain ⟨hConstantCoeffEqZero, hCardEqLeMulOfPosLeft⟩ := hφ
  obtain ⟨g, hg⟩ := hCardEqLeMulOfPosLeft 2
  rw [truncEqPolynomial_2 φ hConstantCoeffEqZero, jInvEqHahnSeries_3] at hg
  have hValueNeZero_15 : 1728 * (weierstrassCurve_4 (weierstrassCurveLaurentSeries K 1728) p T).Δ =
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) := by
    rw [WeierstrassCurve.c_relation, hC, hA, map_sub, map_pow, map_pow]
  have conjInProof_4 : icoXRep (weierstrassCurveLaurentSeries K 1728) p T *
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) = 1728 * HahnSeries.ofPowerSeries ℤ K C ^ 3 := by
    rw [← hValueNeZero_15, hQ, hC]
    field_simp
  obtain ⟨A', rfl⟩ := X_dvd_iff.mpr hA0Impl
  have key : (1728 * C ^ 3 - 1728 * (C ^ 3 - (X * A') ^ 2) -
      PowerSeries.C (coeff 1 φ) * (X ^ 2 * (1728 * (1 - X ^ 2)⁻¹)) * (C ^ 3 - (X * A') ^ 2) :
        K⟦X⟧) =
      (X ^ 2 * (1728 * (1 - X ^ 2)⁻¹)) ^ 2 * g * (C ^ 3 - (X * A') ^ 2) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simp only [map_sub, map_mul, map_pow, map_ofNat] at hg conjInProof_4 ⊢
    simp only [Polynomial.aeval_C, Polynomial.aeval_X, Int.cast_ofNat,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply] at hg
    linear_combination (HahnSeries.ofPowerSeries ℤ K C ^ 3 -
      (HahnSeries.ofPowerSeries ℤ K X * HahnSeries.ofPowerSeries ℤ K A') ^ 2) * hg - conjInProof_4
  have h3 : (X : K⟦X⟧) ^ 2 * (1728 * A' ^ 2 -
      PowerSeries.C (coeff 1 φ) * (1728 * (1 - X ^ 2)⁻¹) * (C ^ 3 - X ^ 2 * A' ^ 2) -
      X ^ 2 * (1728 * (1 - X ^ 2)⁻¹) ^ 2 * g * (C ^ 3 - X ^ 2 * A' ^ 2)) = 0 := by
    linear_combination key
  have h4 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 X_ne_zero)
  have h5 := congrArg constantCoeff h4
  simp only [map_sub, map_mul, map_pow, constantCoeff_C, constantCoeff_inv, constantCoeff_one,
    constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one,
    mul_one, zero_mul, constantCoeff_zero] at h5
  rw [show constantCoeff (1728 : K⟦X⟧) = 1728 from map_ofNat _ _] at h5
  have h6Impl : coeff 1 (X * A') = constantCoeff A' := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  rw [h6Impl] at hrel
  have hκ : ((a : K) + b * θ') ≠ 0 := by
    intro h0
    have hn : ((a : K) + b * θ') * (a - b * θ') = p := by linear_combination hab - (b : K) ^ 2 * hIcoMembership
    rw [h0, zero_mul] at hn
    exact hp hn.symm
  have hAlgebraMapNeMapZero : constantCoeff C ≠ 0 := by
    rw [hC0Impl]
    exact mul_ne_zero (pow_ne_zero _ hκ) (by norm_num)
  apply mul_left_cancel₀ (show (constantCoeff C ^ 3 * 1296 ^ 4 : K) ≠ 0 from
    mul_ne_zero (pow_ne_zero _ hAlgebraMapNeMapZero) (by norm_num))
  linear_combination (-(1296 ^ 4 * (p : K) ^ 2) / 1728) * h5 +
    ((p : K) * 1296 ^ 2 * constantCoeff A' + constantCoeff C ^ 2 * 46656) * hrel +
    constantCoeff C ^ 3 * 46656 ^ 2 * hC0Impl

private lemma hahnSeriesIdentity_19 (K : Type) [Field K] :
    (weierstrassCurveLaurentSeries K 0).c₄ = 1296 * HahnSeries.ofPowerSeries ℤ K X ∧ (weierstrassCurveLaurentSeries K 0).Δ =
      1259712 * (HahnSeries.ofPowerSeries ℤ K X ^ 3 - 1) := by
  refine ⟨?_, ?_⟩ <;>
    simp [weierstrassCurveLaurentSeries, weierstrassCurve_2, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      ← HahnSeries.ofPowerSeries_X] <;> ring

private lemma jInvEqHahnSeries_2 (K : Type) [Field K] [CharZero K] :
    jInv (weierstrassCurveLaurentSeries K 0) - ((0 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K (X ^ 3 * -(1728 * (1 - X ^ 3)⁻¹)) := by
  have h1 : constantCoeff (1 - X ^ 3 : K⟦X⟧) ≠ 0 := by simp
  have hu := hahnSeriesNeZero h1
  have hinv : HahnSeries.ofPowerSeries ℤ K ((1 - X ^ 3)⁻¹) =
      (HahnSeries.ofPowerSeries ℤ K (1 - X ^ 3))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel _ h1, map_one])
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨hc, hΔ⟩ := hahnSeriesIdentity_19 K
  simp only [map_sub, map_one, map_pow] at hu hinv
  have hu' : HahnSeries.ofPowerSeries ℤ K X ^ 3 - 1 ≠ 0 := by
    intro h0
    apply hu
    linear_combination -h0
  unfold jInv
  rw [hc, hΔ, map_mul, map_pow, map_neg, map_mul, hinv]
  simp only [map_ofNat, Int.cast_zero, sub_zero]
  field_simp
  ring

private lemma coeffEqPow_9 {K : Type} [Field K] [CharZero K] (p : ℕ) (a b : ℤ) (θ' : K)
    (T : (weierstrassCurveLaurentSeries K 0).toAffine.Point) (φ C A : K⟦X⟧) (hp : (p : K) ≠ 0)
    (hQ : icoXRep (weierstrassCurveLaurentSeries K 0) p T =
      (weierstrassCurve_4 (weierstrassCurveLaurentSeries K 0) p T).c₄ ^ 3 /
        (weierstrassCurve_4 (weierstrassCurveLaurentSeries K 0) p T).Δ)
    (hD : (weierstrassCurve_4 (weierstrassCurveLaurentSeries K 0) p T).Δ ≠ 0)
    (hC : (weierstrassCurve_4 (weierstrassCurveLaurentSeries K 0) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (weierstrassCurve_4 (weierstrassCurveLaurentSeries K 0) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A)
    (hab : (a : K) ^ 2 - a * b + b ^ 2 = p) (hIcoMembership : θ' ^ 2 + θ' + 1 = 0)
    (hC0Impl : constantCoeff C = 0) (hA0Impl : constantCoeff A = (a + b * θ') ^ 6 * 46656)
    (hrel : (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296)
    (hφ : ConstantCoeffIcoXRepCondition p 0 T φ) : coeff 1 φ * p ^ 3 = (a + b * θ') ^ 6 := by
  obtain ⟨hConstantCoeffEqZero, hCardEqLeMulOfPosLeft⟩ := hφ
  obtain ⟨g, hg⟩ := hCardEqLeMulOfPosLeft 2
  rw [truncEqPolynomial_2 φ hConstantCoeffEqZero, jInvEqHahnSeries_2] at hg
  have hValueNeZero_15 : 1728 * (weierstrassCurve_4 (weierstrassCurveLaurentSeries K 0) p T).Δ =
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) := by
    rw [WeierstrassCurve.c_relation, hC, hA, map_sub, map_pow, map_pow]
  have conjInProof_4 : icoXRep (weierstrassCurveLaurentSeries K 0) p T *
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) = 1728 * HahnSeries.ofPowerSeries ℤ K C ^ 3 := by
    rw [← hValueNeZero_15, hQ, hC]
    field_simp
  obtain ⟨C', rfl⟩ := X_dvd_iff.mpr hC0Impl
  have key : (1728 * (X * C') ^ 3 -
      PowerSeries.C (coeff 1 φ) * (X ^ 3 * -(1728 * (1 - X ^ 3)⁻¹)) * ((X * C') ^ 3 - A ^ 2) :
        K⟦X⟧) =
      (X ^ 3 * -(1728 * (1 - X ^ 3)⁻¹)) ^ 2 * g * ((X * C') ^ 3 - A ^ 2) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat] at hg conjInProof_4 ⊢
    simp only [Polynomial.aeval_C, Polynomial.aeval_X, Int.cast_zero, sub_zero,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply] at hg
    linear_combination ((HahnSeries.ofPowerSeries ℤ K X * HahnSeries.ofPowerSeries ℤ K C') ^ 3 -
      HahnSeries.ofPowerSeries ℤ K A ^ 2) * hg - conjInProof_4
  have h3 : (X : K⟦X⟧) ^ 3 * (1728 * C' ^ 3 -
      PowerSeries.C (coeff 1 φ) * -(1728 * (1 - X ^ 3)⁻¹) * (X ^ 3 * C' ^ 3 - A ^ 2) -
      X ^ 3 * (-(1728 * (1 - X ^ 3)⁻¹)) ^ 2 * g * (X ^ 3 * C' ^ 3 - A ^ 2)) = 0 := by
    linear_combination key
  have h4 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 X_ne_zero)
  have h5 := congrArg constantCoeff h4
  simp only [mul_neg, neg_mul, sub_neg_eq_add, even_two, Even.neg_pow, map_sub, map_add, map_mul,
    map_pow, constantCoeff_C, constantCoeff_inv, constantCoeff_one, constantCoeff_X, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one, mul_one, zero_mul,
    zero_sub, neg_zero, constantCoeff_zero] at h5
  rw [show constantCoeff (1728 : K⟦X⟧) = 1728 from map_ofNat _ _] at h5
  have h6Impl : coeff 1 (X * C') = constantCoeff C' := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  rw [h6Impl] at hrel
  have hκ : ((a : K) + b * θ') ≠ 0 := by
    intro h0
    have hn : ((a : K) + b * θ') * (a - b - b * θ') = p := by
      linear_combination hab - (b : K) ^ 2 * hIcoMembership
    rw [h0, zero_mul] at hn
    exact hp hn.symm
  have hLtOfLtOfLeDistinct : constantCoeff A ≠ 0 := by
    rw [hA0Impl]
    exact mul_ne_zero (pow_ne_zero _ hκ) (by norm_num)
  apply mul_left_cancel₀ (show (constantCoeff A ^ 2 * 46656 ^ 3 : K) ≠ 0 from
    mul_ne_zero (pow_ne_zero _ hLtOfLtOfLeDistinct) (by norm_num))
  linear_combination (-(46656 ^ 3 * (p : K) ^ 3) / 1728) * h5 +
    (((p : K) * 46656 * constantCoeff C') ^ 2 +
      (p : K) * 46656 * constantCoeff C' * (constantCoeff A * 1296) +
      (constantCoeff A * 1296) ^ 2) * hrel +
    constantCoeff A ^ 2 * 1296 ^ 3 * hA0Impl

theorem hcaseCharZero : CorollariesCondition_460 := by
  intro conjInProof_4 hGt_9 K _ _ p j₀ a b l θ T x₁ toAffinePoint_54 φ hp hPBound lmulCharpoly_4 hT hx₁ hxl matrixZMod_46 hφ
  obtain ⟨C, A, θ', hC, hA, hcaseImpl⟩ := hGt_9 K p j₀ a b l θ T x₁ toAffinePoint_54 hp hPBound lmulCharpoly_4 hT hx₁ hxl matrixZMod_46
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have mulRingNorm : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases hcaseImpl with ⟨rfl, hIcoMembership, hC0Impl, hA0Impl, hrel⟩ | ⟨rfl, hIcoMembership, hC0Impl, hA0Impl, hrel⟩
  · have hΔ : (weierstrassCurveLaurentSeries K 1728).Δ ≠ 0 := by
      rw [(hahnSeriesIdentity_6 K).2]
      refine mul_ne_zero (by norm_num) ?_
      have := hahnSeriesNeZero (K := K) (f := 1 - X ^ 2) (by simp)
      simpa using this
    have hV := conjInProof_4 (LaurentSeries K) (weierstrassCurveLaurentSeries K 1728) p T hΔ hp hPBound hT
    have hab : a ^ 2 + b ^ 2 = (p : ℤ) := by
      rcases lmulCharpoly_4.1 with ⟨_, _, h, _⟩ | ⟨h, _⟩
      · exact h
      · norm_num at h
    refine ⟨a, b, θ', Or.inl ⟨rfl, hIcoMembership, hab, ?_⟩⟩
    exact coeffEqPow_14 p a b θ' T φ C A mulRingNorm (icoXRepEqXRep _ p T hΔ hp.one_lt.le hV)
      (valueNeZero_384 _ p T hΔ hV) hC hA (by exact_mod_cast hab) hIcoMembership hC0Impl hA0Impl hrel hφ
  · have hΔ : (weierstrassCurveLaurentSeries K 0).Δ ≠ 0 := by
      rw [(hahnSeriesIdentity_19 K).2]
      refine mul_ne_zero (by norm_num) ?_
      have := hahnSeriesNeZero (K := K) (f := X ^ 3 - 1) (by simp)
      simpa using this
    have hV := conjInProof_4 (LaurentSeries K) (weierstrassCurveLaurentSeries K 0) p T hΔ hp hPBound hT
    have hab : a ^ 2 - a * b + b ^ 2 = (p : ℤ) := by
      rcases lmulCharpoly_4.1 with ⟨h, _⟩ | ⟨_, _, h, _⟩
      · norm_num at h
      · exact h
    refine ⟨a, b, θ', Or.inr ⟨rfl, hIcoMembership, hab, ?_⟩⟩
    exact coeffEqPow_9 p a b θ' T φ C A mulRingNorm (icoXRepEqXRep _ p T hΔ hp.one_lt.le hV)
      (valueNeZero_384 _ p T hΔ hV) hC hA (by exact_mod_cast hab) hIcoMembership hC0Impl hA0Impl hrel hφ

end Corollaries
