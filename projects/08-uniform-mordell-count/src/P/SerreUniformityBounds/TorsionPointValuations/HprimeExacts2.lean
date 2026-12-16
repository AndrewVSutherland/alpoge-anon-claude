module
public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition2
public import P.SerreUniformityBounds.TorsionPointValuations.PowDvdTrunc
public import P.SerreUniformityBounds.TorsionPointValuations.IdealSpan

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private theorem unfoldWeierstrassCurveEq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrassCurve_2 j₀ t).map f = weierstrassCurve_2 j₀ (f t) := by
  unfold weierstrassCurve_2
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private theorem weierstrassCurveIdentity_9 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) (n : ℤ) :
    ((weierstrassCurve_2 j₀ t).preΨ n).map f = (weierstrassCurve_2 j₀ (f t)).preΨ n := by
  rw [← WeierstrassCurve.map_preΨ, unfoldWeierstrassCurveEq]

private def corollariesInProof_516 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) : R :=
  if j₀ = 1728 then 1 - t ^ 2 else t ^ 3 - 1

private def corollariesInProof_465 (j₀ : ℤ) : ℕ := if j₀ = 1728 then 2 else 3

private theorem unfoldEqInProof_67 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) : f (corollariesInProof_516 j₀ t) = corollariesInProof_516 j₀ (f t) := by
  unfold corollariesInProof_516
  split_ifs <;> simp

private theorem weierstrassCurveEqMul_4 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (weierstrassCurve_2 j₀ t).Δ = 1259712 * corollariesInProof_516 j₀ t := by
  unfold weierstrassCurve_2 corollariesInProof_516
  split_ifs <;> simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

private theorem weierstrassCurveEqMul_2 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (weierstrassCurve_2 j₀ t).c₄ = if j₀ = 1728 then 1296 else 1296 * t := by
  unfold weierstrassCurve_2
  split_ifs <;> simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring

private theorem jInvEqHahnSeries {K : Type} [Field K] (j₀ : ℤ) (t : K)
    (hj : j₀ = 0 ∨ j₀ = 1728) (hd : corollariesInProof_516 j₀ t ≠ 0) (hΔ : (weierstrassCurve_2 j₀ t).Δ ≠ 0) :
    jInv (weierstrassCurve_2 j₀ t) - j₀ = 1728 * t ^ corollariesInProof_465 j₀ / corollariesInProof_516 j₀ t := by
  rw [jInv, div_sub' hΔ, div_eq_div_iff hΔ hd, weierstrassCurveEqMul_4, weierstrassCurveEqMul_2]
  rcases hj with rfl | rfl <;> simp [corollariesInProof_465, corollariesInProof_516] <;> ring

private def icoTwoCubic_2 {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    (x : ℕ → R) : R :=
  (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, twoCubic W (x k)) ^ 2

private theorem twoCubicMapSumGt {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (p : ℕ) (x : ℕ → R) :
    f (icoTwoCubic_2 W p x) = icoTwoCubic_2 (W.map f) p (fun k => f (x k)) := by
  simp [icoTwoCubic_2, twoCubic, map_sum, map_prod, map_ofNat]

private theorem unfoldSumCongrEq_9 {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    {x y : ℕ → R} (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    icoTwoCubic_2 W p x = icoTwoCubic_2 W p y := by
  unfold icoTwoCubic_2
  rw [Finset.sum_congr rfl fun k hk => by rw [h k hk],
    Finset.prod_congr rfl fun k hk => by rw [h k hk]]

private theorem icoXRepEqXRep {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (hp : 1 ≤ p) (T : W.toAffine.Point) :
    icoXRep W p T = icoTwoCubic_2 W p (fun k => (k • T).xRep 0) / W.Δ ^ p := by
  unfold icoXRep icoTwoCubic icoTwoCubic_2
  rw [mul_div_assoc', div_div, ← pow_succ, Nat.sub_add_cancel hp]

private theorem isUnitWeierstrassCurve {R : Type} [CommRing R] (j₀ : ℤ) (h6Impl : IsUnit (6 : R)) :
    IsUnit (corollariesInProof_516 j₀ (X : R⟦X⟧)) ∧ IsUnit (weierstrassCurve_2 j₀ (X : R⟦X⟧)).Δ := by
  have h2 : IsUnit (2 : R) :=
    isUnit_of_mul_isUnit_left (by norm_num; exact h6Impl : IsUnit ((2 : R) * 3))
  have h3 : IsUnit (3 : R) :=
    isUnit_of_mul_isUnit_right (by norm_num; exact h6Impl : IsUnit ((2 : R) * 3))
  have hc : IsUnit (1259712 : R) := by
    rw [show (1259712 : R) = 2 ^ 6 * 3 ^ 9 by norm_num]; exact (h2.pow 6).mul (h3.pow 9)
  have hdA : IsUnit (corollariesInProof_516 j₀ (X : R⟦X⟧)) := by
    rw [isUnit_iff_constantCoeff, unfoldEqInProof_67, constantCoeff_X]
    unfold corollariesInProof_516
    split_ifs <;> simp
  exact ⟨hdA, by rw [weierstrassCurveEqMul_4]; exact (hc.map (PowerSeries.C (R := R))).mul hdA⟩

private theorem aMemIsLocalRing {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring) (h : v a < 1) :
    a ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
  rintro ⟨u, rfl⟩
  have h1 : v ((u : v.valuationSubring) : L) *
      v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) = 1 := by
    have e : ((u : v.valuationSubring) : L) *
        (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) = 1 :=
      congrArg (fun x : v.valuationSubring => (x : L)) u.mul_inv
    rw [← map_mul, e, map_one]
  have h2 : v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) ≤ 1 :=
    (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring)).2
  exact absurd h1 (lt_of_le_of_lt (mul_le_of_le_one_right' h2) h).ne

private theorem isUnitInProof_46 {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring)
    (h : v a = 1) : IsUnit a := by
  have ha : (a : L) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
  have hinv : (a : L)⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  simp [ha]

private noncomputable def ratFunc_39 {L : Type} [Field L] (A : ValuationSubring L) :
    A⟦X⟧ →+* LaurentSeries L :=
  (HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map (algebraMap A L))

private theorem injectiveRatFunc {L : Type} [Field L] (A : ValuationSubring L) :
    Function.Injective (ratFunc_39 A) := by
  intro a b h
  unfold ratFunc_39 at h
  rw [RingHom.comp_apply, RingHom.comp_apply] at h
  exact PowerSeries.map_injective _ (fun x y hxy => Subtype.ext hxy)
    (HahnSeries.ofPowerSeries_injective h)

private theorem ratFuncEqHahnSeries {L : Type} [Field L] (A : ValuationSubring L) :
    ratFunc_39 A X = HahnSeries.single 1 1 := by
  simp [ratFunc_39, HahnSeries.ofPowerSeries_X]

private theorem nsmulNeZeroOfLtAddOrderOfNeNe {G : Type} [AddCommGroup G] {P : G} {p k : ℕ} (hP : addOrderOf P = p)
    (hk : 0 < k) (hkp : k < p) : k • P ≠ 0 ∧ p • (k • P) = 0 := by
  refine ⟨nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP ▸ hkp), ?_⟩
  rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP, addOrderOf_nsmul_eq_zero, nsmul_zero]

private theorem powDvdTrunc_3 {L : Type} [Field L] [CharZero L]
    (A : ValuationSubring L) (hDiv : WeierstrassCurveToAffineCondition)
    (j₀ : ℤ) (p : ℕ) (hp : p.Prime) (hPBound : 5 ≤ p) (t₀ : A)
    (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (weierstrassCurve_32 : (weierstrassCurve_2 j₀ (t₀ : L)).Δ ≠ 0)
    (hahnSeriesSingle_10 : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0)
    (AddSubgroupMatrixWIdentityData : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (supportInProof_11 : addOrderOf AddSubgroupMatrixWIdentityData = p) (T : (weierstrassCurve_2 j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (k : ℕ) (hk : 0 < k) (hkp : k < p) (ξ : A⟦X⟧)
    (hξ : (k • AddSubgroupMatrixWIdentityData).xRep 0 = ratFunc_39 A ξ) (y : A)
    (hy : (k • T).xRep 0 = y)
    (hya : y - constantCoeff ξ ∈ IsLocalRing.maximalIdeal A)
    (hderImpl : IsUnit (((weierstrassCurve_2 j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff ξ))) (n : ℕ) :
    t₀ ^ n ∣ y - (trunc n ξ).eval t₀ := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨hHahnSeries_57, hHahnSeries_46⟩ := nsmulNeZeroOfLtAddOrderOfNeNe supportInProof_11 hk hkp
  obtain ⟨hkT, hpT⟩ := nsmulNeZeroOfLtAddOrderOfNeNe hT hk hkp
  set f := (weierstrassCurve_2 j₀ (Polynomial.X : Polynomial A)).preΨ p with hf
  refine powDvdTrunc_2 f (constantCoeff ξ) ?_ rfl ?_ ht₀ hya ?_ n
  · rw [hf, weierstrassCurveIdentity_9, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    exact hderImpl
  · apply injectiveRatFunc
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, weierstrassCurveIdentity_9]
    have hX : ((ratFunc_39 A).comp Polynomial.coeToPowerSeries.ringHom)
        Polynomial.X = HahnSeries.single 1 1 := by
      rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        ratFuncEqHahnSeries]
    rw [hX, ← hξ]
    have hpf : ((p : ℕ) : LaurentSeries L) ≠ 0 := by
      rw [← map_natCast (HahnSeries.C : L →+* LaurentSeries L)]
      exact (map_ne_zero_iff _ HahnSeries.C_injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact (hDiv _ _ (k • AddSubgroupMatrixWIdentityData) p hahnSeriesSingle_10 hodd hpf hHahnSeries_57).mp hHahnSeries_46
  · apply (fun a b (h : algebraMap A L a = algebraMap A L b) =>
      Subtype.ext h)
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, weierstrassCurveIdentity_9]
    have hX : ((algebraMap A L).comp (Polynomial.evalRingHom t₀))
        Polynomial.X = (t₀ : L) := by simp
    rw [hX, show algebraMap A L y = (k • T).xRep 0 from hy.symm]
    exact (hDiv _ _ (k • T) p weierstrassCurve_32 hodd (Nat.cast_ne_zero.mpr hp.ne_zero) hkT).mp hpT

private theorem coeffEqZero_118 {L : Type} [Field L] (A : ValuationSubring L)
    (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (h6Impl : IsUnit (6 : A))
    (AddSubgroupMatrixWIdentityData : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (ξ : ℕ → A⟦X⟧) (hξ : ∀ k, 0 < k → k < p → (k • AddSubgroupMatrixWIdentityData).xRep 0 = ratFunc_39 A (ξ k))
    (DA : A⟦X⟧) (hDA : DA * corollariesInProof_516 j₀ (X : A⟦X⟧) = 1728 * X ^ corollariesInProof_465 j₀)
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : icoXRep (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p AddSubgroupMatrixWIdentityData - j₀ -
        Polynomial.aeval (jInv (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (jInv (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∀ i < corollariesInProof_465 j₀ * μ, coeff i (icoTwoCubic_2 (weierstrassCurve_2 j₀ (X : A⟦X⟧)) p ξ -
      (weierstrassCurve_2 j₀ (X : A⟦X⟧)).Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C DA)) =
        0 := by
  intro i hi
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨hdA, isUnitElim⟩ := isUnitWeierstrassCurve j₀ h6Impl
  obtain ⟨elimInProof_16, hAMembership⟩ : ∃ W : WeierstrassCurve A⟦X⟧, W = weierstrassCurve_2 j₀ (X : A⟦X⟧) := ⟨_, rfl⟩
  rw [← hAMembership]
  rw [← hAMembership] at isUnitElim
  have hElimEqWeierstrassCurve : elimInProof_16.map (ratFunc_39 A) = weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L) := by
    rw [hAMembership, unfoldWeierstrassCurveEq, ratFuncEqHahnSeries]
  have hahnSeriesSingle_10 : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ = ratFunc_39 A elimInProof_16.Δ := by
    rw [← WeierstrassCurve.map_Δ, hElimEqWeierstrassCurve]
  have hWeierstrassCurveDistinct_3 : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [hahnSeriesSingle_10]; exact (map_ne_zero_iff _ (injectiveRatFunc A)).mpr isUnitElim.ne_zero
  have hsF : corollariesInProof_516 j₀ (HahnSeries.single 1 1 : LaurentSeries L) =
      ratFunc_39 A (corollariesInProof_516 j₀ (X : A⟦X⟧)) := by
    rw [unfoldEqInProof_67, ratFuncEqHahnSeries]
  have hsF0 : corollariesInProof_516 j₀ (HahnSeries.single 1 1 : LaurentSeries L) ≠ 0 := by
    rw [hsF]; exact (map_ne_zero_iff _ (injectiveRatFunc A)).mpr hdA.ne_zero
  have hJInvIdentity : jInv (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀ =
      ratFunc_39 A DA := by
    rw [jInvEqHahnSeries j₀ _ hj hsF0 hWeierstrassCurveDistinct_3, div_eq_iff hsF0, hsF, ← map_mul, hDA, map_mul,
      map_pow, ratFuncEqHahnSeries, map_ofNat]
  have hQ : icoXRep (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p AddSubgroupMatrixWIdentityData *
      (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p =
        ratFunc_39 A (icoTwoCubic_2 elimInProof_16 p ξ) := by
    rw [icoXRepEqXRep _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ hWeierstrassCurveDistinct_3), twoCubicMapSumGt,
      hElimEqWeierstrassCurve]
    exact unfoldSumCongrEq_9 _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact hξ k (by omega) hk.2
  have hE : Polynomial.aeval (ratFunc_39 A DA) (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      ratFunc_39 A ((trunc μ ψ).eval₂ PowerSeries.C DA) := by
    rw [trunc_map, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun a => ?_
    simp only [ratFunc_39, RingHom.comp_apply, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
    simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
  rw [hJInvIdentity, hE] at hg
  obtain ⟨logDetGt, hdU⟩ := hdA
  have hLogBound_74 : DA = 1728 * X ^ corollariesInProof_465 j₀ * ((logDetGt⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := by
    rw [← hDA, ← hdU, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨V, hV⟩ : ∃ V : A⟦X⟧, V = (1728 * ((logDetGt⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧)) ^ μ * elimInProof_16.Δ ^ p :=
    ⟨_, rfl⟩
  have hElimEqPow : DA ^ μ * elimInProof_16.Δ ^ p = X ^ (corollariesInProof_465 j₀ * μ) * V := by
    rw [hV, hLogBound_74, pow_mul]; ring
  obtain ⟨B, hBdefImpl⟩ : ∃ B : A⟦X⟧, B = icoTwoCubic_2 elimInProof_16 p ξ -
      elimInProof_16.Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C DA) := ⟨_, rfl⟩
  rw [← hBdefImpl]
  have hB : ratFunc_39 A B = ratFunc_39 A (DA ^ μ * elimInProof_16.Δ ^ p) * HahnSeries.ofPowerSeries ℤ L g := by
    rw [hBdefImpl, map_sub, map_mul, map_pow, map_add, map_intCast, ← hQ, ← hahnSeriesSingle_10, map_mul, map_pow,
      map_pow, ← hahnSeriesSingle_10]
    linear_combination ((weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p) * hg
  have hmapImpl : PowerSeries.map (algebraMap A L) B =
      X ^ (corollariesInProof_465 j₀ * μ) * (PowerSeries.map (algebraMap A L) V * g) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [hElimEqPow] at hB
    change HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) B) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) (X ^ (corollariesInProof_465 j₀ * μ) * V)) *
        HahnSeries.ofPowerSeries ℤ L g at hB
    rw [hB, ← map_mul]
    congr 1
    rw [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
  have hdvd : (X : L⟦X⟧) ^ (corollariesInProof_465 j₀ * μ) ∣ PowerSeries.map (algebraMap A L) B := ⟨_, hmapImpl⟩
  have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd i hi
  rw [coeff_map] at h0
  exact hinj (by rw [h0, map_zero])

private theorem powDvdWeierstrassCurve {R : Type} [CommRing R] (j₀ : ℤ) (p : ℕ) (t₀ : R)
    (ξ : ℕ → R⟦X⟧) (y : ℕ → R)
    (hy : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀)
    (DA : R⟦X⟧) (hDA : DA * corollariesInProof_516 j₀ (X : R⟦X⟧) = 1728 * X ^ corollariesInProof_465 j₀)
    (D₀ : R) (hFactorialIdentity : D₀ * corollariesInProof_516 j₀ t₀ = 1728 * t₀ ^ corollariesInProof_465 j₀)
    (hd₀ : IsUnit (corollariesInProof_516 j₀ t₀)) (ψ : R⟦X⟧) (μ : ℕ)
    (hB : ∀ i < corollariesInProof_465 j₀ * μ, coeff i (icoTwoCubic_2 (weierstrassCurve_2 j₀ (X : R⟦X⟧)) p ξ -
      (weierstrassCurve_2 j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C DA)) = 0) :
    t₀ ^ (corollariesInProof_465 j₀ * μ) ∣ icoTwoCubic_2 (weierstrassCurve_2 j₀ t₀) p y -
      (weierstrassCurve_2 j₀ t₀).Δ ^ p * ((j₀ : R) + (trunc μ ψ).eval D₀) := by
  obtain ⟨n, hn⟩ : ∃ n, n = corollariesInProof_465 j₀ * μ := ⟨_, rfl⟩
  rw [← hn] at hB ⊢
  obtain ⟨B, hBdefImpl⟩ : ∃ B, B = icoTwoCubic_2 (weierstrassCurve_2 j₀ (X : R⟦X⟧)) p ξ -
      (weierstrassCurve_2 j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C DA) :=
    ⟨_, rfl⟩
  rw [← hBdefImpl] at hB
  have hB0 : idealSpan_6 t₀ n B = 0 := by
    have htrImpl : trunc n B = 0 := by
      ext i
      rw [coeff_trunc, Polynomial.coeff_zero]
      split_ifs with hi
      · exact hB i hi
      · rfl
    rw [idealSpanEqIdeal_2, htrImpl, Polynomial.eval_zero, map_zero]
  have hPolynomialMembership : (weierstrassCurve_2 j₀ (X : R⟦X⟧)).map (idealSpan_6 t₀ n) =
      (weierstrassCurve_2 j₀ t₀).map (Ideal.Quotient.mk (Ideal.span {t₀ ^ n})) := by
    rw [unfoldWeierstrassCurveEq, unfoldWeierstrassCurveEq, idealSpanEqIdeal]
  have hIdealSpanIdentity_3 : idealSpan_6 t₀ n (icoTwoCubic_2 (weierstrassCurve_2 j₀ (X : R⟦X⟧)) p ξ) =
      Ideal.Quotient.mk _ (icoTwoCubic_2 (weierstrassCurve_2 j₀ t₀) p y) := by
    rw [twoCubicMapSumGt, hPolynomialMembership, twoCubicMapSumGt]
    refine unfoldSumCongrEq_9 _ _ fun k hk => ?_
    obtain ⟨hk1Impl, hkp⟩ := Finset.mem_Ico.mp hk
    rw [idealSpanEqIdeal_2]
    exact idealIdentity_46 (dvd_sub_comm.mp (hy k hk1Impl hkp n))
  have hΔ : idealSpan_6 t₀ n (weierstrassCurve_2 j₀ (X : R⟦X⟧)).Δ =
      Ideal.Quotient.mk _ (weierstrassCurve_2 j₀ t₀).Δ := by
    rw [← WeierstrassCurve.map_Δ, hPolynomialMembership, WeierstrassCurve.map_Δ]
  have hden : idealSpan_6 t₀ n (corollariesInProof_516 j₀ (X : R⟦X⟧)) =
      Ideal.Quotient.mk _ (corollariesInProof_516 j₀ t₀) := by
    rw [unfoldEqInProof_67, unfoldEqInProof_67, idealSpanEqIdeal]
  have hIdealSpanEqIdeal : idealSpan_6 t₀ n DA = Ideal.Quotient.mk _ D₀ := by
    have h1 : idealSpan_6 t₀ n DA * idealSpan_6 t₀ n (corollariesInProof_516 j₀ (X : R⟦X⟧)) =
        Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) D₀ *
          Ideal.Quotient.mk _ (corollariesInProof_516 j₀ t₀) := by
      rw [← map_mul, hDA, ← map_mul, hFactorialIdentity, map_mul, map_mul, map_pow, map_pow,
        idealSpanEqIdeal, map_ofNat, map_ofNat]
    rw [hden] at h1
    exact (hd₀.map _).mul_left_inj.mp h1
  have hC : (idealSpan_6 t₀ n).comp (PowerSeries.C (R := R)) =
      Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) := RingHom.ext (idealSpanEqIdeal_3 t₀ n)
  have logHeightLeFinrank : idealSpan_6 t₀ n ((trunc μ ψ).eval₂ PowerSeries.C DA) =
      Ideal.Quotient.mk _ ((trunc μ ψ).eval D₀) := by
    rw [Polynomial.hom_eval₂, hIdealSpanEqIdeal, hC, Polynomial.eval₂_at_apply]
  rw [hBdefImpl, map_sub, map_mul, map_pow, map_add, map_intCast, hIdealSpanIdentity_3, hΔ, logHeightLeFinrank] at hB0
  apply powDvdSub_4
  rw [map_mul, map_pow, map_add, map_intCast]
  exact sub_eq_zero.mp hB0

private theorem weierstrassCurveEqPow_7 {L : Type} [Field L] [CharZero L] (A : ValuationSubring L)
    (hDiv : WeierstrassCurveToAffineCondition) (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (hPBound : 5 ≤ p) (h6Impl : IsUnit (6 : A)) (t₀ : A) (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (AddSubgroupMatrixWIdentityData : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (supportInProof_11 : addOrderOf AddSubgroupMatrixWIdentityData = p) (T : (weierstrassCurve_2 j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (ξ : ℕ → A⟦X⟧) (y : ℕ → A)
    (hξ : ∀ k, 0 < k → k < p → (k • AddSubgroupMatrixWIdentityData).xRep 0 = ratFunc_39 A (ξ k))
    (hy : ∀ k, 0 < k → k < p → (k • T).xRep 0 = y k)
    (hya : ∀ k, 0 < k → k < p → y k - constantCoeff (ξ k) ∈ IsLocalRing.maximalIdeal A)
    (hderImpl : ∀ k, 0 < k → k < p → IsUnit (((weierstrassCurve_2 j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff (ξ k))))
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : icoXRep (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p AddSubgroupMatrixWIdentityData - j₀ -
        Polynomial.aeval (jInv (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (jInv (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∃ c : A, (weierstrassCurve_2 j₀ (t₀ : L)).Δ ^ p * (icoXRep (weierstrassCurve_2 j₀ (t₀ : L)) p T - j₀ -
      (trunc μ (PowerSeries.map (algebraMap A L) ψ)).eval (jInv (weierstrassCurve_2 j₀ (t₀ : L)) - j₀)) =
      (t₀ : L) ^ (corollariesInProof_465 j₀ * μ) * c := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨hdA, isUnitElim⟩ := isUnitWeierstrassCurve j₀ h6Impl
  obtain ⟨logDetGt, hdU⟩ := hdA
  have hd₀ : IsUnit (corollariesInProof_516 j₀ t₀) := by
    have hm : ∀ n : ℕ, 0 < n → t₀ ^ n ∈ nonunits A := fun n hn =>
      (IsLocalRing.mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ ht₀ n hn)
    unfold corollariesInProof_516
    split_ifs
    · exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 2 two_pos)
    · rw [← neg_sub]
      exact (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 3 three_pos)).neg
  obtain ⟨hHahnSeries_37, hHahnSeries_45⟩ := id hd₀
  obtain ⟨DA, hDA⟩ : ∃ D : A⟦X⟧,
      D = (1728 : A⟦X⟧) * X ^ corollariesInProof_465 j₀ * ((logDetGt⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := ⟨_, rfl⟩
  have hCorollariesIdentity_4 : DA * corollariesInProof_516 j₀ (X : A⟦X⟧) = 1728 * X ^ corollariesInProof_465 j₀ := by
    rw [hDA, ← hdU, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨D₀, hFactorialIdentity⟩ : ∃ D : A, D = (1728 : A) * t₀ ^ corollariesInProof_465 j₀ * ((hHahnSeries_37⁻¹ : Aˣ) : A) :=
    ⟨_, rfl⟩
  have hCorollariesIdentity_3 : D₀ * corollariesInProof_516 j₀ t₀ = 1728 * t₀ ^ corollariesInProof_465 j₀ := by
    rw [hFactorialIdentity, ← hHahnSeries_45, mul_assoc, Units.inv_mul, mul_one]
  have hB := coeffEqZero_118 A j₀ hj p hp h6Impl AddSubgroupMatrixWIdentityData ξ hξ DA hCorollariesIdentity_4 ψ μ g hg
  have algebraMapInProof_150 : corollariesInProof_516 j₀ (t₀ : L) = algebraMap A L (corollariesInProof_516 j₀ t₀) :=
    (unfoldEqInProof_67 (algebraMap A L) j₀ t₀).symm
  have hCastNeZeroDistinct_2 : corollariesInProof_516 j₀ (t₀ : L) ≠ 0 := by
    rw [algebraMapInProof_150]; exact (map_ne_zero_iff _ hinj).mpr hd₀.ne_zero
  have weierstrassCurve_32 : (weierstrassCurve_2 j₀ (t₀ : L)).Δ ≠ 0 := by
    rw [weierstrassCurveEqMul_4]; exact mul_ne_zero (by norm_num) hCastNeZeroDistinct_2
  have hWeierstrassCurveDistinct_3 : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [← ratFuncEqHahnSeries, ← unfoldWeierstrassCurveEq, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (injectiveRatFunc A)).mpr isUnitElim.ne_zero
  have hy' : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀ :=
    fun k hk hkp n => powDvdTrunc_3 A hDiv j₀ p hp hPBound t₀ ht₀ weierstrassCurve_32 hWeierstrassCurveDistinct_3 AddSubgroupMatrixWIdentityData supportInProof_11 T hT k hk
      hkp (ξ k) (hξ k hk hkp) (y k) (hy k hk hkp) (hya k hk hkp) (hderImpl k hk hkp) n
  obtain ⟨c, hc'⟩ := powDvdWeierstrassCurve j₀ p t₀ ξ y hy' DA hCorollariesIdentity_4 D₀ hCorollariesIdentity_3 hd₀ ψ μ hB
  refine ⟨c, ?_⟩
  have hmapped := congrArg (algebraMap A L) hc'
  rw [map_sub, map_mul, map_pow, map_add, map_intCast, twoCubicMapSumGt, unfoldWeierstrassCurveEq,
    ← WeierstrassCurve.map_Δ, unfoldWeierstrassCurveEq, ← Polynomial.eval_map_apply, map_mul, map_pow]
    at hmapped
  have hElimGtIdentity : icoTwoCubic_2 (weierstrassCurve_2 j₀ (algebraMap A L t₀)) p (fun k => algebraMap A L (y k)) =
      icoXRep (weierstrassCurve_2 j₀ (t₀ : L)) p T * (weierstrassCurve_2 j₀ (t₀ : L)).Δ ^ p := by
    rw [icoXRepEqXRep _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ weierstrassCurve_32)]
    exact unfoldSumCongrEq_9 _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact (hy k (by omega) hk.2).symm
  have hAlgebraMapEqJInv_2 : algebraMap A L D₀ = jInv (weierstrassCurve_2 j₀ (t₀ : L)) - j₀ := by
    rw [jInvEqHahnSeries j₀ _ hj hCastNeZeroDistinct_2 weierstrassCurve_32, eq_div_iff hCastNeZeroDistinct_2, algebraMapInProof_150, ← map_mul, hCorollariesIdentity_3, map_mul,
      map_pow, map_ofNat]
    rfl
  rw [trunc_map, ← hAlgebraMapEqJInv_2]
  simp only [ValuationSubring.algebraMap_apply] at hmapped hElimGtIdentity ⊢
  linear_combination hmapped - hElimGtIdentity

private theorem bEqOne {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem valuationLeOne_3 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem valuationIdentity_207 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L 1728 = 1 ∧ w.valuation L 1259712 = 1 := by
  have h6Impl := valuationLeOne_3 w 6
  push_cast at h6Impl
  have e6 := (bEqOne h6Impl (valuationLeOne_3 w p) (by rw [← map_mul, h])).1
  have h2 := valuationLeOne_3 w 2
  have h3 := valuationLeOne_3 w 3
  push_cast at h2 h3
  obtain ⟨e2, e3Impl⟩ := bEqOne h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, e6])
  refine ⟨e6, ?_, ?_⟩
  · rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, e3Impl]; simp
  · rw [show (1259712 : L) = 2 ^ 6 * 3 ^ 9 by norm_num, map_mul, map_pow, map_pow, e2, e3Impl]; simp

private theorem valuationEqOne_213 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (ht : w.valuation L t₀ < 1) :
    w.valuation L (corollariesInProof_516 j₀ t₀) = 1 := by
  unfold corollariesInProof_516
  split_ifs
  · exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))
  · rw [← neg_sub, Valuation.map_neg]
    exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))

private theorem powerSeriesIdentity_80 {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (φ : L⟦X⟧)
    (h : ∀ n, v (coeff n φ) ≤ 1) :
    ∃ ψ : v.valuationSubring⟦X⟧, PowerSeries.map (algebraMap v.valuationSubring L) ψ = φ := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n φ, h n⟩, ?_⟩
  ext n
  simp [coeff_map]

theorem hprimeExacts : CorollariesCondition_377 := by
  intro hDiv onePointZMod_41 skelInProof_7 hInt L _ _ w j₀ a b l θ t₀ p T P₀ hp hPBound hprime valuationInProof_87 ht₀ hT hP₀ matrixZMod_46
    aevalInProof_80 hderImpl
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨h6Impl, h1728, hValuationIdentity_138⟩ := valuationIdentity_207 w p valuationInProof_87
  obtain ⟨AddSubgroupMatrixWIdentityData, x, supportInProof_11, hx⟩ := onePointZMod_41 L j₀ p P₀ hj hp hPBound hP₀
  have hplImpl : ¬ (p : ℤ) ∣ (l : ℤ) := by
    intro hdvd
    have hp1 : (p : ℤ) ∣ 1 := by
      rcases hprime.1 with h | h
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_pow hdvd two_ne_zero))] at this
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_add (dvd_pow hdvd two_ne_zero) hdvd))] at this
    have := Int.eq_one_of_dvd_one (by positivity) hp1
    exact hp.one_lt.ne' (by exact_mod_cast this)
  obtain ⟨m, hm⟩ : ∃ m, m = l % p := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    intro h
    rw [hm] at h
    exact hplImpl (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := hm ▸ Nat.mod_lt _ hp.pos
  have hModAddOrderOfNsmulIdentity : l • AddSubgroupMatrixWIdentityData = m • AddSubgroupMatrixWIdentityData := by rw [hm, ← supportInProof_11, mod_addOrderOf_nsmul]
  have hValueNonneg_30 : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  obtain ⟨hx1, hc1, -⟩ := hx 1 one_pos hp.one_lt
  obtain ⟨hxm, hcmImpl, -⟩ := hx m (Nat.pos_of_ne_zero hm0) hmp
  obtain ⟨u, φ, hu, hφ, hg⟩ := skelInProof_7 L p j₀ a b l θ AddSubgroupMatrixWIdentityData (x 1) (x m) hp hPBound hprime supportInProof_11
    (by rw [← hx1, one_nsmul]) (by rw [hModAddOrderOfNsmulIdentity, hxm]) (by rw [hcmImpl, hc1, ← hValueNonneg_30, matrixZMod_46, one_nsmul])
  have hPullIdentity_2 := hInt L w p j₀ u φ hp hPBound valuationInProof_87 hu hφ
  refine ⟨u, φ, hu, hφ, fun μ => ⟨hPullIdentity_2 μ, ?_⟩⟩
  obtain ⟨g, hg⟩ := hg μ
  have isIntegralInProof_186 : ∀ k, 0 < k → k < p → ∀ n, w.valuation L (coeff n (x k)) ≤ 1 := fun k hk hkp =>
    (hx k hk hkp).2.2 inferInstance w valuationInProof_87 (fun i hi hip => (aevalInProof_80 i hi hip).1)
  have hlift : ∀ k, ∃ ξ : (w.valuation L).valuationSubring⟦X⟧, 0 < k → k < p →
      PowerSeries.map (algebraMap (w.valuation L).valuationSubring L) ξ = x k := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨ξ, hξ⟩ := powerSeriesIdentity_80 _ (x k) (isIntegralInProof_186 k h.1 h.2)
      exact ⟨ξ, fun _ _ => hξ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ξ hξ using hlift
  have hKStrictBound_2 : ∀ k, ∃ y : (w.valuation L).valuationSubring, 0 < k → k < p →
      (y : L) = (k • T).xRep 0 := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨h1, h2⟩ := aevalInProof_80 k h.1 h.2
      have hvImpl : w.valuation L ((k • T).xRep 0) ≤ 1 := by
        rw [show (k • T).xRep 0 = ((k • T).xRep 0 - (k • P₀).xRep 0) + (k • P₀).xRep 0 by ring]
        exact (Valuation.map_add _ _ _).trans (max_le h2.le h1)
      exact ⟨⟨_, hvImpl⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose y hy using hKStrictBound_2
  obtain ⟨ψ, hψ⟩ := powerSeriesIdentity_80 _ φ hPullIdentity_2
  rw [← hψ] at hg
  have hcc : ∀ k, 0 < k → k < p →
      ((constantCoeff (ξ k) : (w.valuation L).valuationSubring) : L) = (k • P₀).xRep 0 := by
    intro k hk hkp
    rw [← (hx k hk hkp).2.1, ← hξ k hk hkp, constantCoeffIdentity_5]
    rfl
  have hIsUnitEqBy_19 : IsUnit (6 : (w.valuation L).valuationSubring) := by
    refine isUnitInProof_46 _ _ ?_
    rw [← ValuationSubring.algebraMap_apply, map_ofNat, h6Impl]
  obtain ⟨c, hc⟩ := weierstrassCurveEqPow_7 (w.valuation L).valuationSubring hDiv j₀ hj p hp hPBound hIsUnitEqBy_19
    ⟨t₀, ht₀.le⟩ (aMemIsLocalRing _ _ ht₀) AddSubgroupMatrixWIdentityData supportInProof_11 T hT ξ y
    (fun k hk hkp => by
      simp only [ratFunc_39, RingHom.comp_apply, hξ k hk hkp]
      exact (hx k hk hkp).1)
    (fun k hk hkp => (hy k hk hkp).symm)
    (fun k hk hkp => by
      refine aMemIsLocalRing _ _ ?_
      have e : (((y k - constantCoeff (ξ k) : (w.valuation L).valuationSubring)) : L) =
          (k • T).xRep 0 - (k • P₀).xRep 0 := by
        rw [← hy k hk hkp, ← hcc k hk hkp]
        rfl
      rw [e]
      exact (aevalInProof_80 k hk hkp).2)
    (fun k hk hkp => by
      refine isUnitInProof_46 _ _ ?_
      rw [← ValuationSubring.algebraMap_apply, ← Polynomial.eval_map_apply,
        ← Polynomial.derivative_map, weierstrassCurveIdentity_9, map_zero,
        ValuationSubring.algebraMap_apply, hcc k hk hkp]
      exact hderImpl k hk hkp)
    ψ μ g hg
  have hd := valuationEqOne_213 w j₀ t₀ ht₀
  have hd0Impl : corollariesInProof_516 j₀ t₀ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hd; exact zero_ne_one hd
  have hAevalIdentity_24 : w.valuation L (weierstrassCurve_2 j₀ t₀).Δ = 1 := by
    rw [weierstrassCurveEqMul_4, map_mul, hValuationIdentity_138, hd, one_mul]
  have hValueNonneg_26 : (weierstrassCurve_2 j₀ t₀).Δ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hAevalIdentity_24; exact zero_ne_one hAevalIdentity_24
  have hJvImpl : w.valuation L (jInv (weierstrassCurve_2 j₀ t₀) - j₀) = w.valuation L t₀ ^ corollariesInProof_465 j₀ := by
    rw [jInvEqHahnSeries j₀ t₀ hj hd0Impl hValueNonneg_26, map_div₀, map_mul, h1728, hd, map_pow]
    simp
  have hvImpl := congrArg (w.valuation L) hc
  rw [map_mul, map_mul, map_pow, map_pow, hAevalIdentity_24, one_pow, one_mul] at hvImpl
  rw [← hψ]
  refine (le_of_eq hvImpl).trans ?_
  change w.valuation L t₀ ^ (corollariesInProof_465 j₀ * μ) * w.valuation L (c : L) ≤ _
  rw [hJvImpl, ← pow_mul]
  calc w.valuation L t₀ ^ (corollariesInProof_465 j₀ * μ) * w.valuation L (c : L)
      ≤ w.valuation L t₀ ^ (corollariesInProof_465 j₀ * μ) * 1 := by gcongr; exact c.2
    _ = _ := mul_one _

end Corollaries
