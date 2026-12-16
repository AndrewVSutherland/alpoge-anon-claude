module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.HJdefRatFunc

@[expose] public section

namespace Corollaries

open WeierstrassCurve
open scoped Classical PowerSeries Polynomial

private lemma ratFuncIdentity_17 {L : Type} [Field L] [CharZero L] (ratFunc_89 : CharZeroRatFuncCondition_3)
    (A B : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L) :
    ratFunc_29 A B p xs = RatFunc.C (p : L) * RatFunc.X -
        RatFunc.C (∑ k ∈ Finset.Ico 1 p, xs k) +
      ratFunc_33 A B (∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))) := by
  unfold ratFunc_29
  rw [Finset.sum_congr rfl (fun k _ => ratFunc_89 L A B (xs k)), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sumIdentity_246, map_sum, map_natCast]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Nat.cast_sub hp]
  push_cast
  ring

private lemma icoIdentity_31 {L : Type} [Field L] [CharZero L]
    (ratFunc_92 : CharZeroRatFuncCondition) (ratFunc_90 : CharZeroPolynomialCondition_2) (ratFunc_89 : CharZeroRatFuncCondition_3)
    (ratFunc_84 : CharZeroRatFuncCondition_2) (A B α β α' β' : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L)
    (ratFunc_86 : RatFuncRatFuncCondition A B p xs)
    (ratFuncRatFunc : ∃ h : RatFunc L, (RatFunc.C α' * ratFunc_29 A B p xs + RatFunc.C β') /
        (2 * (ratFunc_29 A B p xs ^ 3 + RatFunc.C (icoInProof_4 A p xs) * ratFunc_29 A B p xs +
          RatFunc.C (icoInProof_3 A B p xs))) =
      (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * ratFunc_24 A B) + ratFunc_33 A B h)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hValueNeZero_15 : 4 * icoInProof_4 A p xs ^ 3 + 27 * icoInProof_3 A B p xs ^ 2 ≠ 0)
    (hNeInProof : 2 * A * β - 3 * B * α ≠ 0) :
    (p : L) * (2 * icoInProof_4 A p xs * β' - 3 * icoInProof_3 A B p xs * α') * (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * β - 3 * B * α) * (4 * icoInProof_4 A p xs ^ 3 + 27 * icoInProof_3 A B p xs ^ 2) := by
  obtain ⟨h, hh⟩ := ratFuncRatFunc
  have hRatFunc_10 := ratFunc_86
  unfold RatFuncRatFuncCondition at hRatFunc_10
  set I := ratFunc_29 A B p xs with hIdef
  set A' := icoInProof_4 A p xs with hA'
  set B' := icoInProof_3 A B p xs with hB'
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with hGdef
  have rEqZero := valueNeZero_283 A B
  obtain ⟨a, b, U, hU, hb⟩ := ratFunc_90 L A B α β hΔ
  obtain ⟨a', b', U', hU', hb'⟩ := ratFunc_90 L A' B' α' β' hValueNeZero_15
  have hf : (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * ratFunc_24 A B) =
      RatFunc.C a + RatFunc.C b * RatFunc.X +
        ratFunc_33 A B (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * ratFunc_22 RatFunc.X) := by
    have hI := ratFunc_84 L A B A B RatFunc.X U (by rw [ratFuncEqOne_2]; simp [ratFunc_24])
      (by rw [ratFuncEqOne_2]; exact one_ne_zero)
    rw [hI]
    have e := congrArg (Polynomial.aeval (RatFunc.X : RatFunc L)) hU
    simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      map_ofNat, RatFunc.algebraMap_eq_C] at e
    have hf1 : RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B ≠ (0 : RatFunc L) := rEqZero
    have hc : Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) /
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) *
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) =
        Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hf1)
    unfold ratFunc_24
    rw [div_eq_iff (mul_ne_zero two_ne_zero hf1)]
    linear_combination e + hc
  rcases eq_or_ne G 0 with hG | hG
  ·
    exfalso
    rw [hG, mul_zero, div_zero, hf] at hh
    have key : RatFunc.C a + RatFunc.C b * RatFunc.X = ratFunc_33 A B
        (-(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * ratFunc_22 RatFunc.X) -
          h) := by
      rw [subIdentity_148, show -(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * ratFunc_22 RatFunc.X) =
          RatFunc.C (-1) * (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * ratFunc_22 RatFunc.X) by
            simp, ratFuncIdentity_3]
      simp only [map_neg, map_one]
      linear_combination -hh
    obtain ⟨_, hb0Impl⟩ := ratFunc_92 L A B a b _ hΔ key
    apply hNeInProof
    rw [hb0Impl] at hb
    linear_combination -hb / 3
  · have hJImpl : ratFunc_22 I ≠ 0 := by
      intro h0
      apply hG
      rw [← hRatFunc_10, h0]
      ring
    have hg : (RatFunc.C α' * I + RatFunc.C β') / (2 * G) = RatFunc.C a' + RatFunc.C b' * I +
        ratFunc_33 A B (Polynomial.aeval I U' / G * ratFunc_22 I) := by
      rw [ratFunc_84 L A B A' B' I U' hRatFunc_10 hJImpl]
      have e := congrArg (Polynomial.aeval I) hU'
      simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
        map_ofNat, RatFunc.algebraMap_eq_C] at e
      rw [← hGdef] at e
      have hc : Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') / (2 * G) * (2 * G) =
          Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') :=
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hG)
      rw [div_eq_iff (mul_ne_zero two_ne_zero hG)]
      linear_combination e + hc
    rw [hg, hf] at hh
    have hI := ratFuncIdentity_17 ratFunc_89 A B p hp xs
    rw [← hIdef] at hI
    set S := ∑ k ∈ Finset.Ico 1 p, xs k
    set H := ∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))
    set uniformPointsIffValuationSubring := Polynomial.aeval RatFunc.X U /
      (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * ratFunc_22 RatFunc.X
    set IsOpenConvexCondition := Polynomial.aeval I U' / G * ratFunc_22 I
    have key : RatFunc.C (a' - b' * S - a) + RatFunc.C (b' * p - b) * RatFunc.X =
        ratFunc_33 A B (uniformPointsIffValuationSubring + h - RatFunc.C b' * H - IsOpenConvexCondition) := by
      rw [subIdentity_148, subIdentity_148, addIdentity_388, ratFuncIdentity_3]
      simp only [map_sub, map_mul]
      linear_combination hh - RatFunc.C b' * hI
    obtain ⟨_, hbbImpl⟩ := ratFunc_92 L A B _ _ _ hΔ key
    linear_combination (-((p : L) * (4 * A ^ 3 + 27 * B ^ 2)) / 3) * hb' +
      ((4 * A' ^ 3 + 27 * B' ^ 2) / 3) * hb +
      (2 * (4 * A ^ 3 + 27 * B ^ 2) * (4 * A' ^ 3 + 27 * B' ^ 2) / 3) * hbbImpl

private lemma icoIdentity_32 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : R) (p : ℕ)
    (x : ℕ → R) : φ (icoInProof_4 A p x) = icoInProof_4 (φ A) p (fun k => φ (x k)) := by
  simp [icoInProof_4, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma icoIdentity_14 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : R) (p : ℕ)
    (x : ℕ → R) : φ (icoInProof_3 A B p x) = icoInProof_3 (φ A) (φ B) p (fun k => φ (x k)) := by
  simp [icoInProof_3, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma icoIdentity_19 {R : Type} [CommRing R] (A : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : icoInProof_4 A p x = icoInProof_4 A p y := by
  unfold icoInProof_4
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma icoIdentity_29 {R : Type} [CommRing R] (A B : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : icoInProof_3 A B p x = icoInProof_3 A B p y := by
  unfold icoInProof_3
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma ratFuncIdentity_20 {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : ratFunc_29 A B p x = ratFunc_29 A B p y := by
  unfold ratFunc_29
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma iffUnfoldIcoIdentity {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    RatFuncRatFuncCondition A B p x ↔ RatFuncRatFuncCondition A B p y := by
  unfold RatFuncRatFuncCondition
  rw [ratFuncIdentity_20 A B p h, icoIdentity_19 A p h, icoIdentity_29 A B p h]

private lemma mulIdentity_626 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h1, h2, h3]
  ring

private lemma mulIdentity_1121 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₆ = -864 * W.a₆ := by
  simp only [c₆, b₂, b₄, b₆, h1, h2, h3]
  ring

private lemma powIdentity_309 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h1, h2, h3]
  ring

private lemma weierstrassCurveEqIco_2 {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (weierstrassCurve_4 W p T).a₄ = icoInProof_4 W.a₄ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄ =
      2 * (3 * (k • T).xRep 0 ^ 2 + W.a₄) := fun k => by
    simp only [b₂, b₄, h1, h2, h3]
    ring
  simp only [weierstrassCurve_4, icoXRep_2, icoInProof_4, e, ← Finset.mul_sum]
  ring

private lemma weierstrassCurveEqIco {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (weierstrassCurve_4 W p T).a₆ = icoInProof_3 W.a₄ W.a₆ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 +
      3 * W.b₄ * (k • T).xRep 0 + W.b₆ =
      2 * (5 * (k • T).xRep 0 ^ 3 + 3 * W.a₄ * (k • T).xRep 0 + 2 * W.a₆) := fun k => by
    simp only [b₂, b₄, b₆, h1, h2, h3]
    ring
  have hb : W.b₂ = 0 := by simp only [b₂, h1, h2]; ring
  have hs : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 +
      3 * W.b₄ * (k • T).xRep 0 + W.b₆) =
      2 * ∑ k ∈ Finset.Ico 1 p,
        (5 * (k • T).xRep 0 ^ 3 + 3 * W.a₄ * (k • T).xRep 0 + 2 * W.a₆) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => e k)
  simp only [weierstrassCurve_4, icoXRep_3, icoInProof_3]
  rw [hs, hb]
  ring

private lemma powerSeriesConstantCoeff_2 {K : Type} [CommRing K] (f : K⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.derivative (R := K) f) = PowerSeries.coeff 1 f := by
  have h := PowerSeries.coeff_derivative f 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h]
  simp

private lemma powerSeriesDerivative_6 {K : Type} [Field K] [CharZero K]
    (ratFunc_91 : CharZeroWeierstrassCurveCondition_3) (ratFunc_85 : CharZeroWeierstrassCurveCondition_5) (ratFunc_94 : CharZeroHahnSeriesCondition)
    (ratFunc_92 : CharZeroRatFuncCondition) (ratFunc_90 : CharZeroPolynomialCondition_2) (ratFunc_89 : CharZeroRatFuncCondition_3)
    (ratFunc_84 : CharZeroRatFuncCondition_2) (W : WeierstrassCurve (LaurentSeries K)) (A B : K⟦X⟧) (p : ℕ)
    (T : W.toAffine.Point) (x : ℕ → K⟦X⟧) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (hA : W.a₄ = HahnSeries.ofPowerSeries ℤ K A) (hB : W.a₆ = HahnSeries.ofPowerSeries ℤ K B)
    (hp : p.Prime) (hPBound : 5 ≤ p) (hT : addOrderOf T = p)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k))
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hNeInProof : 2 * A * PowerSeries.derivative (R := K) B -
      3 * B * PowerSeries.derivative (R := K) A ≠ 0) :
    (p : K⟦X⟧) * (2 * icoInProof_4 A p x * PowerSeries.derivative (R := K) (icoInProof_3 A B p x) -
        3 * icoInProof_3 A B p x * PowerSeries.derivative (R := K) (icoInProof_4 A p x)) *
        (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * PowerSeries.derivative (R := K) B - 3 * B * PowerSeries.derivative (R := K) A) *
        (4 * icoInProof_4 A p x ^ 3 + 27 * icoInProof_3 A B p x ^ 2) := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  have expInProof_148 : (-16 : K⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
    rw [map_neg, map_ofNat, map_zero] at h'
    norm_num at h'
  have hne0 : ∀ f : K⟦X⟧, f ≠ 0 → HahnSeries.ofPowerSeries ℤ K f ≠ 0 := fun f hf h0 =>
    hf (hinj (by rw [h0, map_zero]))
  have hModularFormIdentity_2 : W.Δ ≠ 0 := by
    rw [powIdentity_309 W h1 h2 h3, hA, hB]
    have := hne0 _ (mul_ne_zero expInProof_148 hΔ)
    simpa [map_mul, map_add, map_pow, map_neg, map_ofNat] using this
  have hN := ratFunc_85 _ W p T h1 h2 h3 hModularFormIdentity_2 hp hPBound hT
  rw [hA, hB, iffUnfoldIcoIdentity _ _ p hx] at hN
  have ratFuncRatFunc := ratFunc_94 K A B p x hN
  rw [icoIdentity_32, icoIdentity_14] at ratFuncRatFunc
  have hBaseChangeEqAlgebraMap : 4 * HahnSeries.ofPowerSeries ℤ K A ^ 3 +
      27 * HahnSeries.ofPowerSeries ℤ K B ^ 2 ≠ 0 := by
    have := hne0 _ hΔ
    simpa [map_mul, map_add, map_pow, map_ofNat] using this
  have hValueNeZero_15 : 4 * icoInProof_4 (HahnSeries.ofPowerSeries ℤ K A) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 3 +
      27 * icoInProof_3 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 2 ≠ 0 := by
    have hq := ratFunc_91 _ W p T hModularFormIdentity_2 hp hPBound hT
    have hWeierstrassCurveDistinct_2 : (weierstrassCurve_4 W p T).Δ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      exact pow_ne_zero p hModularFormIdentity_2 hq.symm
    have hq1Impl : (weierstrassCurve_4 W p T).a₁ = 0 := h1
    have hq2Impl : (weierstrassCurve_4 W p T).a₂ = 0 := h2
    have hq3 : (weierstrassCurve_4 W p T).a₃ = 0 := h3
    rw [powIdentity_309 _ hq1Impl hq2Impl hq3, weierstrassCurveEqIco_2 W p T h1 h2 h3,
      weierstrassCurveEqIco W p T h1 h2 h3, hA, hB, icoIdentity_19 _ p hx,
      icoIdentity_29 _ _ p hx] at hWeierstrassCurveDistinct_2
    intro h0
    apply hWeierstrassCurveDistinct_2
    rw [h0, mul_zero]
  have hHahnSeriesOfPowerSeries : 2 * HahnSeries.ofPowerSeries ℤ K A *
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) B) -
      3 * HahnSeries.ofPowerSeries ℤ K B *
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) A) ≠ 0 := by
    have := hne0 _ hNeInProof
    simpa [map_mul, map_sub, map_ofNat] using this
  have key := icoIdentity_31 ratFunc_92 ratFunc_90 ratFunc_89 ratFunc_84 (HahnSeries.ofPowerSeries ℤ K A)
    (HahnSeries.ofPowerSeries ℤ K B) _ _ _ _ p (by omega)
    (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) hN ratFuncRatFunc hBaseChangeEqAlgebraMap hValueNeZero_15 hHahnSeriesOfPowerSeries
  rw [← icoIdentity_32, ← icoIdentity_14] at key
  apply hinj
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat]
  linear_combination key

theorem charZeroLaurentSeries : CorollariesCondition_436 := by
  intro hPBound_14 hPBound_20 ratFunc_91 ratFunc_85 ratFunc_94 ratFunc_92 ratFunc_90 ratFunc_89 ratFunc_84 K _ _ p j₀ a b l θ T x₁ toAffinePoint_54 hp hPBound lmulCharpoly_4 hT hx₁ hPBound_18
    matrixZMod_46 hallImpl
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  choose! x hx using hallImpl
  have hx' : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact hx k (by omega) hk.2
  obtain ⟨T₀, hT₀, hred⟩ := hPBound_14 K j₀ p T x₁ hp hPBound hT hx₁
  have hc : ∀ k ∈ Finset.Ico 1 p, PowerSeries.constantCoeff (x k) = (k • T₀).xRep 0 := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨y, hy, hy0⟩ := hred k (by omega) hk'.2
    rw [hinj ((hx' k hk).symm.trans hy), hy0]
  have hp1 : 1 < p := hp.one_lt
  have hZMODEqModModEq : 0 < l % p := by
    rcases Nat.eq_zero_or_pos (l % p) with h0 | h0
    · exfalso
      have hdl : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
      have h1 : (p : ℤ) ∣ 1 := by
        rcases lmulCharpoly_4.1 with ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩
        · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
        · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
      have := Int.eq_one_of_dvd_one (by positivity) h1
      omega
    · exact h0
  have hlt : l % p < p := Nat.mod_lt l hp.pos
  have hxl : toAffinePoint_54 = x (l % p) := by
    apply hinj
    rw [← hPBound_18, ← hx' (l % p) (Finset.mem_Ico.mpr ⟨hZMODEqModModEq, hlt⟩)]
    rw [← hT, mod_addOrderOf_nsmul]
  have hx1 : x₁ = x 1 := by
    apply hinj
    rw [← hx₁, ← hx' 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩), one_nsmul]
  have hl : (l • T₀).xRep 0 = corollariesInProof_9 j₀ θ (T₀.xRep 0) := by
    have e1 := hc (l % p) (Finset.mem_Ico.mpr ⟨hZMODEqModModEq, hlt⟩)
    have e2 := hc 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩)
    rw [← hxl] at e1
    rw [← hx1, one_nsmul] at e2
    rw [← hT₀, mod_addOrderOf_nsmul] at e1
    rw [← e1, ← e2]
    exact matrixZMod_46
  obtain ⟨θ', hcaseImpl⟩ := hPBound_20 K p j₀ a b l θ T₀ hp hPBound lmulCharpoly_4 hT₀ hl
  rcases lmulCharpoly_4.1 with ⟨hj, hθ, hab, _⟩ | ⟨hj, hθ, hab, _⟩
  · subst hj
    have hPowIdentity_269 : θ' ^ 2 + 1 = 0 ∧ (weierstrassCurve_4 (weierstrassCurve_2 1728 (0 : K)) p T₀).c₄ =
        ((a : K) + b * θ') ^ 4 * 1296 ∧ (weierstrassCurve_4 (weierstrassCurve_2 1728 (0 : K)) p T₀).c₆ = 0 := by
      rcases hcaseImpl with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · norm_num at h
    obtain ⟨hIcoMembership, hc4Impl, hc6Impl⟩ := hPowIdentity_269
    have h1 : (weierstrassCurveLaurentSeries K 1728).a₁ = 0 := by simp [weierstrassCurveLaurentSeries, weierstrassCurve_2]
    have h2 : (weierstrassCurveLaurentSeries K 1728).a₂ = 0 := by simp [weierstrassCurveLaurentSeries, weierstrassCurve_2]
    have h3 : (weierstrassCurveLaurentSeries K 1728).a₃ = 0 := by simp [weierstrassCurveLaurentSeries, weierstrassCurve_2]
    have hA : (weierstrassCurveLaurentSeries K 1728).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [weierstrassCurveLaurentSeries, weierstrassCurve_2]
    have hB : (weierstrassCurveLaurentSeries K 1728).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [weierstrassCurveLaurentSeries, weierstrassCurve_2]
    have hdA : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) = 0 :=
      PowerSeries.derivative_C
    have hdB : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) =
        PowerSeries.C (-54 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have hSupportedEqSubalgebra : 4 * PowerSeries.C (-27 : K) ^ 3 + 27 * (PowerSeries.C (-54 : K) * PowerSeries.X) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have hPowerSeries_10 : 2 * PowerSeries.C (-27 : K) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) -
        3 * (PowerSeries.C (-54 : K) * PowerSeries.X) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) ≠ 0 := by
      rw [hdA, hdB]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have expSymElim := powerSeriesDerivative_6 ratFunc_91 ratFunc_85 ratFunc_94 ratFunc_92 ratFunc_90 ratFunc_89 ratFunc_84 (weierstrassCurveLaurentSeries K 1728)
      _ _ p T x h1 h2 h3 hA hB hp hPBound hT hx' hSupportedEqSubalgebra hPowerSeries_10
    rw [hdA, hdB] at expSymElim
    have SubDegCondition := congrArg (PowerSeries.constantCoeff (R := K)) expSymElim
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      powerSeriesConstantCoeff_2, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at SubDegCondition
    set a4Impl := PowerSeries.constantCoeff (R := K) (icoInProof_4 (PowerSeries.C (-27 : K)) p x) with powerSeriesConstantCoeff_4
    set phiInProof := PowerSeries.constantCoeff (R := K)
      (icoInProof_3 (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x) with icoPowerSeries
    have q1Impl : (weierstrassCurve_4 (weierstrassCurve_2 1728 (0 : K)) p T₀).a₁ = 0 := by
      simp [weierstrassCurve_4, weierstrassCurve_2]
    have q2Impl : (weierstrassCurve_4 (weierstrassCurve_2 1728 (0 : K)) p T₀).a₂ = 0 := by
      simp [weierstrassCurve_4, weierstrassCurve_2]
    have q3Impl : (weierstrassCurve_4 (weierstrassCurve_2 1728 (0 : K)) p T₀).a₃ = 0 := by
      simp [weierstrassCurve_4, weierstrassCurve_2]
    have hWeierstrassCurveIdentity_4 : a4Impl = (weierstrassCurve_4 (weierstrassCurve_2 1728 (0 : K)) p T₀).a₄ := by
      rw [powerSeriesConstantCoeff_4, icoIdentity_32 (PowerSeries.constantCoeff (R := K)), icoIdentity_19 _ p hc,
        weierstrassCurveEqIco_2 _ p T₀ (by simp [weierstrassCurve_2]) (by simp [weierstrassCurve_2])
          (by simp [weierstrassCurve_2])]
      simp [weierstrassCurve_2]
    have hWeierstrassCurveIdentity_7 : phiInProof = (weierstrassCurve_4 (weierstrassCurve_2 1728 (0 : K)) p T₀).a₆ := by
      rw [icoPowerSeries, icoIdentity_14 (PowerSeries.constantCoeff (R := K)), icoIdentity_29 _ _ p hc,
        weierstrassCurveEqIco _ p T₀ (by simp [weierstrassCurve_2]) (by simp [weierstrassCurve_2])
          (by simp [weierstrassCurve_2])]
      simp [weierstrassCurve_2]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * hIcoMembership
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have ha4 : -48 * a4Impl = ((a : K) + b * θ') ^ 4 * 1296 := by
      rw [hWeierstrassCurveIdentity_4, ← mulIdentity_626 _ q1Impl q2Impl q3Impl]
      exact hc4Impl
    have hRatFunc_9 : a4Impl ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha4
      exact pow_ne_zero 4 hκ (by linear_combination -ha4 / 1296)
    have hVAddEqB : phiInProof = 0 := by
      have e : -864 * phiInProof = 0 := by rw [hWeierstrassCurveIdentity_7, ← mulIdentity_1121 _ q1Impl q2Impl q3Impl]; exact hc6Impl
      linear_combination -e / 864
    rw [hVAddEqB] at SubDegCondition
    refine ⟨PowerSeries.C (-48 : K) * icoInProof_4 (PowerSeries.C (-27 : K)) p x,
      PowerSeries.C (-864 : K) *
        icoInProof_3 (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x,
      ?_, ?_, fun _ => ?_, fun h => by norm_num at h⟩
    · rw [mulIdentity_626 (weierstrassCurve_4 _ p T) h1 h2 h3, weierstrassCurveEqIco_2 _ p T h1 h2 h3, hA,
        icoIdentity_19 _ p hx',
        ← icoIdentity_32, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [mulIdentity_1121 (weierstrassCurve_4 _ p T) h1 h2 h3, weierstrassCurveEqIco _ p T h1 h2 h3, hA, hB,
        icoIdentity_29 _ _ p hx', ← icoIdentity_14, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← powerSeriesConstantCoeff_4]
      apply mul_left_cancel₀ hRatFunc_9
      linear_combination 9216 * SubDegCondition
  · subst hj
    have hPowIdentity_269 : θ' ^ 2 + θ' + 1 = 0 ∧ (weierstrassCurve_4 (weierstrassCurve_2 0 (0 : K)) p T₀).c₄ = 0 ∧
        (weierstrassCurve_4 (weierstrassCurve_2 0 (0 : K)) p T₀).c₆ = ((a : K) + b * θ') ^ 6 * 46656 := by
      rcases hcaseImpl with ⟨h, _⟩ | ⟨_, h⟩
      · norm_num at h
      · exact h
    obtain ⟨hIcoMembership, hc4Impl, hc6Impl⟩ := hPowIdentity_269
    have h1 : (weierstrassCurveLaurentSeries K 0).a₁ = 0 := by simp [weierstrassCurveLaurentSeries, weierstrassCurve_2]
    have h2 : (weierstrassCurveLaurentSeries K 0).a₂ = 0 := by simp [weierstrassCurveLaurentSeries, weierstrassCurve_2]
    have h3 : (weierstrassCurveLaurentSeries K 0).a₃ = 0 := by simp [weierstrassCurveLaurentSeries, weierstrassCurve_2]
    have hA : (weierstrassCurveLaurentSeries K 0).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [weierstrassCurveLaurentSeries, weierstrassCurve_2]
    have hB : (weierstrassCurveLaurentSeries K 0).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [weierstrassCurveLaurentSeries, weierstrassCurve_2]
    have hdA : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) =
        PowerSeries.C (-27 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have hdB : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) = 0 :=
      PowerSeries.derivative_C
    have hSupportedEqSubalgebra : 4 * (PowerSeries.C (-27 : K) * PowerSeries.X) ^ 3 + 27 * PowerSeries.C (-54 : K) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have hPowerSeries_10 : 2 * (PowerSeries.C (-27 : K) * PowerSeries.X) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) -
        3 * PowerSeries.C (-54 : K) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) ≠ 0 := by
      rw [hdA, hdB]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have expSymElim := powerSeriesDerivative_6 ratFunc_91 ratFunc_85 ratFunc_94 ratFunc_92 ratFunc_90 ratFunc_89 ratFunc_84 (weierstrassCurveLaurentSeries K 0)
      _ _ p T x h1 h2 h3 hA hB hp hPBound hT hx' hSupportedEqSubalgebra hPowerSeries_10
    rw [hdA, hdB] at expSymElim
    have SubDegCondition := congrArg (PowerSeries.constantCoeff (R := K)) expSymElim
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      powerSeriesConstantCoeff_2, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at SubDegCondition
    set a4Impl := PowerSeries.constantCoeff (R := K)
      (icoInProof_4 (PowerSeries.C (-27 : K) * PowerSeries.X) p x) with powerSeriesConstantCoeff_4
    set phiInProof := PowerSeries.constantCoeff (R := K)
      (icoInProof_3 (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x) with icoPowerSeries
    have q1Impl : (weierstrassCurve_4 (weierstrassCurve_2 0 (0 : K)) p T₀).a₁ = 0 := by
      simp [weierstrassCurve_4, weierstrassCurve_2]
    have q2Impl : (weierstrassCurve_4 (weierstrassCurve_2 0 (0 : K)) p T₀).a₂ = 0 := by
      simp [weierstrassCurve_4, weierstrassCurve_2]
    have q3Impl : (weierstrassCurve_4 (weierstrassCurve_2 0 (0 : K)) p T₀).a₃ = 0 := by
      simp [weierstrassCurve_4, weierstrassCurve_2]
    have hWeierstrassCurveIdentity_4 : a4Impl = (weierstrassCurve_4 (weierstrassCurve_2 0 (0 : K)) p T₀).a₄ := by
      rw [powerSeriesConstantCoeff_4, icoIdentity_32 (PowerSeries.constantCoeff (R := K)), icoIdentity_19 _ p hc,
        weierstrassCurveEqIco_2 _ p T₀ (by simp [weierstrassCurve_2]) (by simp [weierstrassCurve_2])
          (by simp [weierstrassCurve_2])]
      simp [weierstrassCurve_2]
    have hWeierstrassCurveIdentity_7 : phiInProof = (weierstrassCurve_4 (weierstrassCurve_2 0 (0 : K)) p T₀).a₆ := by
      rw [icoPowerSeries, icoIdentity_14 (PowerSeries.constantCoeff (R := K)), icoIdentity_29 _ _ p hc,
        weierstrassCurveEqIco _ p T₀ (by simp [weierstrassCurve_2]) (by simp [weierstrassCurve_2])
          (by simp [weierstrassCurve_2])]
      simp [weierstrassCurve_2]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * hIcoMembership
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have hVAddEqB : -864 * phiInProof = ((a : K) + b * θ') ^ 6 * 46656 := by
      rw [hWeierstrassCurveIdentity_7, ← mulIdentity_1121 _ q1Impl q2Impl q3Impl]
      exact hc6Impl
    have hPhiDistinct : phiInProof ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hVAddEqB
      exact pow_ne_zero 6 hκ (by linear_combination -hVAddEqB / 46656)
    have ha4 : a4Impl = 0 := by
      have e : -48 * a4Impl = 0 := by rw [hWeierstrassCurveIdentity_4, ← mulIdentity_626 _ q1Impl q2Impl q3Impl]; exact hc4Impl
      linear_combination -e / 48
    rw [ha4] at SubDegCondition
    refine ⟨PowerSeries.C (-48 : K) * icoInProof_4 (PowerSeries.C (-27 : K) * PowerSeries.X) p x,
      PowerSeries.C (-864 : K) *
        icoInProof_3 (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x,
      ?_, ?_, fun h => by norm_num at h, fun _ => ?_⟩
    · rw [mulIdentity_626 (weierstrassCurve_4 _ p T) h1 h2 h3, weierstrassCurveEqIco_2 _ p T h1 h2 h3, hA,
        icoIdentity_19 _ p hx', ← icoIdentity_32, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [mulIdentity_1121 (weierstrassCurve_4 _ p T) h1 h2 h3, weierstrassCurveEqIco _ p T h1 h2 h3, hA, hB,
        icoIdentity_29 _ _ p hx', ← icoIdentity_14, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← icoPowerSeries]
      apply mul_left_cancel₀ hPhiDistinct
      linear_combination (256 / 27) * SubDegCondition


end Corollaries
