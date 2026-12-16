module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition2

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField Module
open scoped Classical

private theorem icoIdentity_25 {K : Type} [Field K] (W : WeierstrassCurve K) {p m : ℕ}
    (hp : p.Prime) (hm : ¬ p ∣ m) (T : W.toAffine.Point) (hT : p • T = 0) :
    ∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • m • T).xRep 0) =
      ∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0) := by
  have hred : ∀ n : ℕ, n • T = (n % p) • T := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n p]
    rw [add_nsmul, mul_nsmul', smul_comm p (n / p) T, hT, nsmul_zero, add_zero]
  have hnd : ∀ k ∈ Finset.Ico 1 p, ¬ p ∣ k * m := by
    intro k hk hdvd
    rw [Finset.mem_Ico] at hk
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · exact hm h
  have hinj : Set.InjOn (fun k => k * m % p) (Finset.Ico 1 p : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.coe_Ico, Set.mem_Ico] at hk₁ hk₂
    have h' : ((k₁ * m : ℕ) : ZMod p) = ((k₂ * m : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
    have : Fact p.Prime := ⟨hp⟩
    have hm0 : (m : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    push_cast at h'
    have h'' : (k₁ : ZMod p) = k₂ := mul_right_cancel₀ hm0 h'
    rw [ZMod.natCast_eq_natCast_iff'] at h''
    rwa [Nat.mod_eq_of_lt hk₁.2, Nat.mod_eq_of_lt hk₂.2] at h''
  have hmaps : ∀ k ∈ Finset.Ico 1 p, k * m % p ∈ Finset.Ico 1 p := by
    intro k hk
    have h0 : k * m % p ≠ 0 := fun h => hnd k hk (Nat.dvd_of_mod_eq_zero h)
    rw [Finset.mem_Ico]
    exact ⟨Nat.one_le_iff_ne_zero.mpr h0, Nat.mod_lt _ hp.pos⟩
  have hsurj : Set.SurjOn (fun k => k * m % p) (Finset.Ico 1 p : Set ℕ) (Finset.Ico 1 p) := by
    have himage : (Finset.Ico 1 p).image (fun k => k * m % p) = Finset.Ico 1 p := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
        exact hmaps k hk
      · rw [Finset.card_image_of_injOn hinj]
    intro z hz
    rw [← himage] at hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨k, hk, rfl⟩
  refine Finset.prod_nbij (fun k => k * m % p) hmaps hinj hsurj ?_
  intro k _
  rw [smul_smul, hred (k * m)]

private theorem unfoldIcoIdentityEq {K : Type} [Field K] (W : WeierstrassCurve K) {p m : ℕ}
    (hp : p.Prime) (hm : ¬ p ∣ m) (T : W.toAffine.Point) (hT : p • T = 0) :
    icoTwoCubic W p (m • T) = icoTwoCubic W p T := by
  unfold icoTwoCubic
  rw [icoIdentity_25 W hp hm T hT]


private theorem zModNatCastZmodSurjectiveEq {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e : (Fin 2 → ZMod p) →+ G) (k : ZMod p) (v : Fin 2 → ZMod p) : e (k • v) = k.val • e v := by
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem primeOutEq {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W)
    (u : Fin 2 → ZMod p) {k : ZMod p} (hk : k ≠ 0) :
    icoTwoCubic _ p (e (k • u)) = icoTwoCubic _ p (e u) := by
  have hp : p.Prime := Fact.out
  have hm : ¬ p ∣ k.val := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact hk
  have hT : p • e u = 0 := by
    rw [← map_nsmul]
    convert map_zero e
    ext i
    simp
  rw [zModNatCastZmodSurjectiveEq]
  exact unfoldIcoIdentityEq _ hp hm _ hT

private theorem xIdentity_197 {K : Type} [Field K] {a b : Fin 2 → K} (ha : a ≠ 0)
    (hab : ¬ ∃ k : K, b = k • a) (x y : K) (h : x • a + y • b = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    simp only [zero_smul, add_zero, smul_eq_zero] at h
    exact ⟨h.resolve_right ha, rfl⟩
  · exfalso
    apply hab
    refine ⟨-(y⁻¹ * x), ?_⟩
    have hb : y • b = -(x • a) := eq_neg_of_add_eq_zero_right h
    calc b = y⁻¹ • (y • b) := by rw [smul_smul, inv_mul_cancel₀ hy, one_smul]
      _ = -(y⁻¹ * x) • a := by rw [hb, smul_neg, smul_smul, neg_smul]

private theorem rangeIdentity_14 {K : Type} [Field K] {u a : Fin 2 → K} (hu : u ≠ 0)
    (hua : ∀ x y : K, x • u + y • a = 0 → x = 0 ∧ y = 0) (b : Fin 2 → K) :
    ∃ β α : K, b = β • u + α • a := by
  have hD : u 0 * a 1 - u 1 * a 0 ≠ 0 := by
    intro hD
    have h1 := hua (a 1) (-u 1) (by
      ext i
      revert i
      rw [Fin.forall_fin_two]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      constructor <;> first | linear_combination hD | linear_combination -hD | ring)
    have h0 := hua (a 0) (-u 0) (by
      ext i
      revert i
      rw [Fin.forall_fin_two]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      constructor <;> first | linear_combination hD | linear_combination -hD | ring)
    apply hu
    ext i
    fin_cases i
    · simpa using h0.2
    · simpa using h1.2
  refine ⟨(b 0 * a 1 - b 1 * a 0) / (u 0 * a 1 - u 1 * a 0),
    (u 0 * b 1 - u 1 * b 0) / (u 0 * a 1 - u 1 * a 0), ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
    ring

private theorem oneNeZeroNegEqZero {K : Type} [Field K] {u a b : Fin 2 → K} {t s c c' β α : K}
    (hua : ∀ x y : K, x • u + y • a = 0 → x = 0 ∧ y = 0)
    (hubImpl : ∀ x y : K, x • u + y • b = 0 → x = 0 ∧ y = 0)
    (hab : ∀ x y : K, x • a + y • b = 0 → x = 0 ∧ y = 0)
    (hb : b = β • u + α • a) (hc' : s • b + c' • u = (β * (t * s)) • u + α • (s • a + c • u))
    (hs : s ≠ 0) (ht0Impl : t ≠ 0) (ht1Impl : t ≠ 1) (htm : t ≠ -1)
    (hga : ∃ k : K, s • a + c • u = k • a ∨ s • a + c • u = k • b)
    (hgb : ∃ k : K, s • b + c' • u = k • a ∨ s • b + c' • u = k • b) : False := by
  have hβ : β ≠ 0 := by
    rintro rfl
    have := (hab α (-1) (by rw [hb]; module)).2
    exact one_ne_zero (neg_eq_zero.mp this)
  have E : c' = β * (t * s) + α * c - s * β := by
    have := (hua (s * β + c' - β * (t * s) - α * c) 0 (by
      rw [hb] at hc'
      linear_combination (norm := module) hc')).1
    linear_combination this
  obtain ⟨k, hk | hk⟩ := hga <;> obtain ⟨k', hk' | hk'⟩ := hgb
  ·
    have hc : c = 0 := (hua c (s - k) (by linear_combination (norm := module) hk)).1
    have hcImpl : c' = -(s * β) := by
      have := (hua (s * β + c') (s * α - k') (by
        rw [hb] at hk'
        linear_combination (norm := module) hk')).1
      linear_combination this
    have h : β * s * t = 0 := by linear_combination -E + hcImpl - α * hc
    exact mul_ne_zero (mul_ne_zero hβ hs) ht0Impl h
  ·
    have hc : c = 0 := (hua c (s - k) (by linear_combination (norm := module) hk)).1
    have hcImpl : c' = 0 := (hubImpl c' (s - k') (by linear_combination (norm := module) hk')).1
    have h : β * s * (t - 1) = 0 := by linear_combination -E + hcImpl - α * hc
    exact mul_ne_zero (mul_ne_zero hβ hs) (sub_ne_zero.mpr ht1Impl) h
  ·
    have h1 := hua (c - k * β) (s - k * α) (by
      rw [hb] at hk
      linear_combination (norm := module) hk)
    have hcImpl : c' = -(s * β) := by
      have := (hua (s * β + c') (s * α - k') (by
        rw [hb] at hk'
        linear_combination (norm := module) hk')).1
      linear_combination this
    have h : β * s * (t + 1) = 0 := by
      linear_combination -E + hcImpl - α * h1.1 + β * h1.2
    exact mul_ne_zero (mul_ne_zero hβ hs) (fun h' => htm (eq_neg_of_add_eq_zero_left h')) h
  ·
    have h1 := hua (c - k * β) (s - k * α) (by
      rw [hb] at hk
      linear_combination (norm := module) hk)
    have hcImpl : c' = 0 := (hubImpl c' (s - k') (by linear_combination (norm := module) hk')).1
    have h : β * s * t = 0 := by
      linear_combination -E + hcImpl - α * h1.1 + β * h1.2
    exact mul_ne_zero (mul_ne_zero hβ hs) ht0Impl h

private theorem vIdentity_60 {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W}
    (he : Function.Injective e) {v c : Fin 2 → ZMod p}
    (h : e v ∈ AddSubgroup.zmultiples (e c)) : ∃ k : ZMod p, v = k • c := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, he ?_⟩
  rw [← hk, Int.cast_smul_eq_zsmul, map_zsmul]

private theorem supportIdentity_3 {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} (hp : p.Prime) {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W} (he : InjectiveRangeCondition W p e)
    {T : AlgebraMapCarrier W} (hT : addOrderOf T = p) : ∃ a, a ≠ 0 ∧ T = e a := by
  have hpT : p • T = 0 := by
    rw [← hT]
    exact addOrderOf_nsmul_eq_zero T
  obtain ⟨a, ha⟩ := he.2 T hpT
  refine ⟨a, ?_, ha.symm⟩
  rintro rfl
  rw [← ha, map_zero, addOrderOf_zero] at hT
  exact hp.one_lt.ne hT

private theorem gIdentity_45 {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W} (he : Function.Injective e)
    {T : Fin 2 → AlgebraMapCarrier W} {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F}
    {a b g : Fin 2 → ZMod p} (hEqInProof_37 : T 0 = e a) (hEqInProof_35 : T 1 = e b) (i : Fin 2)
    (hi : pointsAlgebraicClosure W σ (T i) = e g)
    (permInProof_11 : ∀ i, ∃ j, pointsAlgebraicClosure W σ (T i) ∈ AddSubgroup.zmultiples (T j)) :
    ∃ k : ZMod p, g = k • a ∨ g = k • b := by
  obtain ⟨j, hj⟩ := permInProof_11 i
  rw [hi] at hj
  fin_cases j
  · rw [Fin.zero_eta, hEqInProof_37] at hj
    obtain ⟨k, hk⟩ := vIdentity_60 he hj
    exact ⟨k, Or.inl hk⟩
  · rw [Fin.mk_one, hEqInProof_35] at hj
    obtain ⟨k, hk⟩ := vIdentity_60 he hj
    exact ⟨k, Or.inr hk⟩

theorem primeVAdd : CorollariesCondition_339 := by
  intro hOneIdentity_13 htbImpl F _ _ W p T x y w hΔ hp memComplSingletonIff hd permInProof_11 hxy hj hwp
  have : Fact p.Prime := ⟨hp⟩
  by_cases hordImpl : -((p : ℤ) ^ 2 - 1) * vAdd w (jInv W) ≤ 12 * vAdd w (p : F)
  · exact Or.inl hordImpl
  right
  rintro ⟨hx, hy⟩
  obtain ⟨e, he, -⟩ := htbImpl F W p hΔ (by omega)
  have hS : finrank ℚ F * ({1, -1} : Finset (ZMod p)).card < p - 1 := by
    have h2 : ({1, -1} : Finset (ZMod p)).card ≤ 2 := Finset.card_le_two
    calc finrank ℚ F * ({1, -1} : Finset (ZMod p)).card ≤ finrank ℚ F * 2 :=
          Nat.mul_le_mul_left _ h2
      _ < p - 1 := by omega
  obtain ⟨σ, u, t, s, hu, htS, hs, hMapMulIdentity, hσ, hr⟩ :=
    hOneIdentity_13 F W p w e hΔ memComplSingletonIff hwp he (lt_of_not_ge hordImpl) {1, -1} hS
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htS
  obtain ⟨a, ha0, hEqInProof_37⟩ := supportIdentity_3 hp he (permInProof_11.1 0)
  obtain ⟨b, hb0Impl, hEqInProof_35⟩ := supportIdentity_3 hp he (permInProof_11.1 1)
  apply hr x y hx hy
  rw [hxy.1, hxy.2]
  by_cases hau : ∃ k : ZMod p, a = k • u
  · obtain ⟨k, rfl⟩ := hau
    have hk : k ≠ 0 := by
      rintro rfl
      exact ha0 (zero_smul _ u)
    rw [hEqInProof_37, primeOutEq e u hk]
    ring
  by_cases hbu : ∃ k : ZMod p, b = k • u
  · obtain ⟨k, rfl⟩ := hbu
    have hk : k ≠ 0 := by
      rintro rfl
      exact hb0Impl (zero_smul _ u)
    rw [hEqInProof_35, primeOutEq e u hk]
    ring
  exfalso
  have hab : ¬ ∃ k : ZMod p, b = k • a := by
    rintro ⟨k, hk⟩
    apply permInProof_11.2.1
    rw [hEqInProof_35, hEqInProof_37, hk, zModNatCastZmodSurjectiveEq]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _
  have hua := xIdentity_197 hu hau
  have hubImpl := xIdentity_197 hu hbu
  have hab' := xIdentity_197 ha0 hab
  have hInjectiveIdentity_4 : Function.Injective (pointsAlgebraicClosure W σ) :=
    WeierstrassCurve.Affine.Point.map_injective _
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    apply hu
    apply he.1
    apply hInjectiveIdentity_4
    rw [hMapMulIdentity, zero_mul, zero_smul, map_zero, map_zero]
  have hs0 : s ≠ 0 := by
    rcases hs with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨c, hc⟩ := hσ a
  obtain ⟨c', hc'⟩ := hσ b
  obtain ⟨β, α, hBEqMul⟩ := rangeIdentity_14 hu hua b
  have hlinImpl : s • b + c' • u = (β * (t * s)) • u + α • (s • a + c • u) := by
    apply he.1
    rw [← hc', hBEqMul, map_add, map_add, zModNatCastZmodSurjectiveEq, zModNatCastZmodSurjectiveEq, map_nsmul, map_nsmul, hMapMulIdentity,
      hc, ← zModNatCastZmodSurjectiveEq, ← zModNatCastZmodSurjectiveEq, ← map_add, smul_smul]
  exact oneNeZeroNegEqZero hua hubImpl hab' hBEqMul hlinImpl hs0 ht0Impl htS.1 htS.2
    (gIdentity_45 he.1 hEqInProof_37 hEqInProof_35 0 (hEqInProof_37 ▸ hc) (permInProof_11.2.2 σ))
    (gIdentity_45 he.1 hEqInProof_37 hEqInProof_35 1 (hEqInProof_35 ▸ hc') (permInProof_11.2.2 σ))

end Corollaries
