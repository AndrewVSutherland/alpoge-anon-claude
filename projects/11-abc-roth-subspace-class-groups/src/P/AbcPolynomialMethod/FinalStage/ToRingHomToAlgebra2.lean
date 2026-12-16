import P.AbcPolynomialMethod.FinalStage.NumberFieldIsGaloisCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.primeAlgebraicNumbers

open NumberField IsDedekindDomain

namespace IntValuationLiesOverMemUnderTheory_2

theorem powMemJ_2 {G : Type*} [Group G] {I J : Subgroup G} {γ : G} (hγ : γ ∈ I)
    (hI : I ≤ Subgroup.zpowers γ) (hJI : J ≤ I) {k : ℕ} (hk : Nat.card I = k * Nat.card J)
    (hJImpl : Nat.card J ≠ 0) : γ ^ k ∈ J := by
  have hcard : Nat.card (J.subgroupOf I) = Nat.card J :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hJI).toEquiv
  have hidx : (J.subgroupOf I).index = k := by
    have h := (J.subgroupOf I).card_mul_index
    rw [hcard, hk, mul_comm k] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hJImpl) h
  have hcomm : ∀ a b : I, a * b = b * a := by
    intro a b
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hI a.2)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hI b.2)
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← hm, ← hn, ← zpow_add, add_comm]
  have : (J.subgroupOf I).Normal := ⟨fun n hn g => by rwa [hcomm g n, mul_inv_cancel_right]⟩
  have h := Subgroup.pow_index_mem (J.subgroupOf I) (⟨γ, hγ⟩ : I)
  rw [hidx, Subgroup.mem_subgroupOf] at h
  simpa using h

variable {L : Type} [Field L] [NumberField L]

theorem asIdealIff_7 (w : SharpInequalityReduction.heightOneSpectrum_3 L) (g : L ≃ₐ[ℚ] L) :
    SharpInequalityReduction.ExplicitBoundsDimConditionCondition_2 w g ↔ g ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L) := by
  have hsmulImpl : ∀ x : 𝓞 L, algebraMap (𝓞 L) L (g • x) = g (algebraMap (𝓞 L) L x) := fun _ => rfl
  rw [Ideal.mem_inertia]
  constructor
  · intro h x
    rw [← w.valuation_lt_one_iff_mem (K := L)]
    change w.valuation L (algebraMap (𝓞 L) L (g • x - x)) < 1
    rw [map_sub, hsmulImpl]
    exact h _ (w.valuation_le_one x)
  · intro h y hy
    obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer y hy
    have hd : (d : 𝓞 L) ∉ w.asIdeal := d.2
    have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun hm =>
      hd (by simpa using w.asIdeal.sub_mem hm (h d))
    have hr : (g • n - n) * d - n * (g • (d : 𝓞 L) - d) ∈ w.asIdeal :=
      w.asIdeal.sub_mem (w.asIdeal.mul_mem_right _ (h n)) (w.asIdeal.mul_mem_left _ (h d))
    have hGEqAlgebraMap : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by
      rw [← map_mul, hnd]
    have heq : (g y - y) * (algebraMap (𝓞 L) L d * algebraMap (𝓞 L) L (g • (d : 𝓞 L))) =
        algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
      simp only [map_sub, map_mul, hsmulImpl]
      linear_combination (algebraMap (𝓞 L) L d) * hGEqAlgebraMap - g (algebraMap (𝓞 L) L d) * hnd
    have hvImpl := congrArg (w.valuation L) heq
    rw [map_mul, map_mul, (w.valuation_eq_one_iff_notMem).mpr hd,
      (w.valuation_eq_one_iff_notMem).mpr hgd, mul_one, mul_one] at hvImpl
    rw [hvImpl]
    exact (w.valuation_lt_one_iff_mem (K := L) _).mpr hr

theorem valuationIdentityEqAsIdeal {F : Type} [Field F] [NumberField F] (P : SharpInequalityReduction.heightOneSpectrum_3 F) {q : ℕ}
    (hq : q.Prime)
    (hqPImpl : (q : 𝓞 F) ∈ P.asIdeal) : SharpInequalityReduction.sInfMatrixGt P (q : F) = (P.asIdeal.ramificationIdx ℤ :
        ℤ) := by
  have hq0Impl : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hspanImpl : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hq0Impl).mpr (Nat.prime_iff_prime_int.mp hq)
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(q : ℤ)}, hspanImpl, by simpa using hq0Impl⟩
  have hunder : Ideal.span {(q : ℤ)} = P.asIdeal.under ℤ := by
    have hmax : (Ideal.span {(q : ℤ)}).IsMaximal := hspanImpl.isMaximal (by simpa using hq0Impl)
    refine hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simpa [Ideal.mem_under] using hqPImpl
  have : P.asIdeal.LiesOver v.asIdeal := ⟨hunder⟩
  have h := HeightOneSpectrum.intValuation_liesOver v P (q : ℤ)
  rw [v.intValuation_singleton hq0Impl rfl, Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot] at h
  have hcast : (q : F) = algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) q) := by simp
  rw [SharpInequalityReduction.sInfMatrixGt, hcast, P.valuation_of_algebraMap, ← h, ← WithZero.exp_nsmul]
  simp

end IntValuationLiesOverMemUnderTheory_2

open IntValuationLiesOverMemUnderTheory_2 in
theorem toRingHomToAlgebra_2 : SharpInequalityReduction.NumberFieldIsGaloisCondition_7 := by
  intro L F _ _ _ _ _ σ w P q γ hw hγ hP y
  let _ : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F L :=
    IsScalarTower.of_algebraMap_eq (fun x => by simp [RingHom.algebraMap_toAlgebra])
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  have : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ F L
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  set W := w.asIdeal
  have hPW : P.asIdeal = W.under (𝓞 F) := by
    ext x
    rw [Ideal.mem_under, ← P.valuation_lt_one_iff_mem (K := F), hP,
      ← w.valuation_lt_one_iff_mem (K := L)]
    rfl
  have hqPImpl : (q : 𝓞 F) ∈ P.asIdeal := by
    rw [hPW, Ideal.mem_under, map_natCast]
    exact hw.2
  have hordImpl : (SharpInequalityReduction.sInfMatrixGt P (q : F)).toNat = (W.under (𝓞 F)).ramificationIdx ℤ := by
    rw [valuationIdentityEqAsIdeal P hw.1 hqPImpl, hPW, Int.toNat_natCast]
  have hI : Nat.card (W.inertia (L ≃ₐ[ℚ] L)) = W.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (W.under ℤ) W,
      Ideal.ramificationIdxIn_eq_ramificationIdx _ W (L ≃ₐ[ℚ] L)]
  have hJImpl : Nat.card (W.inertia (L ≃ₐ[F] L)) = W.ramificationIdx (𝓞 F) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (W.under (𝓞 F)) W,
      Ideal.ramificationIdxIn_eq_ramificationIdx _ W (L ≃ₐ[F] L)]
  have htower : W.ramificationIdx ℤ =
      (W.under (𝓞 F)).ramificationIdx ℤ * W.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower (W.under (𝓞 F)) W
  let φ : (L ≃ₐ[F] L) →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictScalarsHom ℚ
  have hφ : ∀ h x, φ h x = h x := fun _ _ => rfl
  have hInjectiveEqHahnSeries : Function.Injective φ := fun a b hab => AlgEquiv.ext fun x => by
    rw [← hφ, hab, hφ]
  have hJI : (W.inertia (L ≃ₐ[F] L)).map φ ≤ W.inertia (L ≃ₐ[ℚ] L) := by
    rintro _ ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_inertia] at hh
    rw [Ideal.mem_inertia]
    exact hh
  have hCardEqRamificationIdx : Nat.card ((W.inertia (L ≃ₐ[F] L)).map φ) = W.ramificationIdx (𝓞 F) := by
    rw [← hJImpl]
    exact Subgroup.card_map_of_injective hInjectiveEqHahnSeries
  have hmem := powMemJ_2 ((asIdealIff_7 w γ).mp hγ.1)
    (fun h hh => hγ.2 h ((asIdealIff_7 w h).mpr hh)) hJI
    (k := (W.under (𝓞 F)).ramificationIdx ℤ) (by rw [hI, hCardEqRamificationIdx, htower]) Nat.card_pos.ne'
  obtain ⟨h, -, hh⟩ := Subgroup.mem_map.mp hmem
  rw [hordImpl, ← hh, hφ]
  exact h.commutes y

end ExplicitBounds.NumberFieldAbc.primeAlgebraicNumbers
