module

public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition4

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WithZero
open scoped Classical

section inertiaInProof_2

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)}

private lemma withZeroBound_3 {x : L} (hx : w.valuation L x < 1) :
    w.valuation L x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  · have h := exp_log ((w.valuation L).ne_zero_iff.mpr h0)
    rw [← h, ← exp_zero, exp_lt_exp] at hx
    rw [← h, exp_le_exp]
    omega

private lemma valuationEqExp_11 {ϖ : L} (h : vAdd w ϖ = 1) :
    w.valuation L ϖ = exp (-1) := by
  have h0 : w.valuation L ϖ ≠ 0 := by
    intro h'
    simp [vAdd, h'] at h
  rw [← exp_log h0]
  unfold vAdd at h
  congr 1
  omega

private lemma expStrictBound_19 : (0 : ℤᵐ⁰) < exp (-1) ∧ exp (-1 : ℤ) < 1 := by
  refine ⟨zero_lt_iff.mpr (exp_ne_zero), ?_⟩
  rw [← exp_zero, exp_lt_exp]
  norm_num

private lemma valuationCondition_32 {σ : L ≃ₐ[F] L} (hσ : σ ∈ w.asIdeal.inertia Gal(L/F)) :
    ValuationCondition_9 w σ := by
  have key : ∀ a : 𝓞 L, w.valuation L (σ (a : L) - a) < 1 := by
    intro a
    have h := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w (σ • a - a)).mpr (hσ a)
    convert h using 2
    rfl
  intro x hx
  obtain ⟨n, s, hns⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x hx
  set S : L := algebraMap (𝓞 L) L s with hSdef
  set N : L := algebraMap (𝓞 L) L n with hXIdentity_2
  have hS : w.valuation L S = 1 := by
    rw [hSdef, HeightOneSpectrum.valuation_of_algebraMap]
    exact (w.intValuation_eq_one_iff_mem_primeCompl s).mpr s.prop
  have hValuationEqKey : w.valuation L (σ S - S) < 1 := key s
  have ballInProof_13 : w.valuation L (σ S) = 1 := by
    have e : σ S = S + (σ S - S) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hS]; exact hValuationEqKey), hS]
  have hN : w.valuation L N ≤ 1 := w.valuation_le_one n
  have e1 : σ x * σ S = σ N := by rw [← map_mul, hns]
  have e2 : (σ x - x) * (S * σ S) = (σ N - N) * S - N * (σ S - S) := by
    linear_combination S * e1 - σ S * hns
  have h3 : w.valuation L ((σ N - N) * S - N * (σ S - S)) < 1 := by
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, hS, mul_one]
      exact key n
    · rw [map_mul]
      calc w.valuation L N * w.valuation L (σ S - S) ≤ 1 * w.valuation L (σ S - S) :=
            by gcongr
        _ < 1 := by rw [one_mul]; exact hValuationEqKey
  rw [← e2, map_mul, map_mul, hS, ballInProof_13, mul_one, mul_one] at h3
  exact h3

private lemma valuationLeOne_64 {σ : L ≃ₐ[F] L} (hσ : ValuationCondition_9 w σ) {x : L}
    (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have e : σ x = x + (σ x - x) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hx (hσ x hx).le)

private lemma valuationLtOne_184 {σ : L ≃ₐ[F] L} (hσ : ValuationCondition_9 w σ) {x : L}
    (hx : w.valuation L x < 1) : w.valuation L (σ x) < 1 := by
  have e : σ x = x + (σ x - x) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt hx (hσ x hx.le))

private lemma valuationCondition_81 {σ : L ≃ₐ[F] L} (hσ : σ ∈ w.asIdeal.inertia Gal(L/F)) :
    ValuationCondition_9 w σ.symm :=
  valuationCondition_32 (inv_mem hσ)

private lemma valuationEqExp_10 {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ w.asIdeal.inertia Gal(L/F)) {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1)) :
    w.valuation L (σ ϖ) = exp (-1) := by
  have hI := valuationCondition_32 hσ
  have hI' := valuationCondition_81 hσ
  have hq := expStrictBound_19
  have h1 : w.valuation L (σ ϖ) ≤ exp (-1) :=
    withZeroBound_3 (valuationLtOne_184 hI (by rw [hϖ]; exact hq.2))
  refine le_antisymm h1 (not_lt.mp fun h2 => ?_)
  have hValueNeZero_16 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact exp_ne_zero hϖ.symm
  have hc : w.valuation L (σ ϖ / ϖ) < 1 := by
    rw [map_div₀, hϖ, div_lt_one₀ hq.1]
    exact h2
  have h4 := valuationLtOne_184 hI' hc
  rw [map_div₀, AlgEquiv.symm_apply_apply, map_div₀] at h4
  have h5 : σ.symm ϖ ≠ 0 := by
    intro h0
    exact hValueNeZero_16 (by simpa using congrArg σ h0)
  rw [div_lt_one₀ (zero_lt_iff.mpr ((w.valuation L).ne_zero_iff.mpr h5)), hϖ] at h4
  have h6Impl : w.valuation L (σ.symm ϖ) ≤ exp (-1) :=
    withZeroBound_3 (valuationLtOne_184 hI' (by rw [hϖ]; exact hq.2))
  exact absurd (h4.trans_le h6Impl) (lt_irrefl _)

private lemma valuationLeExp {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ w.asIdeal.inertia Gal(L/F)) {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1)) (k : ℕ)
    {x : L} (hx : w.valuation L x ≤ exp (-1) ^ k) : w.valuation L (σ x) ≤ exp (-1) ^ k := by
  have hq := expStrictBound_19
  have hValueNeZero_16 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact exp_ne_zero hϖ.symm
  have hu : w.valuation L (x / ϖ ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, hϖ, div_le_one₀ (pow_pos hq.1 k)]
    exact hx
  have e : x = x / ϖ ^ k * ϖ ^ k := by field_simp
  rw [e, map_mul, map_pow, map_mul, map_pow, valuationEqExp_10 hσ hϖ]
  calc w.valuation L (σ (x / ϖ ^ k)) * exp (-1) ^ k ≤ 1 * exp (-1) ^ k :=
        by gcongr; exact valuationLeOne_64 (valuationCondition_32 hσ) hu
    _ = exp (-1) ^ k := one_mul _


private lemma oneIdentity_347 {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ w.asIdeal.inertia Gal(L/F)) {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1))
    (hc : w.valuation L (σ ϖ - ϖ) < exp (-1)) {m : ℕ} (hm : σ ^ m = 1)
    (hm1 : w.valuation L (m : L) = 1) : σ = 1 := by
  have hq := expStrictBound_19
  have hI := valuationCondition_32 hσ
  have hValueNeZero_16 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact exp_ne_zero hϖ.symm
  have hc1 : w.valuation L (σ ϖ / ϖ - 1) < 1 := by
    have e : σ ϖ / ϖ - 1 = (σ ϖ - ϖ) / ϖ := by field_simp
    rw [e, map_div₀, hϖ, div_lt_one₀ hq.1]
    exact hc
  have hcle : w.valuation L (σ ϖ / ϖ) ≤ 1 := by
    have e : σ ϖ / ϖ = 1 + (σ ϖ / ϖ - 1) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (by simp) hc1.le)
  have hCardEqPowNonneg : ∀ k : ℕ, w.valuation L ((σ ϖ / ϖ) ^ k - 1) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (σ ϖ / ϖ) ^ (k + 1) - 1 = σ ϖ / ϖ * ((σ ϖ / ϖ) ^ k - 1) + (σ ϖ / ϖ - 1) := by ring
      rw [e]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hc1)
      rw [map_mul]
      calc w.valuation L (σ ϖ / ϖ) * w.valuation L ((σ ϖ / ϖ) ^ k - 1)
          ≤ 1 * w.valuation L ((σ ϖ / ϖ) ^ k - 1) := by gcongr
        _ < 1 := by rw [one_mul]; exact ih
  have step1Impl : ∀ (n : ℕ) (z : L), w.valuation L z ≤ exp (-1) ^ n →
      w.valuation L (σ z - z) ≤ exp (-1) ^ (n + 1) := by
    intro n z hz
    have hu : w.valuation L (z / ϖ ^ n) ≤ 1 := by
      rw [map_div₀, map_pow, hϖ, div_le_one₀ (pow_pos hq.1 n)]
      exact hz
    have hMapMulIdentity : w.valuation L (σ (z / ϖ ^ n) - z / ϖ ^ n) ≤ exp (-1) :=
      withZeroBound_3 (hI _ hu)
    have e : σ z - z = ϖ ^ n * ((σ ϖ / ϖ) ^ n * (σ (z / ϖ ^ n) - z / ϖ ^ n) +
        ((σ ϖ / ϖ) ^ n - 1) * (z / ϖ ^ n)) := by
      have e1 : σ z = (σ ϖ) ^ n * σ (z / ϖ ^ n) := by
        rw [← map_pow, ← map_mul]
        congr 1
        field_simp
      rw [e1, div_pow]
      generalize σ (z / ϖ ^ n) = u
      field_simp
      ring
    rw [e, map_mul, map_pow, hϖ, pow_succ]
    gcongr
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      calc w.valuation L (σ ϖ / ϖ) ^ n * w.valuation L (σ (z / ϖ ^ n) - z / ϖ ^ n)
          ≤ 1 * exp (-1) := by
            gcongr
            exact pow_le_one₀ zero_le hcle
        _ = exp (-1) := one_mul _
    · rw [map_mul]
      calc w.valuation L ((σ ϖ / ϖ) ^ n - 1) * w.valuation L (z / ϖ ^ n) ≤ exp (-1) * 1 := by
            gcongr
            exact withZeroBound_3 (hCardEqPowNonneg n)
        _ = exp (-1) := mul_one _
  have step2Impl : ∀ (n : ℕ) (z : L), w.valuation L z ≤ exp (-1) ^ n →
      ∀ j : ℕ, w.valuation L ((σ ^ j) z - z) ≤ exp (-1) ^ (n + 1) := by
    intro n z hz j
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (σ ^ (j + 1)) z - z = σ ((σ ^ j) z - z) + (σ z - z) := by
        rw [pow_succ', AlgEquiv.mul_apply, map_sub]
        ring
      rw [e]
      exact (Valuation.map_add _ _ _).trans
        (max_le (valuationLeExp hσ hϖ _ ih) (step1Impl n z hz))
  have step3 : ∀ n : ℕ, (∀ y : L, w.valuation L y ≤ 1 →
      w.valuation L (σ y - y) ≤ exp (-1) ^ n) →
      ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (σ y - y) ≤ exp (-1) ^ (n + 1) := by
    intro n hn y hy
    have hD := hn y hy
    have hj : ∀ j : ℕ, w.valuation L ((σ ^ j) y - y - j * (σ y - y)) ≤ exp (-1) ^ (n + 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have e : (σ ^ (j + 1)) y - y - ((j + 1 : ℕ) : L) * (σ y - y) =
            ((σ ^ j) (σ y - y) - (σ y - y)) + ((σ ^ j) y - y - j * (σ y - y)) := by
          rw [pow_succ, AlgEquiv.mul_apply, map_sub]
          push_cast
          ring
        rw [e]
        exact (Valuation.map_add _ _ _).trans (max_le (step2Impl n _ hD j) ih)
    have h := hj m
    rw [hm, AlgEquiv.one_apply, sub_self, zero_sub, Valuation.map_neg, map_mul, hm1,
      one_mul] at h
    exact h
  have hallImpl : ∀ n : ℕ, ∀ y : L, w.valuation L y ≤ 1 →
      w.valuation L (σ y - y) ≤ exp (-1) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [zero_add, pow_one]
      exact withZeroBound_3 (hI y hy)
    | succ n ih => exact step3 (n + 1) ih
  have hfix : ∀ y : L, w.valuation L y ≤ 1 → σ y = y := by
    intro y hy
    by_contra hNeInProof
    have h0 : w.valuation L (σ y - y) ≠ 0 :=
      (w.valuation L).ne_zero_iff.mpr (sub_ne_zero.mpr hNeInProof)
    set k := log (w.valuation L (σ y - y))
    have h1 := hallImpl k.natAbs y hy
    rw [← exp_log h0, ← exp_nsmul, exp_le_exp] at h1
    simp only [smul_neg, nsmul_eq_mul, mul_one] at h1
    omega
  ext y
  rw [AlgEquiv.one_apply]
  by_cases hy : w.valuation L y ≤ 1
  · exact hfix y hy
  · have hy' : w.valuation L y⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (not_le.mp hy).le
    have h := hfix y⁻¹ hy'
    rw [map_inv₀] at h
    exact inv_inj.mp h

private lemma valuationLeOne_3 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

private lemma valuationEqOne_154 {σ : L ≃ₐ[F] L} (hσ : σ ∈ w.asIdeal.inertia Gal(L/F))
    {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1)) : w.valuation L (σ ϖ / ϖ) = 1 := by
  rw [map_div₀, valuationEqExp_10 hσ hϖ, hϖ, div_self exp_ne_zero]

private noncomputable def valuationValuationSubring_2 {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1))
    (σ : w.asIdeal.inertia Gal(L/F)) : (w.valuation L).valuationSubring :=
  ⟨(σ : L ≃ₐ[F] L) ϖ / ϖ, (valuationEqOne_154 σ.2 hϖ).le⟩

private noncomputable def asIdealInertia {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1)) :
    w.asIdeal.inertia Gal(L/F) →*
      (IsLocalRing.ResidueField (w.valuation L).valuationSubring)ˣ where
  toFun σ := Units.mk0 (IsLocalRing.residue _ (valuationValuationSubring_2 hϖ σ)) (by
    rw [ne_eq, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    exact (valuationEqOne_154 σ.2 hϖ).not_lt)
  map_one' := by
    have hValueNeZero_16 : ϖ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hϖ
      exact exp_ne_zero hϖ.symm
    ext
    rw [Units.val_mk0, Units.val_one, ← map_one (IsLocalRing.residue _)]
    congr 1
    ext
    simp [valuationValuationSubring_2, div_self hValueNeZero_16]
  map_mul' σ τ := by
    have hValueNeZero_16 : ϖ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hϖ
      exact exp_ne_zero hϖ.symm
    ext
    rw [Units.val_mk0, Units.val_mul, Units.val_mk0, Units.val_mk0, ← map_mul, ← sub_eq_zero,
      ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    have valuationInProof_98 : (σ : L ≃ₐ[F] L) ϖ ≠ 0 := by
      intro h0
      exact hValueNeZero_16 ((σ : L ≃ₐ[F] L).injective (by rw [h0, map_zero]))
    have e : ((valuationValuationSubring_2 hϖ (σ * τ) - valuationValuationSubring_2 hϖ σ * valuationValuationSubring_2 hϖ τ :
        (w.valuation L).valuationSubring) : L) =
        (σ : L ≃ₐ[F] L) ϖ / ϖ * ((σ : L ≃ₐ[F] L) ((τ : L ≃ₐ[F] L) ϖ / ϖ) -
          (τ : L ≃ₐ[F] L) ϖ / ϖ) := by
      simp only [valuationValuationSubring_2, Subgroup.coe_mul, AlgEquiv.mul_apply, map_div₀]
      push_cast
      field_simp
    rw [e, map_mul, valuationEqOne_154 σ.2 hϖ, one_mul]
    exact valuationCondition_32 σ.2 _ (valuationEqOne_154 τ.2 hϖ).le

private lemma isLocalRingIdentity_5 {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1))
    (σ : w.asIdeal.inertia Gal(L/F)) :
    ((asIdealInertia hϖ σ : (IsLocalRing.ResidueField (w.valuation L).valuationSubring)ˣ) :
      IsLocalRing.ResidueField (w.valuation L).valuationSubring) =
      IsLocalRing.residue _ (valuationValuationSubring_2 hϖ σ) :=
  rfl

end inertiaInProof_2

theorem mapZeroExpNeZero : NumberFieldIsGaloisCondition_46 := by
  intro F L _ _ _ _ _ _ v w d t ϖ hIsLocalRingEqBy hd0Impl hDistBound_9 ht hdt hcop hϖ
  have hValuationEqWithZero_2 := valuationEqExp_11 hϖ
  have hValueNeZero_16 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hValuationEqWithZero_2
    exact exp_ne_zero hValuationEqWithZero_2.symm
  have hordImpl : vAdd w (algebraMap F L t) =
      (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * vAdd v t := by
    unfold vAdd
    rw [← HeightOneSpectrum.valuation_liesOver L v w t, WithZero.log_pow]
    simp
  have hde : d ∣ v.asIdeal.ramificationIdx' w.asIdeal := by
    have h1 : (d : ℤ) ∣ (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * vAdd v t := hordImpl ▸ hdt
    exact Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_right h1)
  have hcard : Nat.card (w.asIdeal.inertia Gal(L/F)) = v.asIdeal.ramificationIdx' w.asIdeal := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(L/F),
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
  have hkerImpl : Nat.Coprime (Nat.card (asIdealInertia (F := F) hValuationEqWithZero_2).ker) d := by
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hPowNePowNeZero hHasDerivAtIdentity
    have : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' ℓ hPowNePowNeZero
    have hAlgebraMapIdentity_14 : asIdealInertia hValuationEqWithZero_2 x.1 = 1 := x.2
    have hσ : ((x.1 : w.asIdeal.inertia Gal(L/F)) : L ≃ₐ[F] L) ∈ w.asIdeal.inertia Gal(L/F) :=
      x.1.2
    have hc : w.valuation L (((x.1 : w.asIdeal.inertia Gal(L/F)) : L ≃ₐ[F] L) ϖ - ϖ) <
        exp (-1) := by
      have h := congrArg (fun u : (IsLocalRing.ResidueField
        (w.valuation L).valuationSubring)ˣ => Units.val u) hAlgebraMapIdentity_14
      simp only [isLocalRingIdentity_5, Units.val_one] at h
      rw [← map_one (IsLocalRing.residue _), ← sub_eq_zero, ← map_sub,
        IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at h
      have e : ((valuationValuationSubring_2 hValuationEqWithZero_2 x.1 - 1 : (w.valuation L).valuationSubring) : L) =
          (((x.1 : w.asIdeal.inertia Gal(L/F)) : L ≃ₐ[F] L) ϖ - ϖ) / ϖ := by
        simp only [valuationValuationSubring_2]
        push_cast
        field_simp
      rw [e, map_div₀, hValuationEqWithZero_2, div_lt_one₀ expStrictBound_19.1] at h
      exact h
    have hm : ((x.1 : w.asIdeal.inertia Gal(L/F)) : L ≃ₐ[F] L) ^ ℓ = 1 := by
      have h := pow_orderOf_eq_one x
      rw [hx] at h
      have h' := congrArg (fun y : (asIdealInertia (F := F) hValuationEqWithZero_2).ker =>
        ((y.1 : w.asIdeal.inertia Gal(L/F)) : L ≃ₐ[F] L)) h
      simpa using h'
    have hm1 : w.valuation L (ℓ : L) = 1 := by
      obtain ⟨r, hr⟩ := hHasDerivAtIdentity
      have h := hDistBound_9
      rw [hr, Nat.cast_mul, map_mul] at h
      refine le_antisymm (valuationLeOne_3 ℓ) ?_
      calc (1 : ℤᵐ⁰) = w.valuation L (ℓ : L) * w.valuation L (r : L) := h.symm
        _ ≤ w.valuation L (ℓ : L) * 1 := by gcongr; exact valuationLeOne_3 r
        _ = w.valuation L (ℓ : L) := mul_one _
    have h1 := oneIdentity_347 hσ hValuationEqWithZero_2 hc hm hm1
    have hx1 : x = 1 := Subtype.ext (Subtype.ext h1)
    rw [hx1, orderOf_one] at hx
    exact hℓ.one_lt.ne hx
  have hdr : d ∣ Nat.card (asIdealInertia (F := F) hValuationEqWithZero_2).range := by
    have h1 := Subgroup.card_mul_index (asIdealInertia (F := F) hValuationEqWithZero_2).ker
    rw [Subgroup.index_ker, hcard] at h1
    exact hkerImpl.symm.dvd_of_dvd_mul_left (h1 ▸ hde)
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (asIdealInertia (F := F) hValuationEqWithZero_2).range)
  have hg0 : orderOf g ≠ 0 := by
    rw [hg]
    exact Nat.card_pos.ne'
  have hgd : orderOf (g ^ (orderOf g / d)) = d := orderOf_pow_orderOf_div hg0 (hg ▸ hdr)
  obtain ⟨τ, hτ⟩ := (g ^ (orderOf g / d)).2
  have hθ : orderOf (asIdealInertia (F := F) hValuationEqWithZero_2 τ) = d := by
    rw [hτ, Subgroup.orderOf_coe]
    exact hgd
  have hres : ∀ i : ℕ, (asIdealInertia (F := F) hValuationEqWithZero_2 τ) ^ i = 1 ↔
      w.valuation L ((((τ : w.asIdeal.inertia Gal(L/F)) : L ≃ₐ[F] L) ϖ / ϖ) ^ i - 1) < 1 := by
    intro i
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, isLocalRingIdentity_5, ← map_pow,
      ← map_one (IsLocalRing.residue _), ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    simp [valuationValuationSubring_2]
  refine ⟨(τ : L ≃ₐ[F] L), (τ : L ≃ₐ[F] L) ϖ / ϖ, valuationCondition_32 τ.2,
    (hres d).mp (hθ ▸ pow_orderOf_eq_one _), ?_, ?_⟩
  · intro i hi0Impl hidImpl
    have hNeInProof : (asIdealInertia (F := F) hValuationEqWithZero_2 τ) ^ i ≠ 1 :=
      pow_ne_one_of_lt_orderOf hi0Impl.ne' (hθ ▸ hidImpl)
    rw [Ne, hres] at hNeInProof
    refine le_antisymm ?_ (not_lt.mp hNeInProof)
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ (by simp))
    rw [map_pow, valuationEqOne_154 τ.2 hValuationEqWithZero_2, one_pow]
  · have e : (τ : L ≃ₐ[F] L) ϖ - (τ : L ≃ₐ[F] L) ϖ / ϖ * ϖ = 0 := by
      rw [div_mul_cancel₀ _ hValueNeZero_16, sub_self]
    rw [e, map_zero]
    exact zero_lt_iff.mpr ((w.valuation L).ne_zero_iff.mpr hValueNeZero_16)


end Corollaries
