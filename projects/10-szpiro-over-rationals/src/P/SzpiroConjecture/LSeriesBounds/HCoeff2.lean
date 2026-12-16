module
public import P.SzpiroConjecture.LSeriesBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma nDvdNatAbs {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (hvImpl : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr hk0Impl), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := hvImpl p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma logLePow_14 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma addPos_3 {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma lDivisibility_2 {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ corollariesInProof_3 W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold corollariesInProof_3 natAbsPrimeFactors
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

theorem hCoeffInProof_2 : CorollariesCondition_172 := by
  intro hCoeffInProof_10 hCoeff hCoeffInProof_11 hCoeffInProof_14 hCoeffInProof_13 hCV argumentInProof_2 hCoeffInProof_15 hdescInProof_3 δ hδ
  obtain ⟨C₁, hC₁⟩ := hCoeffInProof_13
  obtain ⟨C₂, hC₂⟩ := argumentInProof_2
  obtain ⟨C₃, hValuePos_31⟩ := hCoeffInProof_15 0 (δ / 4) (by positivity)
  obtain ⟨c₄, hc₄, hValueNonneg_45⟩ := hdescInProof_3 (δ / 4) (by positivity)
  refine ⟨3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2) * C₃ / c₄, ?_⟩
  intro W L M f G θ hW hG hθ Ω mvPowerSeriesPderiv r hr hG1Impl n hn hn0Impl
  obtain ⟨hΔ, hminImpl, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : PrimeCardZModCondition W a := hCoeffInProof_10 W hΔ hminImpl
  have hR : DivisorsCardCondition a := hCoeff W a hE
  obtain ⟨c, hc1, hcCImpl, hcP⟩ := hC₁ W L M f a hΔ hL hM hE hf
  obtain ⟨l, hlpImpl, hMDivisibility_2, hContDiffAtIdentity⟩ := hC₂ M hM
  have hNM : corollariesInProof_3 W ∣ M := hCoeffInProof_14 W M f a hΔ hE hf
  have integerInProof_29 : ¬ (l : ℤ) ∣ W.Δ := fun h => hMDivisibility_2 (dvd_trans (lDivisibility_2 hlpImpl hΔ h) hNM)
  obtain ⟨γ, hγ, aevalInProof_90⟩ := hCV W M l f a G hM hE hf hG hlpImpl hMDivisibility_2 integerInProof_29
  obtain ⟨htposImpl, htle⟩ := addPos_3 hlpImpl.two_le ((hCoeffInProof_11 W l hlpImpl).1 integerInProof_29)
  set t : ℤ := (l : ℤ) + 1 - cardZMod W l with ht
  have hmem := hcP γ hγ I
  rw [← aevalInProof_90] at hmem
  have hRealEqTrue : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (mvPowerSeriesPderiv _).mp hRealEqTrue
  have hValuePos_34 : Ω ≠ 0 := by
    rintro rfl
    apply hG1Impl
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hG1Impl
    rw [hr]
    simp
  have hValueEqZero_15 : (c : ℝ) * t * r = k := mul_right_cancel₀ hValuePos_34 (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg htposImpl.le]
  have hMultiplicityEqBy : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hLogIdentity_18 : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [hMultiplicityEqBy]
      exact hValueEqZero_15
    exact_mod_cast this
  have hdvd := nDvdNatAbs hn0Impl hm0 hr0 hLogIdentity_18 hn
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [hLogIdentity_18]; simp)
  have hnk : (n : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0Impl) hdvd
    have h2 : (n : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have hPolynomialDvdG : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hValuePos_45 : 0 < |Ω| := abs_pos.mpr hValuePos_34
  have appLeStep : (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have injRingHom : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← hValueEqZero_15, ← hMultiplicityEqBy, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hProductIdentity : |Ω| ≠ 0 := hValuePos_45.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [hPolynomialDvdG, injRingHom]
      field_simp
    rw [heq]
    exact hnk
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0Impl : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have hTransLeIdentity : 0 ≤ C₁ := by
    by_contra h
    rw [not_le] at h
    have : (c : ℝ) ≥ 1 := by exact_mod_cast hc1
    nlinarith
  have hValueNonneg_73 : 0 ≤ C₂ := by
    by_contra h
    rw [not_le] at h
    have : (l : ℝ) ≥ 2 := by exact_mod_cast hlpImpl.two_le
    nlinarith
  have hmb : (m : ℝ) ≤ 3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have addBound_7 : (t : ℝ) ≤ 3 * l := by exact_mod_cast htle
    have hclImpl : (c : ℝ) * l ≤ (C₁ * log (2 * M)) * (C₂ * log (2 * M)) :=
      mul_le_mul hcCImpl hContDiffAtIdentity (Nat.cast_nonneg _) (by positivity)
    have differentiableOnEqExp := logLePow_14 hM1 hδ
    rw [hMultiplicityEqBy]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left addBound_7 (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((C₁ * log (2 * M)) * (C₂ * log (2 * M))) := by linarith
      _ = 3 * C₁ * C₂ * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
  have hBaseMembership : ‖G 1‖ ≤ C₃ * (M : ℝ) ^ (θ + δ / 4) := by
    have := hValuePos_31 M f a G θ hM hf hE.2.1 hR hG hθ
    rwa [iteratedDeriv_zero] at this
  have inlInr : (0 : ℝ) < corollariesInProof_3 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hNM hM
  have hNle : (corollariesInProof_3 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hNM
  have hCorollariesEqBy : |Ω|⁻¹ ≤ (M : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
    have submoduleSpanInProof_52 : (Ω : ℂ) ∈ L.lattice := (mvPowerSeriesPderiv Ω).mpr ⟨1, by simp⟩
    have h1 := (hValueNonneg_45 W hΔ hminImpl).2 L hL (Ω : ℂ) submoduleSpanInProof_52 (Complex.ofReal_ne_zero.mpr hValuePos_34)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : (M : ℝ) ^ (-(1 / 2 + δ / 4)) ≤ (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + δ / 4)) :=
      rpow_le_rpow_of_nonpos inlInr hNle (by linarith)
    have h3 : c₄ * (M : ℝ) ^ (-(1 / 2 + δ / 4)) ≤ |Ω| :=
      le_trans (mul_le_mul_of_nonneg_left h2 hc₄.le) h1
    have h4 : 0 < c₄ * (M : ℝ) ^ (-(1 / 2 + δ / 4)) := by positivity
    calc |Ω|⁻¹ ≤ (c₄ * (M : ℝ) ^ (-(1 / 2 + δ / 4)))⁻¹ := inv_anti₀ h4 h3
      _ = (M : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
        rw [rpow_neg hM0Impl.le]
        field_simp
  have hpowImpl : (M : ℝ) ^ (1 / 2 + θ + δ) =
      (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    rw [← rpow_add hM0Impl, ← rpow_add hM0Impl]
    congr 1
    ring
  calc (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := appLeStep
    _ ≤ (3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (C₃ * (M : ℝ) ^ (θ + δ / 4)) * ((M : ℝ) ^ (1 / 2 + δ / 4) / c₄) := by
        apply mul_le_mul (mul_le_mul hmb hBaseMembership (norm_nonneg _) (le_trans (Nat.cast_nonneg _) hmb))
          hCorollariesEqBy (inv_nonneg.mpr hValuePos_45.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) hmb) (le_trans (norm_nonneg _) hBaseMembership)
    _ = 3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2) * C₃ / c₄ * (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [hpowImpl]
        ring

end Corollaries
