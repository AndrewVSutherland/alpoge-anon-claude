module
public import P.SzpiroConjecture.NewformLevels.ComputableMaxCondition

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

private lemma logLePow_115 {M : ℝ} (hM : 1 ≤ M) (n : ℕ) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (1 / ((n : ℝ) + 1) / 2) := by
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hValueNonneg : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have h := logLePow_14 hM hValueNonneg
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have heq : 16 * 2 ^ (δ / 2) / δ ^ 2 = 16 * 2 ^ (δ / 2) * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  rw [heq] at h
  have hMp : 0 ≤ M ^ (δ / 2) := by positivity
  have hn2 : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_nonneg hn2 hMp)]

theorem matrixHCoeff : CorollariesCondition_183 := by
  intro matrixInProof_8 lc C P hCoeffInProof_10 hCoeff hCoeffInProof_11 hCoeffInProof_14 hCoeffInProof_13 hCV argumentInProof_2 hCoeffInProof_15 hdescInProof_3 n W L M f G θ hW hG hθ
    Ω mvPowerSeriesPderiv r hr hG1Impl q hq hq0Impl
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hAddIdentity_8
  have hδ : 0 < δ := by positivity
  have hidx : (1 : ℝ) / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [hAddIdentity_8]
    push_cast
    field_simp
    ring
  obtain ⟨hΔ, hminImpl, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : PrimeCardZModCondition W a := hCoeffInProof_10 W hΔ hminImpl
  have hR : DivisorsCardCondition a := hCoeff W a hE
  obtain ⟨c, hc1, hcCImpl, hcP⟩ := hCoeffInProof_13 W L M f a hΔ hL hM hE hf
  obtain ⟨l, hlpImpl, hMDivisibility_2, hContDiffAtIdentity⟩ := argumentInProof_2 M hM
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
  have hdvd := nDvdNatAbs hq0Impl hm0 hr0 hLogIdentity_18 hq
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [hLogIdentity_18]; simp)
  have hEquivIdentity_2 : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0Impl) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have hPolynomialDvdG : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hValuePos_45 : 0 < |Ω| := abs_pos.mpr hValuePos_34
  have hSizeIdentity_3 : (q : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have injRingHom : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← hValueEqZero_15, ← hMultiplicityEqBy, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hProductIdentity : |Ω| ≠ 0 := hValuePos_45.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [hPolynomialDvdG, injRingHom]
      field_simp
    rw [heq]
    exact hEquivIdentity_2
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0Impl : (0 : ℝ) < M := by linarith
  have hmb : (m : ℝ) ≤ 3 * matrixInProof_8 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have addBound_7 : (t : ℝ) ≤ 3 * l := by exact_mod_cast htle
    have hclImpl : (c : ℝ) * l ≤ (matrixInProof_8 * log (2 * M)) * (lc * log (2 * M)) :=
      mul_le_mul hcCImpl hContDiffAtIdentity (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith)))
    have differentiableOnEqExp := logLePow_115 hM1 n
    rw [hMultiplicityEqBy]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left addBound_7 (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((matrixInProof_8 * log (2 * M)) * (lc * log (2 * M))) := by linarith
      _ = 3 * matrixInProof_8 * lc * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * matrixInProof_8 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
  have hBaseMembership : ‖G 1‖ ≤ C 0 (4 * n + 3) * (M : ℝ) ^ (θ + δ / 4) := by
    have := hCoeffInProof_15 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rwa [iteratedDeriv_zero, hidx] at this
  have hNle : (corollariesInProof_3 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hNM
  have hN1 : (1 : ℝ) ≤ corollariesInProof_3 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have hCorollariesEqBy : |Ω|⁻¹ ≤ P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    have submoduleSpanInProof_52 : (Ω : ℂ) ∈ L.lattice := (mvPowerSeriesPderiv Ω).mpr ⟨1, by simp⟩
    have h1 := (hdescInProof_3 (4 * n + 3) W hΔ hminImpl).2 L hL (Ω : ℂ) submoduleSpanInProof_52 (Complex.ofReal_ne_zero.mpr hValuePos_34)
    rw [Complex.norm_real, Real.norm_eq_abs, hidx] at h1
    have h2 : (M : ℝ) ^ (-(1 / 2 + δ / 4)) ≤ (corollariesInProof_3 W : ℝ) ^ (-(1 / 2 + δ / 4)) :=
      rpow_le_rpow_of_nonpos (by linarith) hNle (by linarith)
    have h3 := h2.trans h1
    have hMatrixDistinct : (M : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
      rw [← rpow_add hM0Impl]
      simp
    calc |Ω|⁻¹ = (M : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (-(1 / 2 + δ / 4)) * |Ω|⁻¹ := by
          rw [hMatrixDistinct, one_mul]
      _ ≤ (M : ℝ) ^ (1 / 2 + δ / 4) * (P (4 * n + 3) * |Ω|) * |Ω|⁻¹ := by gcongr
      _ = P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hValuePos_45.ne', mul_one, mul_comm]
  have hpowImpl : (M : ℝ) ^ (1 / 2 + θ + δ) =
      (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    rw [← rpow_add hM0Impl, ← rpow_add hM0Impl]
    congr 1
    ring
  have hLogIdentity_46 : (0 : ℝ) ≤ 3 * matrixInProof_8 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
    le_trans (Nat.cast_nonneg _) hmb
  unfold corollariesInProof_84
  push_cast
  calc (q : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := hSizeIdentity_3
    _ ≤ (3 * matrixInProof_8 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (C 0 (4 * n + 3) * (M : ℝ) ^ (θ + δ / 4)) *
          (P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul hmb hBaseMembership (norm_nonneg _) hLogIdentity_46) hCorollariesEqBy
          (inv_nonneg.mpr hValuePos_45.le)
        exact mul_nonneg hLogIdentity_46 (le_trans (norm_nonneg _) hBaseMembership)
    _ = 96 * matrixInProof_8 * lc * ((n : ℝ) + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3) *
          (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [hpowImpl]
        ring

end Corollaries
