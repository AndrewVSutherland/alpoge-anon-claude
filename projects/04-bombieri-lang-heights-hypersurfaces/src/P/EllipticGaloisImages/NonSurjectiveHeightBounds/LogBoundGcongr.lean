module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.CorollariesCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open AbcStatement IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma vAddIffValuation_4 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    vAdd v x < 0 ↔ 1 < v.valuation F x := by
  by_cases hx : v.valuation F x = 0
  · simp [vAdd, hx]
  · rw [vAdd, neg_lt_zero, WithZero.lt_log_iff_exp_lt hx, WithZero.exp_zero]

private lemma vAddNonneg_4 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ vAdd v (6 : F) := by
  have h : v.valuation F (6 : F) ≤ 1 := by
    exact_mod_cast v.valuation_le_one (K := F) (6 : 𝓞 F)
  rw [vAdd, neg_nonneg]
  by_cases h0 : v.valuation F (6 : F) = 0
  · simp [h0]
  · rwa [WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

private lemma natAbsBound_2 {p : ℕ} (hp : p.Prime) {o r s : ℤ} (hs : 0 ≤ s)
    (h₀ : 0 ≤ o → r ≤ 12 * (p - 1) * s)
    (h₁ : o < 0 → r ≤ (p - 1) * o ∨ p * r = -(p - 1) * o) :
    (p + 1) * (if o < 0 then 1 else 0) ≤ 2 * max (-o) 0 - r + 12 * (p - 1) * s := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have h12 : 0 ≤ 12 * ((p : ℤ) - 1) * s := mul_nonneg (by linarith) hs
  split_ifs with ho
  · rw [max_eq_left (by omega)]
    rcases h₁ ho with h | h
    · nlinarith
    · have hcop : IsCoprime (p : ℤ) (p - 1) := ⟨1, -1, by ring⟩
      obtain ⟨m, hm⟩ : (p : ℤ) ∣ -o := hcop.dvd_of_dvd_mul_left ⟨r, by linarith⟩
      have hr : r = (p - 1) * m := by
        refine mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) ?_
        rw [h, neg_mul, ← mul_neg, hm]
        ring
      have hm1 : 1 ≤ m := by nlinarith
      rw [hm, hr]
      nlinarith
  · rw [max_eq_right (by omega)]
    linarith [h₀ (by omega)]
private lemma logBound_465 (hsum : NumberFieldHeightOneSpectrum_6) {B : ℝ} {p : ℕ} {j ρ : F}
    (hp : p.Prime) (hρ : ρ ≠ 0) (hordImpl : ∀ w, VAddCondition_3 p j ρ w)
    (hembImpl : ∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) :
    heightOneSpectrumValuation_3 j ≤ 2 / (p + 1) * ht j + (|log B| + 12 + 12 * log 6) := by
  obtain ⟨hFEqMvPolynomial, -, algOfSize_108⟩ := hsum F j
  obtain ⟨hPadicInt, hPlaceEqLog, -⟩ := hsum F ρ
  obtain ⟨hPowEqMono_4, hWithZero, -⟩ := hsum F 6
  have hWithZero := hWithZero (by norm_num)
  have hPlaceEqLog := hPlaceEqLog hρ
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hL : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  set S := ((hFEqMvPolynomial.union hPadicInt).union hPowEqMono_4).toFinset
  have hS : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ,
      (∀ v, f v ≠ 0 → vAdd v j ≠ 0 ∨ vAdd v ρ ≠ 0 ∨ vAdd v (6 : F) ≠ 0) →
      ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v hvImpl => by
      simp only [S, Set.Finite.coe_toFinset, Set.mem_union, Function.mem_support]
      rcases hf v hvImpl with h | h | h <;> tauto
  have hValuationIdentity_48 : ∑ᶠ (v) (_ : 1 < v.valuation F j), L v =
      ∑ v ∈ S, if vAdd v j < 0 then L v else 0 := by
    simp_rw [finsum_eq_if, ← vAddIffValuation_4]
    refine hS _ fun v hvImpl => Or.inl ?_
    split_ifs at hvImpl with h
    · exact h.ne
    · exact absurd rfl hvImpl
  have hMaxIdentity_23 : ∑ᶠ v, max (-(vAdd v j : ℝ)) 0 * L v = ∑ v ∈ S, max (-(vAdd v j : ℝ)) 0 * L v :=
    hS _ fun v hvImpl => Or.inl fun h => hvImpl (by simp [h])
  have hVAddIdentity_4 : ∑ᶠ v, (vAdd v ρ : ℝ) * L v = ∑ v ∈ S, (vAdd v ρ : ℝ) * L v :=
    hS _ fun v hvImpl => Or.inr (Or.inl fun h => hvImpl (by simp [h]))
  have hVAddIdentity_5 : ∑ᶠ v, (vAdd v (6 : F) : ℝ) * L v = ∑ v ∈ S, (vAdd v (6 : F) : ℝ) * L v :=
    hS _ fun v hvImpl => Or.inr (Or.inr fun h => hvImpl (by simp [h]))
  have hptImpl : ∀ v, ((p : ℝ) + 1) * (if vAdd v j < 0 then L v else 0) ≤
      2 * (max (-(vAdd v j : ℝ)) 0 * L v) - (vAdd v ρ : ℝ) * L v +
        12 * (p - 1) * ((vAdd v (6 : F) : ℝ) * L v) := by
    intro v
    have hz := Int.cast_le (R := ℝ).2 (natAbsBound_2 hp (vAddNonneg_4 v) (hordImpl v).1 (hordImpl v).2)
    push_cast at hz
    have := mul_le_mul_of_nonneg_right hz (hL v)
    split_ifs at this ⊢ <;> linarith
  have key := Finset.sum_le_sum fun v (_ : v ∈ S) => hptImpl v
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← hValuationIdentity_48, ← hMaxIdentity_23, ← hVAddIdentity_4, ← hVAddIdentity_5, hWithZero, hPlaceEqLog] at key
  set d : ℝ := (finrank ℚ F : ℝ) with hSubEqD
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have hcard : ∀ c : ℝ, ∑ _σ : F →+* ℂ, c = d * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  have h6Impl : ∑ σ : F →+* ℂ, log ‖σ 6‖ = d * log 6 := by
    rw [← hcard]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_ofNat]
    norm_num
  have hσ : ∀ σ : F →+* ℂ, -log ‖σ ρ‖ ≤ log B + 12 * log p + log (max 1 ‖σ j‖) := by
    intro σ
    have hn : 0 < ‖σ ρ‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hρ)
    have hM : 0 < max 1 ‖σ j‖ := lt_max_of_lt_left one_pos
    have hpp : (0 : ℝ) < (p : ℝ) ^ 12 := pow_pos (Nat.cast_pos.2 hp.pos) 12
    have hX : 0 < (p : ℝ) ^ 12 * (max 1 ‖σ j‖ * ‖σ ρ‖) := mul_pos hpp (mul_pos hM hn)
    have h1 : 1 ≤ B * ((p : ℝ) ^ 12 * (max 1 ‖σ j‖ * ‖σ ρ‖)) := by
      simpa only [mul_assoc] using hembImpl σ
    have hB : 0 < B := (pos_iff_pos_of_mul_pos (one_pos.trans_le h1)).2 hX
    have differentiableOnEqExp := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul hB.ne' hX.ne', Real.log_mul hpp.ne' (mul_pos hM hn).ne',
      Real.log_mul hM.ne' hn.ne', Real.log_pow] at differentiableOnEqExp
    push_cast at differentiableOnEqExp
    linarith
  have boundedDegree_142 : -∑ σ : F →+* ℂ, log ‖σ ρ‖ ≤
      d * (log B + 12 * log p) + ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) := by
    rw [← Finset.sum_neg_distrib, ← hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => by linarith [hσ σ]
  have hWeierstrassCurveEqW : 0 ≤ ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) :=
    Finset.sum_nonneg fun σ _ => Real.log_nonneg (le_max_left _ _)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hLogEqLogNonneg_2 : log p ≤ p - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hLogLePow_17 : 0 ≤ log (6 : ℝ) := Real.log_nonneg (by norm_num)
  have hK : log B + 12 * log p + 12 * (p - 1) * log 6 ≤
      (p + 1) * (|log B| + 12 + 12 * log 6) := by
    nlinarith [le_abs_self (log B), abs_nonneg (log B)]
  have hFinrankLeFactorial := mul_le_mul_of_nonneg_left hK hd.le
  rw [h6Impl] at key
  rw [heightOneSpectrumValuation_3, ht, ← hSubEqD, div_le_iff₀ hd]
  have hsplit : (2 / ((p : ℝ) + 1) * (Height.logHeight₁ j / d) + (|log B| + 12 + 12 * log 6)) *
      d = (2 * Height.logHeight₁ j + d * ((p + 1) * (|log B| + 12 + 12 * log 6))) / (p + 1) := by
    field_simp
  rw [hsplit, le_div_iff₀ (by positivity)]
  nlinarith

private lemma logCastPow :
    |log (corollariesInProof_159 : ℝ)| + 12 + 12 * log 6 ≤ corollariesInProof_10 := by
  have hLogIdentity_14 : log (corollariesInProof_159 : ℝ) = 62 * log 2 := by
    rw [corollariesInProof_159, Nat.cast_pow, Real.log_pow]
    norm_num
  have h6Impl : log ((6 : ℝ) ^ 12) ≤ log ((2 : ℝ) ^ 32) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h6Impl
  have h2 := Real.log_two_lt_d9
  rw [hLogIdentity_14, abs_of_pos (by positivity), corollariesInProof_10]
  push_cast at h6Impl ⊢
  linarith

theorem logBoundGcongr : CorollariesCondition_300 := by
  intro hsum F _ _ p j ρ hp _ hρ hordImpl hembImpl
  refine (logBound_465 hsum hp hρ hordImpl hembImpl).trans ?_
  gcongr
  exact logCastPow

end Corollaries.WeierstrassCurveBaseChangeTheory
