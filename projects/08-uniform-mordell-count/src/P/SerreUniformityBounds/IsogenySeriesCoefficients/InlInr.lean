module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.NumberFieldWeierstrassCurveCondition
import P.SerreUniformityBounds.IsogenySeriesCoefficients.SumIdentity

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module Corollaries.PowSubOneDvdDifferentIdealAuxMapTheory

section MvPolynomialPolynomialConstBallData

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem jInvEqPow (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    jInv W - 1728 = W.c₆ ^ 2 / W.Δ := by
  rw [jInv, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
  linear_combination -W.c_relation

private theorem logBound_539 {p : ℕ} (h5 : 5 ≤ p) :
    log 6 ≤ 2 * log p ∧ log 1728 ≤ 5 * log p ∧ log 2 ≤ log p ∧ 0 ≤ log p := by
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨?_, ?_, ?_, Real.log_nonneg (by linarith)⟩
  · have h := Real.log_le_log (by norm_num) (show (6 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · have h5' : (5 : ℝ) ^ 5 ≤ (p : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hp 5
    have h := Real.log_le_log (by norm_num) (show (1728 : ℝ) ≤ (p : ℝ) ^ 5 by linarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · exact Real.log_le_log (by norm_num) (by linarith)

private theorem logarithmicRadicalLeJInv (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (hc4Impl : W.c₄ ≠ 0)
    (hc6Impl : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p) :
    logarithmicRadical (jInv W / 1728) ≤ 5 / 6 * ht (jInv W) + heightOneSpectrumValuation_3 (jInv W) + heightOneSpectrumValuation_15 W p 2 +
      heightOneSpectrumValuation_15 W p 3 + 20 * log p := by
  classical
  have hj : jInv W ≠ 0 := div_ne_zero (pow_ne_zero 3 hc4Impl) hΔ
  have hj1 : jInv W - 1728 ≠ 0 := by
    rw [jInvEqPow W hΔ]; exact div_ne_zero (pow_ne_zero 2 hc6Impl) hΔ
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have valuationInProof_87 : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : jInv W / 1728 ≠ 0 := div_ne_zero hj h1728
  have hJInvIdentity_3 : jInv W / 1728 - 1 = (jInv W - 1728) / 1728 := by field_simp
  have hx1 : jInv W / 1728 - 1 ≠ 0 := by rw [hJInvIdentity_3]; exact div_ne_zero hj1 h1728
  set T := heightOneSpectrum (jInv W) ∪ heightOneSpectrum (jInv W - 1728) ∪ heightOneSpectrum (6 * p : F) ∪
    heightOneSpectrum W.Δ ∪ heightOneSpectrum (1728 : F) with hT
  have yMemT : ∀ v, (vAdd v (jInv W) ≠ 0 ∨ vAdd v (jInv W - 1728) ≠ 0 ∨
      vAdd v (6 * p : F) ≠ 0 ∨ vAdd v W.Δ ≠ 0 ∨ vAdd v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, valuationIff_6 hj, valuationIff_6 hj1,
      valuationIff_6 valuationInProof_87, valuationIff_6 hΔ, valuationIff_6 h1728, ne_eq,
      redIff_2 v hj, redIff_2 v hj1, redIff_2 v valuationInProof_87,
      redIff_2 v hΔ, redIff_2 v h1728]
    tauto
  have succLeRfl : ∀ v, vAdd v (jInv W) = 3 * vAdd v W.c₄ - vAdd v W.Δ := fun v => by
    rw [jInv, vAddIdentity_18 v (pow_ne_zero 3 hc4Impl) hΔ, vAddIdentity_3 v hc4Impl]; push_cast; ring
  have hVAddIdentity_7 : ∀ v, vAdd v (jInv W - 1728) = 2 * vAdd v W.c₆ - vAdd v W.Δ := fun v => by
    rw [jInvEqPow W hΔ, vAddIdentity_18 v (pow_ne_zero 2 hc6Impl) hΔ, vAddIdentity_3 v hc6Impl]; push_cast; ring
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have hAlgebraMapNeZero : ∀ v, 0 ≤ l v := fun v => (logPos_4 v).le
  have key : ∀ v ∈ T,
      (if v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (jInv W) then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ vAdd v (jInv W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ vAdd v W.Δ
        then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ vAdd v (jInv W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ vAdd v W.Δ
        then l v else 0) +
      (1 / 3 * (max 0 (vAdd v (jInv W) : ℝ) * l v) +
        1 / 2 * (max 0 (vAdd v (jInv W - 1728) : ℝ) * l v)) := by
    intro v _
    have hl := hAlgebraMapNeZero v
    have powBoundInProof_12 : 0 ≤ 1 / 3 * (max 0 (vAdd v (jInv W) : ℝ) * l v) +
        1 / 2 * (max 0 (vAdd v (jInv W - 1728) : ℝ) * l v) := by positivity
    have fin : v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (jInv W) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ vAdd v (jInv W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ vAdd v W.Δ) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ vAdd v (jInv W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ vAdd v W.Δ) →
        l v ≤ 1 / 3 * (max 0 (vAdd v (jInv W) : ℝ) * l v) +
          1 / 2 * (max 0 (vAdd v (jInv W - 1728) : ℝ) * l v) := by
      intro hN hA hB submoduleMatrix_8 hC3
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have hVAddEqBy_3 : 0 ≤ vAdd v (jInv W) := by
        rw [← valuationIffNumberField v hj]; exact not_lt.mp hB
      have realInProof_136 : ((2 : ℕ) : ℤ) ∣ vAdd v W.Δ := by by_contra h; exact submoduleMatrix_8 ⟨hA', hVAddEqBy_3, h⟩
      have hTDistinct : ((3 : ℕ) : ℤ) ∣ vAdd v W.Δ := by by_contra h; exact hC3 ⟨hA', hVAddEqBy_3, h⟩
      have powDivisibility_2 := (redIff_2 v valuationInProof_87).mp hA'
      obtain ⟨hVariableChangeA_4, -⟩ := vAddIdentity_24 v hp.ne_zero powDivisibility_2
      have hs := minLeVAdd_3 v hj h1728 hj1
      rw [hVariableChangeA_4] at hs
      have hN' : vAdd v (jInv W) ≠ 0 ∨ vAdd v (jInv W - 1728) ≠ 0 := by
        rw [ne_eq, redIff_2 v hx, vAddIdentity_18 v hj h1728, hVariableChangeA_4, ne_eq,
          redIff_2 v hx1, hJInvIdentity_3, vAddIdentity_18 v hj1 h1728, hVariableChangeA_4] at hN
        omega
      have h6Impl : (6 : ℤ) ≤ 2 * vAdd v (jInv W) + 3 * vAdd v (jInv W - 1728) := by
        have := succLeRfl v; have := hVAddIdentity_7 v
        push_cast at realInProof_136 hTDistinct
        omega
      have hMaxBound_8 : (6 : ℝ) ≤ 2 * max 0 (vAdd v (jInv W) : ℝ) +
          3 * max 0 (vAdd v (jInv W - 1728) : ℝ) := by
        have m1 : (vAdd v (jInv W) : ℝ) ≤ max 0 (vAdd v (jInv W) : ℝ) := le_max_right _ _
        have prodEqMul : (vAdd v (jInv W - 1728) : ℝ) ≤ max 0 (vAdd v (jInv W - 1728) : ℝ) :=
          le_max_right _ _
        have : (6 : ℝ) ≤ 2 * (vAdd v (jInv W) : ℝ) + 3 * (vAdd v (jInv W - 1728) : ℝ) := by
          exact_mod_cast h6Impl
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hMaxBound_8 hl]
    split_ifs <;> first
      | linarith
      | linarith [fin (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption)]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have spanToList : logarithmicRadical (jInv W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [logarithmicRadical, div_mul_cancel₀ _ hd.ne']
    refine heightOneSpectrumEqLog_3 _ T fun v h => yMemT v ?_
    rw [ne_eq, redIff_2 v hx, vAddIdentity_18 v hj h1728, ne_eq,
      redIff_2 v hx1, hJInvIdentity_3, vAddIdentity_18 v hj1 h1728] at h
    omega
  have placeValuationIdentity : heightOneSpectrumValuation_3 (jInv W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (jInv W) then l v else 0) := by
    rw [heightOneSpectrumValuation_3, div_mul_cancel₀ _ hd.ne']
    refine heightOneSpectrumEqLog_3 _ T fun v h => yMemT v (Or.inl ?_)
    rw [valuationIffAsIdeal_4 v hj] at h; omega
  have toNNRealInProof : ∀ e : ℕ, 0 < e → heightOneSpectrumValuation_15 W p e * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ vAdd v (jInv W) ∧ ¬ (e : ℤ) ∣ vAdd v W.Δ
        then l v else 0) := by
    intro e _
    rw [heightOneSpectrumValuation_15, div_mul_cancel₀ _ hd.ne']
    refine heightOneSpectrumEqLog_3 _ T fun v h => yMemT v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
  have sAImpl : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := maxLeFinrank_2 valuationInProof_87 T fun v h => yMemT v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, redIff_2 v valuationInProof_87] at h))))
    have hMulEqLog_6 : ht (6 * p : F) = log (6 * p) := by
      have := logBound_29 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [hMulEqLog_6] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, redIff_2 v valuationInProof_87] at h
      have := vAddNonneg v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (vAdd v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ vAdd v (6 * p : F)))
      have := hAlgebraMapNeZero v; nlinarith
    · have := hAlgebraMapNeZero v; positivity
  have hInrIdentity_4 := maxLeFinrank_2 hj T fun v h => yMemT v (Or.inl
    (by rwa [ne_eq, redIff_2 v hj] at h))
  have hInrIdentity_41 := maxLeFinrank_2 hj1 T fun v h => yMemT v (Or.inr (Or.inl
    (by rwa [ne_eq, redIff_2 v hj1] at h)))
  have hsub := subLeLog (jInv W) (1728 : F)
  have hLogIdentity_190 : ht (1728 : F) = log 1728 := by
    have := logBound_29 (K := F) 1728 (by norm_num); push_cast at this; exact this
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← spanToList, ← placeValuationIdentity, ← toNNRealInProof 2 (by norm_num), ← toNNRealInProof 3 (by norm_num)] at hsum
  obtain ⟨c1, c2, c3Impl, ofNatCond⟩ := logBound_539 h5
  have hLogIdentity_341 : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := valueNonneg_2 (jInv W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, sAImpl, hInrIdentity_4, hInrIdentity_41, hsub, hLogIdentity_190]


end MvPolynomialPolynomialConstBallData

section Theta

variable {F : Type} [Field F] [NumberField F]

private theorem logarithmicRadicalLeJInv_2 (W : WeierstrassCurve F) (p k : ℕ) (hk : k = 2 ∨ k = 10)
    (hΔ : W.Δ ≠ 0) (hc4Impl : W.c₄ ≠ 0) (hc6Impl : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p)
    (hθ : NumberFieldIsCyclotomicExtension W p k) :
    logarithmicRadical (jInv W / 1728) ≤ 23 / 24 * ht (jInv W) + heightOneSpectrumValuation_3 (jInv W) +
      (if k = 10 then heightOneSpectrumValuation_15 W p 3 else 0) + 40 * log p := by
  classical
  obtain ⟨L, iL, hNeEq, iA, y, hcyc, hy, hfin, hExpBound_8⟩ := hθ
  have : Fact p.Prime := ⟨hp⟩
  have hj : jInv W ≠ 0 := div_ne_zero (pow_ne_zero 3 hc4Impl) hΔ
  have hj1 : jInv W - 1728 ≠ 0 := by
    rw [jInvEqPow W hΔ]; exact div_ne_zero (pow_ne_zero 2 hc6Impl) hΔ
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have valuationInProof_87 : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : jInv W / 1728 ≠ 0 := div_ne_zero hj h1728
  have hJInvIdentity_3 : jInv W / 1728 - 1 = (jInv W - 1728) / 1728 := by field_simp
  have hx1 : jInv W / 1728 - 1 ≠ 0 := by rw [hJInvIdentity_3]; exact div_ne_zero hj1 h1728
  set T := heightOneSpectrum (jInv W) ∪ heightOneSpectrum (jInv W - 1728) ∪ heightOneSpectrum (6 * p : F) ∪
    heightOneSpectrum W.Δ ∪ heightOneSpectrum (1728 : F) with hT
  have yMemT : ∀ v, (vAdd v (jInv W) ≠ 0 ∨ vAdd v (jInv W - 1728) ≠ 0 ∨
      vAdd v (6 * p : F) ≠ 0 ∨ vAdd v W.Δ ≠ 0 ∨ vAdd v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, valuationIff_6 hj, valuationIff_6 hj1,
      valuationIff_6 valuationInProof_87, valuationIff_6 hΔ, valuationIff_6 h1728, ne_eq,
      redIff_2 v hj, redIff_2 v hj1, redIff_2 v valuationInProof_87,
      redIff_2 v hΔ, redIff_2 v h1728]
    tauto
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have hAlgebraMapNeZero : ∀ v, 0 ≤ l v := fun v => (logPos_4 v).le
  set E : HeightOneSpectrum (𝓞 F) → Prop := fun v => v.valuation F (6 * p : F) = 1 ∧
    0 ≤ vAdd v (jInv W) ∧ (vAdd v (jInv W) ≠ 0 ∨ vAdd v (jInv W - 1728) ≠ 0) ∧
    (k = 10 → (3 : ℤ) ∣ vAdd v W.Δ) with hE
  have key : ∀ v ∈ T,
      (if v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (jInv W) then l v else 0) +
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ vAdd v (jInv W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ vAdd v W.Δ) then l v else 0) +
      (if E v then l v else 0) := by
    intro v _
    have hl' := hAlgebraMapNeZero v
    have fin : v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (jInv W) →
        ¬ (k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ vAdd v (jInv W) ∧
          ¬ ((3 : ℕ) : ℤ) ∣ vAdd v W.Δ)) → E v := by
      intro hN hA hB hC3
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have hVAddEqBy_3 : 0 ≤ vAdd v (jInv W) := by
        rw [← valuationIffNumberField v hj]; exact not_lt.mp hB
      have powDivisibility_2 := (redIff_2 v valuationInProof_87).mp hA'
      obtain ⟨hVariableChangeA_4, -⟩ := vAddIdentity_24 v hp.ne_zero powDivisibility_2
      refine ⟨hA', hVAddEqBy_3, ?_, fun h10Impl => ?_⟩
      · rw [ne_eq, redIff_2 v hx, vAddIdentity_18 v hj h1728, hVariableChangeA_4, ne_eq,
          redIff_2 v hx1, hJInvIdentity_3, vAddIdentity_18 v hj1 h1728, hVariableChangeA_4] at hN
        omega
      · by_contra h3
        exact hC3 ⟨h10Impl, hA', hVAddEqBy_3, by exact_mod_cast h3⟩
    split_ifs <;> first
      | linarith
      | (exfalso; (expose_names; exact (by assumption : ¬ E v) (fin (by assumption)
          (by assumption) (by assumption) (by assumption))))
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have spanToList : logarithmicRadical (jInv W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [logarithmicRadical, div_mul_cancel₀ _ hd.ne']
    refine heightOneSpectrumEqLog_3 _ T fun v h => yMemT v ?_
    rw [ne_eq, redIff_2 v hx, vAddIdentity_18 v hj h1728, ne_eq,
      redIff_2 v hx1, hJInvIdentity_3, vAddIdentity_18 v hj1 h1728] at h
    omega
  have placeValuationIdentity : heightOneSpectrumValuation_3 (jInv W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (jInv W) then l v else 0) := by
    rw [heightOneSpectrumValuation_3, div_mul_cancel₀ _ hd.ne']
    refine heightOneSpectrumEqLog_3 _ T fun v h => yMemT v (Or.inl ?_)
    rw [valuationIffAsIdeal_4 v hj] at h; omega
  have hFinrankEqSum : (if k = 10 then heightOneSpectrumValuation_15 W p 3 else 0) * finrank ℚ F = ∑ v ∈ T,
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ vAdd v (jInv W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ vAdd v W.Δ) then l v else 0) := by
    by_cases h10Impl : k = 10
    · simp only [h10Impl, true_and, ↓reduceIte]
      rw [heightOneSpectrumValuation_15, div_mul_cancel₀ _ hd.ne']
      refine heightOneSpectrumEqLog_3 _ T fun v h => yMemT v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
    · simp [h10Impl]
  have sAImpl : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := maxLeFinrank_2 valuationInProof_87 T fun v h => yMemT v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, redIff_2 v valuationInProof_87] at h))))
    have hMulEqLog_6 : ht (6 * p : F) = log (6 * p) := by
      have := logBound_29 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [hMulEqLog_6] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, redIff_2 v valuationInProof_87] at h
      have := vAddNonneg v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (vAdd v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ vAdd v (6 * p : F)))
      have := hAlgebraMapNeZero v; nlinarith
    · have := hAlgebraMapNeZero v; positivity
  set S := T.filter E with hS
  have hSp : ∀ v ∈ S, v.valuation F (p : F) = 1 := by
    intro v hvImpl
    have h6Impl := (redIff_2 v valuationInProof_87).mp (Finset.mem_filter.mp hvImpl).2.1
    exact (redIff_2 v hp0).mpr (vAddIdentity_24 v hp.ne_zero h6Impl).2
  have hSLeUniv : ∑ w ∈ heightOneSpectrum_11 L S, log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * ∑ v ∈ S, l v := by
    rw [sumIdentity_325, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hvImpl => logEqFinrank_2 (p := p) v (hSp v hvImpl)
  have hJImpl : algebraMap F L (jInv W) = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    rw [jInv, map_div₀, map_pow]
  have hJ1 : algebraMap F L (jInv W) - 1728 = algebraMap F L W.c₆ ^ 2 / algebraMap F L W.Δ := by
    rw [← map_ofNat (algebraMap F L) 1728, ← map_sub, jInvEqPow W hΔ, map_div₀, map_pow]
  have hSphereMembership := logLeFinrank_4 (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y
    (algebraMap F L (jInv W)) k p hp hk ((map_ne_zero _).mpr hΔ) ((map_ne_zero _).mpr hc4Impl)
    ((map_ne_zero _).mpr hc6Impl) hy hJImpl hJ1 (fun w => hfin w) (fun σ => hExpBound_8 σ)
    (heightOneSpectrum_11 L S) (by
      intro w hw
      obtain ⟨v, hvImpl, hwv⟩ := asIdealIff_5.mp hw
      obtain ⟨-, hVolumeBound⟩ := Finset.mem_filter.mp hvImpl
      obtain ⟨hValuationIdentity_55, hOneBound_32, hEvenEqNotEvenIffOdd, hNeEq_2⟩ := hVolumeBound
      have he := asIdealNeZero v w hwv
      have heImpl : (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) ≠ 0 := by exact_mod_cast he
      have e6 : (6 * p : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
      have e1 : algebraMap F L (jInv W) - 1728 = algebraMap F L (jInv W - 1728) := by
        rw [map_sub, map_ofNat]
      rw [e6, corollariesEqAssociates v w hwv valuationInProof_87, (redIff_2 v valuationInProof_87).mp hValuationIdentity_55, mul_zero,
        corollariesEqAssociates v w hwv hj, e1, corollariesEqAssociates v w hwv hj1,
        corollariesEqAssociates v w hwv hΔ]
      refine ⟨rfl, mul_nonneg (by positivity) hOneBound_32, ?_, fun h10Impl => dvd_mul_of_dvd_right (hNeEq_2 h10Impl) _⟩
      rcases hEvenEqNotEvenIffOdd with h | h
      · exact Or.inl (mul_ne_zero heImpl h)
      · exact Or.inr (mul_ne_zero heImpl h))
  rw [hSLeUniv, algebraMapIdentity_10, ← Module.finrank_mul_finrank ℚ F L] at hSphereMembership
  have hn : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have hLogIdentity_10 : ∑ v ∈ S, l v = ∑ v ∈ T, (if E v then l v else 0) := by
    rw [hS, Finset.sum_filter]
  have hSumBound_9 : 24 * ∑ v ∈ T, (if E v then l v else 0) ≤
      finrank ℚ F * (23 * ht (jInv W) + 12 * (log 1728 + log 2) + 444 * log p) := by
    rw [← hLogIdentity_10]
    push_cast at hSphereMembership
    have := hSphereMembership
    nlinarith [hn]
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  rw [← spanToList, ← placeValuationIdentity, ← hFinrankEqSum] at hsum
  obtain ⟨c1, c2, c3Impl, ofNatCond⟩ := logBound_539 h5
  have hLogIdentity_341 : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := valueNonneg_2 (jInv W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, sAImpl, hSumBound_9]

end Theta

theorem inlInr_77 : NumberFieldWeierstrassCurveCondition := by
  intro F _ _ W p hΔ hc4Impl hc6Impl hp h5
  refine ⟨logarithmicRadicalLeJInv W p hΔ hc4Impl hc6Impl hp h5, fun hθ => ?_, fun hθ => ?_⟩
  · have := logarithmicRadicalLeJInv_2 W p 2 (Or.inl rfl) hΔ hc4Impl hc6Impl hp h5 hθ
    simpa using this
  · have := logarithmicRadicalLeJInv_2 W p 10 (Or.inr rfl) hΔ hc4Impl hc6Impl hp h5 hθ
    simpa using this

end Corollaries
