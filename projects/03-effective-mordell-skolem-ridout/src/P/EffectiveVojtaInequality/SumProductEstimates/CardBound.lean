module
public import P.EffectiveVojtaInequality.SumProductEstimates.BGtPrimePrimeSetoidData
public import P.EffectiveVojtaInequality.SumProductEstimates.SuppIdentityRefin
public import P.EffectiveVojtaInequality.SumProductEstimates.LogBound
public import P.EffectiveVojtaInequality.SumProductEstimates.Count
public import P.EffectiveVojtaInequality.SumProductEstimates.HstartHdisj
public import P.EffectiveVojtaInequality.SumProductEstimates.ProductCardPos

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain Module AbcStatement
open scoped Pointwise Classical

private theorem oneLtY {y : WithZero (Multiplicative ℤ)} (hy : 0 < WithZero.log y) : 1 < y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  rw [← WithZero.exp_log hy0]
  exact WithZero.one_lt_exp_iff.mpr hy

private theorem heightOneSpectrumDistinct_8 {K : Type} [Field K] [NumberField K] (x : K) :
    {q : HeightOneSpectrum (𝓞 K) | valuationIdentity q x ≠ 0}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union
    (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset fun q hq => ?_
  simp only [Set.mem_ofPred_eq, valuationIdentity] at hq
  rcases lt_or_gt_of_ne hq with h | h
  · left
    exact oneLtY (by omega)
  · right
    show 1 < q.valuation K x⁻¹
    apply oneLtY
    rw [map_inv₀, WithZero.log_inv]
    omega

private theorem mulLeMulOfNonnegRightCastNonneg_2 {K : Type} [Field K] [NumberField K] {κ κ' K₁ K₁' : ℝ} {R₀ : ℕ} (hκ : κ' ≤ κ)
    (hK : K₁ ≤ K₁') (hT : HeightOneSpectrumValuationIdentity K κ K₁ R₀) : HeightOneSpectrumValuationIdentity K κ' K₁' R₀ := by
  obtain ⟨T, wt, S, Δ, m, hNeInProof, hwt, hsum, hclImpl, hbig, hS⟩ := hT
  refine ⟨T, wt, S, Δ, m, hNeInProof, hwt, hsum, hclImpl, hbig, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hS q hq
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)), hκ.trans h3⟩

private theorem powBoundInProof_166 {a b c : ℕ} (h : a + b ≤ c) : 2 ^ a * b ≤ 2 ^ c :=
  (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) h)

theorem cardBound_162 : ArithmeticCondition_135 := by
  intro cardBound_312 cardBound oneLeLam_3 cardBound_313 cardBound_314 n u R₀ hu hR₀ K _ _ hdegImpl A B C N hA hB hC hA0Impl hC0Impl hAN hBN hCNImpl hN
    hAB hAC
  obtain ⟨s, hs⟩ : ∃ s, s = 70 * (n + 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ (16000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (n + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hAlgebraMapEqEval⟩ : ∃ X, X = 3 * 10 ^ 8 * (n + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hAlgebraMapEqEval] at hu
  have hX : X = 300000000 * m := by rw [hAlgebraMapEqEval, hm]; norm_num
  have hnm : n + 1 ≤ m := hm ▸ Nat.le_self_pow (by norm_num) _
  have hs2Impl : s ^ 2 = 4900 * m := by rw [hs, hm]; ring
  have hZImpl : 2 ^ 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans hu
  have hY : 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans hZImpl
  have hF1Impl : 2000000000000 * m ≤ u :=
    (Nat.mul_le_mul_right m (by norm_num : 2000000000000 ≤ 2 ^ 41)).trans ((powBoundInProof_166 (by omega)).trans hY)
  have hMap_2 : 2 ^ (50 * s) * (120 * (n + 1)) ≤ u := (powBoundInProof_166 (by omega)).trans hY
  have frameCondition_2 : t ≤ u := by
    rw [ht]; exact (Nat.pow_le_pow_right (by norm_num) (by rw [hs2Impl]; omega)).trans hY
  have hmapSpan : 2 ^ 2 ^ (200 * t ^ 3) ≤ u := by
    have h1 : 200 * t ^ 3 ≤ 2 ^ X := by
      rw [ht, ← pow_mul]
      calc 200 * 2 ^ (16000 * s ^ 2 * 3) ≤ 2 ^ 8 * 2 ^ (16000 * s ^ 2 * 3) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (8 + 16000 * s ^ 2 * 3) := by rw [pow_add]
        _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (by rw [hs2Impl]; omega)
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h1)).trans hu
  have hst : s ≤ t := Nat.lt_two_pow_self.le.trans (ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [hs2Impl]; omega))
  have hPowEqPowLePowRight_211 : 2 ^ (50 * s) ≤ t := ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [hs2Impl]; omega)
  set η : ℝ := 1 / ((n : ℝ) + 1) with hη
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hValueNonneg_21 : 0 < η := by positivity
  have hOneBound_22 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have hSMemR : (s : ℝ) = 70 * ((n : ℝ) + 1) := by rw [hs]; push_cast; ring
  have hs0 : (0 : ℝ) < s := by rw [hSMemR]; positivity
  have normAddLe : (t : ℝ) = 2 ^ (16000 * s ^ 2) := by rw [ht]; push_cast; ring
  have hε0 : 0 < η / 70 := by positivity
  have hSubMemPow : η / 70 ≤ 1 := by linarith
  have hPowStrictBound_2 : 1 ≤ η / 70 * s := le_of_eq (by rw [hSMemR, hη]; field_simp)
  have hSupportMembership_2 : 1 ≤ η * s := by
    have : η * s = 70 := by rw [hSMemR, hη]; field_simp
    linarith
  have hValueNonneg_22 : (0 : ℝ) < 1 / 2 ^ (50 * s) := by positivity
  have hCardBound_13 : (1 : ℝ) / 2 ^ (50 * s) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have ht0Impl : (0 : ℝ) < t := by rw [normAddLe]; positivity
  have hOneLeMul_9 : 1 ≤ η / 70 * t := by
    have : η / 70 * t = t / s := by rw [hSMemR, hη]; field_simp
    rw [this, le_div_iff₀ hs0, one_mul]; exact_mod_cast hst
  have hOneLeMul_8 : 1 ≤ 1 / 2 ^ (50 * s) * (t : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hPowEqPowLePowRight_211
  have carrierInProof_33 : MatrixCondition_30 (η / 70) (1 / 2 ^ (50 * s)) := cardBound_312 s (η / 70) hSubMemPow hPowStrictBound_2
  have hCardBoundIdentity_4 : MatrixLamCondition_2 (η / 70) (1 / (t : ℝ)) t := by rw [normAddLe]; exact cardBound s (η / 70) hSubMemPow hPowStrictBound_2
  have hU : (1 : ℝ) ≤ u := by exact_mod_cast (Nat.one_le_two_pow.trans hY)
  have hNa : 2 ^ (u + 2) ^ 3 ≤ N := (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans hN
  have hMulIdentityEqSqrt : (10 * R₀) ^ (10 * (n + 1)) ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans hN
  have hLogLeAdd_3 : ((u : ℝ) + 2) ^ 3 * Real.log 2 ≤ Real.log N := by
    have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ ((u + 2) ^ 3) ≤ N by exact_mod_cast hNa)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hLogBound_43 : 10 * ((n : ℝ) + 1) * Real.log (10 * R₀) ≤ Real.log N := by
    have h := Real.log_le_log (by positivity)
      (show (10 * (R₀ : ℝ)) ^ (10 * (n + 1)) ≤ N by exact_mod_cast hMulIdentityEqSqrt)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hLogIdentity_3 := Real.log_two_gt_d9
  have hPowIdentity_839 : (0 : ℝ) ≤ ((u : ℝ) + 2) ^ 3 := by positivity
  have hExpBound_9 : ((u : ℝ) + 2) ^ 3 / 2 ≤ Real.log N := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ Real.log 2) hPowIdentity_839
    linarith
  have hLogEqFilter : (u : ℝ) / 2 ≤ Real.log N := by
    have h1 : (u : ℝ) + 2 ≤ ((u : ℝ) + 2) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hd : (finrank ℚ K : ℝ) ≤ u := by exact_mod_cast hdegImpl
  have hd0Impl : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have hLogEqLogNonneg_19 : 0 ≤ Real.log (2 * (finrank ℚ K : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hLogEqBy : Real.log (2 * (finrank ℚ K : ℝ) + 2) ≤ 2 * u + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (finrank ℚ K : ℝ) + 2); linarith
  have hPowEqBy_260 : 2000000000000 * ((n : ℝ) + 1) ^ 2 ≤ u := by
    have : ((2000000000000 * m : ℕ) : ℝ) ≤ u := by exact_mod_cast hF1Impl
    rw [hm] at this; push_cast at this; exact this
  have coeffInProof_54 : 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N := by
    have hq : ((u : ℝ) + 1) * (2 * u + 1) ≤ 2 * ((u : ℝ) + 2) ^ 2 := by nlinarith
    have hM : 490000000000 * ((n : ℝ) + 1) ^ 2 ≤ ((u : ℝ) + 2) / 4 := by linarith
    calc 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2)
        ≤ 10 ^ 8 * (s : ℝ) ^ 2 * ((u : ℝ) + 1) * (2 * u + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hLogEqBy hLogEqLogNonneg_19 (by positivity)
      _ = 490000000000 * ((n : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * (2 * u + 1)) := by rw [hSMemR]; ring
      _ ≤ ((u : ℝ) + 2) / 4 * (2 * ((u : ℝ) + 2) ^ 2) := mul_le_mul hM hq (by positivity) (by positivity)
      _ = ((u : ℝ) + 2) ^ 3 / 2 := by ring
      _ ≤ Real.log N := hExpBound_9
  have hstart := oneLeLam_3 s η hOneBound_22 hSupportMembership_2 K A B C N hA hB hC hA0Impl hC0Impl hAN hBN hCNImpl coeffInProof_54 hAB
  have hR : Real.log (10 * R₀) ≤ η * Real.log N / 10 := by
    rw [hη, one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]; linarith
  have hMulEqMulLeMulOfNonnegLeft_4 : 60 / (1 / 2 ^ (50 * s) * η) ≤ Real.log N := by
    have hPowIdentity_514 : (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) ≤ u := by exact_mod_cast hMap_2
    have : 60 / (1 / (2 : ℝ) ^ (50 * s) * η) = (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) / 2 := by
      rw [hη]; field_simp; ring
    rw [this]; linarith
  obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.mp (RingOfIntegers.not_isField K)
  let P : Finset (HeightOneSpectrum (𝓞 K)) :=
    insert ⟨p, hp, hp0⟩ ((A ∪ C).biUnion fun x => (heightOneSpectrumDistinct_8 x).toFinset)
  have hP : P.Nonempty := insert_nonempty _ _
  have absoluteValueInProof_13 : ∀ q ∉ P, ∀ x ∈ A ∪ C, valuationIdentity q x = 0 := by
    intro q hq x hx
    by_contra h
    exact hq (mem_insert_of_mem (mem_biUnion.mpr ⟨x, hx, (Set.Finite.mem_toFinset _).mpr h⟩))
  obtain ⟨σ, hHstartHdisjLogBound, hσ⟩ := hstartHdisj suppIdentityRefin logBound_194 countImpl η (1 / 2 ^ (50 * s)) R₀ K P A B C N (valuationBound_14 K)
    hValueNonneg_21 hOneBound_22 hValueNonneg_22 hCardBound_13 hR₀ hA hB hC hA0Impl hC0Impl hAN hBN hCNImpl hP absoluteValueInProof_13 hR hMulEqMulLeMulOfNonnegLeft_4 hstart hAB hAC
  have htrImpl := productCardPos (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t (1 / 2 ^ 2 ^ (200 * t ^ 3)) R₀ K P A B C σ hValueNonneg_22 hCardBound_13 hR₀
    hB hC hA0Impl hC0Impl absoluteValueInProof_13 hHstartHdisjLogBound hσ fun q hq => by
      obtain ⟨Δ, m', hΔ⟩ := cardBound_313 (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t hε0 hSubMemPow (by positivity) ht0Impl hCardBoundIdentity_4 R₀ K P
        A B C σ hB hC hA0Impl hC0Impl hσ q hq
      exact ⟨Δ, m', hΔ, cardBound_314 t (η / 70) (1 / 2 ^ (50 * s)) hOneLeMul_9 hOneLeMul_8 carrierInProof_33 R₀ K P A B C σ hB hC hC0Impl hσ q hq Δ m' hΔ⟩
  refine mulLeMulOfNonnegRightCastNonneg_2 ?_ (by exact_mod_cast frameCondition_2) htrImpl
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hmapSpan)

end Corollaries.SumProduct.ExplicitConstantsForm
