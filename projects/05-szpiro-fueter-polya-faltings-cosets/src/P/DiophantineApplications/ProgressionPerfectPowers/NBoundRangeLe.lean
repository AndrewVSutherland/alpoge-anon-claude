module
public import P.DiophantineApplications.ProgressionPerfectPowers.KStrictBound4
public import P.DiophantineApplications.ProgressionPerfectPowers.MaxLeNaturalRadical

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma naturalRadicalIdentity_3 (y : ℕ) {l : ℕ} (hl : l ≠ 0) : naturalRadical (y ^ l) = naturalRadical y := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow y hl]

private lemma naturalRadicalLeY {y : ℕ} (hy : 0 < y) : naturalRadical y ≤ y :=
  Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd y)

private lemma maxBound_20 (n d k : ℕ) : progressionProduct n d k ≤ (k * max n d) ^ k := by
  unfold progressionProduct
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma valuePos_149 {n : ℕ} (d k : ℕ) (hn : 0 < n) : 0 < progressionProduct n d k :=
  Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)

private lemma dvdProdOfMemMemRangeLe {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ progressionProduct n d k := by
  have hdvd : n + 1 * d ∣ progressionProduct n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd (valuePos_149 d k hn) hdvd
  omega

private lemma nBound_39 (hF : CastRingHomSeparableCondition_10) (k : ℕ) :
    ∃ B : ℕ, ∀ n d y l : ℕ, IsPerfectPowerProgression n d k y l → (5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) → n ≤ B ∧ d ≤ B := by
  obtain ⟨c, hc, hcb⟩ := maxLeNaturalRadical hF k k (ε := 1 / 4) (by norm_num)
  refine ⟨⌈((k : ℝ) ^ k / c) ^ 4⌉₊, fun n d y l h existsDenCast => ?_⟩
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, m = max n d := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans hn ((le_max_left n d).trans_eq hm.symm)
  have hMultiplicityEqBy : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < m := by linarith
  have logInProof_159 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hAlgebraMapNeZero : l ≠ 0 := by omega
  have hk1Impl : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have hlowImpl := hcb (Finset.range k) subset_rfl (Finset.card_range k) n d hn hd hnd
  have hprodImpl : (∏ t ∈ Finset.range k, (n + t * d)) = y ^ l := hy
  rw [hprodImpl, naturalRadicalIdentity_3 y hAlgebraMapNeZero, ← Nat.cast_max, ← hm] at hlowImpl
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have := valuePos_149 d k hn
      rw [hy, h0, zero_pow hAlgebraMapNeZero] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  have hyR : (naturalRadical y : ℝ) ≤ y := by exact_mod_cast naturalRadicalLeY hypos
  have hPowEqMaxBound : y ^ l ≤ (k * m) ^ k := by rw [← hy, hm]; exact maxBound_20 n d k
  have hPowIdentity_345 : (y : ℝ) ^ l ≤ ((k : ℝ) * m) ^ k := by exact_mod_cast hPowEqMaxBound
  have hMaxBound_3 : (y : ℝ) ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
    calc (y : ℝ) = ((y : ℝ) ^ l) ^ ((l : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (Nat.cast_nonneg y) hAlgebraMapNeZero).symm
      _ ≤ (((k : ℝ) * m) ^ k) ^ ((l : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hPowIdentity_345 (by positivity)
      _ = ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
  have hDivLeSelfIdentity_5 : (k : ℝ) / l ≤ k := div_le_self (Nat.cast_nonneg k) (by linarith)
  have hexpImpl : (1 : ℝ) / 4 ≤ (k : ℝ) - 2 - 1 / 4 - k / l := by
    rcases existsDenCast with h5 | ⟨h4, h3⟩
    · have hFiniteIic : (5 : ℝ) ≤ k := by exact_mod_cast h5
      have : (k : ℝ) / l ≤ k / 2 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) logInProof_159
      linarith
    · have hPowIdentity_147 : (3 : ℝ) ≤ l := by exact_mod_cast h3
      have hCountablePolynomialIdentity : (k : ℝ) = 4 := by exact_mod_cast h4
      have : (k : ℝ) / l ≤ k / 3 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) hPowIdentity_147
      rw [hCountablePolynomialIdentity] at this ⊢
      linarith
  have hchain : c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := by
    calc c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ y := le_trans hlowImpl hyR
      _ ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := hMaxBound_3
      _ = (k : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) / l) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (k : ℝ) ^ (k : ℝ) * (m : ℝ) ^ ((k : ℝ) / l) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hk1Impl hDivLeSelfIdentity_5) (by positivity)
      _ = (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := by rw [Real.rpow_natCast]
  have hsplit : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) =
      (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) := by
    rw [← Real.rpow_add hmpos]
    congr 1
    ring
  have eqnCondition_7 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
    Real.rpow_le_rpow_of_exponent_le hMultiplicityEqBy hexpImpl
  have hq : c * (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k := by
    have hpos : 0 < (m : ℝ) ^ ((k : ℝ) / l) := by positivity
    have : (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((1 : ℝ) / 4)) ≤
        (m : ℝ) ^ ((k : ℝ) / l) * (k : ℝ) ^ k := by
      calc (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((1 : ℝ) / 4))
          ≤ (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eqnCondition_7 hc.le) hpos.le
        _ = c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) := by rw [hsplit]; ring
        _ ≤ (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := hchain
        _ = (m : ℝ) ^ ((k : ℝ) / l) * (k : ℝ) ^ k := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  have hltInProof_2 : (m : ℝ) ≤ ((k : ℝ) ^ k / c) ^ 4 := by
    have h1 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact hq
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow hmpos.le (by norm_num)
    calc (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := h2.symm
      _ ≤ ((k : ℝ) ^ k / c) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have hmBImpl : m ≤ ⌈((k : ℝ) ^ k / c) ^ 4⌉₊ := by
    have := le_trans hltInProof_2 (Nat.le_ceil _)
    exact_mod_cast this
  exact ⟨((le_max_left n d).trans_eq hm.symm).trans hmBImpl, ((le_max_right n d).trans_eq hm.symm).trans hmBImpl⟩

theorem nBoundRangeLe (hF : CastRingHomSeparableCondition_10) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | IsPerfectPowerProgression t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  obtain ⟨k₀, hk₀⟩ := kStrictBound_4 hF
  choose B hB using nBound_39 hF
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ k ∈ Finset.range k₀, B k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (k₀ * D) ^ k₀ := ⟨_, rfl⟩
  refine ((Set.finite_Iic (X + k₀ + D)).prod ((Set.finite_Iic (X + k₀ + D)).prod
    ((Set.finite_Iic (X + k₀ + D)).prod ((Set.finite_Iic (X + k₀ + D)).prod
      (Set.finite_Iic (X + k₀ + D)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, existsDenCast⟩
  dsimp only at h existsDenCast
  have hk : k < k₀ := hk₀ n d k y l h
  obtain ⟨hnB, hdB⟩ := hB k n d y l h existsDenCast
  have hBD : B k ≤ D := hD ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := hdB.trans hBD
  obtain ⟨hn0Impl, hd0Impl, -, hl, hy⟩ := h
  have hAlgebraMapNeZero : l ≠ 0 := by omega
  have hk2Impl : 2 ≤ k := by rcases existsDenCast with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy, hX]
    calc progressionProduct n d k ≤ (k * max n d) ^ k := maxBound_20 n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have hValueNeZero_24 : 2 ≤ y ^ l := hy ▸ dvdProdOfMemMemRangeLe hn0Impl hd0Impl hk2Impl
  have isUnitInProof_124 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow hAlgebraMapNeZero] at hValueNeZero_24
    · exact h
  have distInProof_15 : y ≤ X := (Nat.le_self_pow hAlgebraMapNeZero y).trans hP
  have hSumNeZero : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left isUnitInProof_124 l).trans hP)
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

end Corollaries
