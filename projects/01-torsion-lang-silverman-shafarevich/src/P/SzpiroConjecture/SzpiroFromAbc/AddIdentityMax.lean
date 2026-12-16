module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real WeierstrassCurve

private lemma naturalInequalityAt {ε K K' : ℝ} (h : NaturalInequalityAt ε K) (hK : K ≤ K') : NaturalInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma maxPos_3 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_contra h
  rw [not_lt] at h
  have h4 : W.c₄ = 0 := by
    have h3 : |W.c₄| ^ 3 ≤ 0 := (le_max_left _ _).trans h
    have : |W.c₄| ≤ 0 := by
      by_contra h'
      rw [not_le] at h'
      linarith [pow_pos h' 3]
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have h6Impl : W.c₆ = 0 := by
    have : W.c₆ ^ 2 ≤ 0 := (le_max_right _ _).trans h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  apply hΔ
  have := W.c_relation
  rw [h4, h6Impl] at this
  linarith

private lemma valuePos_68 (W : WeierstrassCurve ℤ) : 0 < (corollariesInProof_3 W : ℝ) := by
  unfold corollariesInProof_3 natAbsPrimeFactors
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma maxIdentity_12 (W : WeierstrassCurve ℤ) :
    maxInProof_4 (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [maxInProof_4, map_c₄, map_c₆, eq_intCast, Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma maxIdentity_24 (W : WeierstrassCurve ℤ) :
    max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) =
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [map_c₄, map_c₆, eq_intCast]
  push_cast
  rfl

private lemma addIdentity_1227 (m : ℕ) {ε : ℝ} (hε : ε = 1 / (((corollariesInProof_35 m : ℕ) : ℝ) + 1)) :
    0 < ε ∧ ε < 1 / 5 ∧ 6 / (1 - 5 * ε) ≤ 16 ∧
      (1 + ε) * (6 / (1 - 5 * ε)) = 6 + 12 * (1 / ((m : ℝ) + 1)) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h8Impl : ε = 1 / (3 * (m : ℝ) + 8) := by
    rw [hε, corollariesInProof_35]
    push_cast
    ring
  have h1 : 1 - 5 * ε = (3 * (m : ℝ) + 3) / (3 * m + 8) := by
    rw [h8Impl]
    field_simp
    ring
  refine ⟨by rw [h8Impl]; positivity, ?_, ?_, ?_⟩
  · rw [h8Impl, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [h1, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [h1, h8Impl]
    field_simp
    ring

private lemma sLePow_8 {S K' N ε δ : ℝ} (hK : 1 ≤ K') (hN : 0 < N)
    (ha : 6 / (1 - 5 * ε) ≤ 16) (hδ : δ ≤ 1) (he : (1 + ε) * (6 / (1 - 5 * ε)) = 6 + 12 * δ)
    (h : S ≤ 6 ^ 12 * (K' * (36 * N) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))) :
    S ≤ (1296 * K' ^ 2) ^ 12 * N ^ (6 + 12 * δ) := by
  have e : (K' * (36 * N) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) =
      K' ^ (6 / (1 - 5 * ε)) * 36 ^ (6 + 12 * δ) * N ^ (6 + 12 * δ) := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity), he,
      Real.mul_rpow (by norm_num) hN.le]
    ring
  have h1 : K' ^ (6 / (1 - 5 * ε)) ≤ K' ^ (16 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hK (by push_cast; linarith)
  have h2 : (36 : ℝ) ^ (6 + 12 * δ) ≤ 36 ^ (18 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h3 : K' ^ 16 ≤ K' ^ 24 := pow_le_pow_right₀ hK (by norm_num)
  have hNLeP := Real.rpow_pos_of_pos hN (6 + 12 * δ)
  have infinitePlaceInProof_44 : 0 ≤ K' ^ (6 / (1 - 5 * ε)) := Real.rpow_nonneg (by linarith) _
  calc S ≤ 6 ^ 12 * (K' * (36 * N) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := h
    _ = 6 ^ 12 * (K' ^ (6 / (1 - 5 * ε)) * 36 ^ (6 + 12 * δ) * N ^ (6 + 12 * δ)) := by rw [e]
    _ ≤ 6 ^ 12 * (K' ^ 24 * 36 ^ 18 * N ^ (6 + 12 * δ)) := by
        gcongr
        exact h1.trans h3
    _ = (1296 * K' ^ 2) ^ 12 * N ^ (6 + 12 * δ) := by ring

private lemma powBoundInProof_1883 {S B N δ : ℝ} (hS : 0 < S) (hB : 0 < B) (hN : 0 < N)
    (h : S ≤ B ^ 12 * N ^ (6 + 12 * δ)) :
    N ^ (-(1 / 2 + δ)) ≤ B * S ^ (-(1 / 12 : ℝ)) := by
  have e : (B ^ 12 * N ^ (6 + 12 * δ)) ^ (-(1 / 12 : ℝ)) = B⁻¹ * N ^ (-(1 / 2 + δ)) := by
    have e1 : ((12 : ℕ) : ℝ) * (-(1 / 12 : ℝ)) = -1 := by norm_num
    have e2 : (6 + 12 * δ) * (-(1 / 12 : ℝ)) = -(1 / 2 + δ) := by ring
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hB.le, ← Real.rpow_mul hN.le, e1, e2, Real.rpow_neg_one]
  have hmono := Real.rpow_le_rpow_of_nonpos hS h (by norm_num : -(1 / 12 : ℝ) ≤ 0)
  rw [e] at hmono
  calc N ^ (-(1 / 2 + δ)) = B * (B⁻¹ * N ^ (-(1 / 2 + δ))) := by field_simp
    _ ≤ B * S ^ (-(1 / 12 : ℝ)) := mul_le_mul_of_nonneg_left hmono hB.le

theorem addIdentityMax : NaturalInequalityAtCondition_8 := by
  intro hR hP hG K hK m W hΔ hminImpl
  obtain ⟨hε0, hLtInProof_11, ha, he⟩ := addIdentity_1227 m rfl
  have hK1 : (1 : ℝ) ≤ ((max (K (corollariesInProof_35 m)) 1 : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  have naturalInequalityAt_7 : NaturalInequalityAt (1 / (((corollariesInProof_35 m : ℕ) : ℝ) + 1)) ((max (K (corollariesInProof_35 m)) 1 : ℕ) : ℝ) :=
    naturalInequalityAt (hK (corollariesInProof_35 m)) (by exact_mod_cast le_max_left _ _)
  have hAevalNeZero_5 := hG _ _ hε0 hLtInProof_11 hK1 naturalInequalityAt_7 W hΔ hminImpl
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hδ1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hN := valuePos_68 W
  have hSPos : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (maxPos_3 W hΔ)
  have hSLeMul := le_trans (Int.cast_le.mpr (le_max_left _ _)) hAevalNeZero_5
  have hB := sLePow_8 hK1 hN ha hδ1 he hSLeMul
  have key := powBoundInProof_1883 hSPos (by positivity) hN hB
  have hC : ((maxInProof_19 K m : ℕ) : ℝ) =
      3 * (1296 * ((max (K (corollariesInProof_35 m)) 1 : ℕ) : ℝ) ^ 2) := by
    simp only [maxInProof_19, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hToRealEqENNReal_2 : (0 : ℝ) ≤ 1296 * ((max (K (corollariesInProof_35 m)) 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [hC]
  constructor
  · have hAevalEqInr : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
      rw [map_Δ, eq_intCast]
      exact_mod_cast hΔ
    have h := hR _ hAevalEqInr
    rw [maxIdentity_24] at h
    nlinarith
  · intro L hL ω hω hValueNeZero_18
    have h := hP _ L hL ω hω hValueNeZero_18
    rw [maxIdentity_12] at h
    have := norm_nonneg ω
    nlinarith

end Corollaries
