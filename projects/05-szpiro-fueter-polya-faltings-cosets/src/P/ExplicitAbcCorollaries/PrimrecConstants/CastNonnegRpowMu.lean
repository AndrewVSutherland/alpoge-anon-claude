module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition4
public import P.ExplicitAbcCorollaries.PrimrecConstants.LogSqNonneg

@[expose] public section

noncomputable section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Arithmetic.IntegerAbcCorollaries Arithmetic.IntegerAbcCorollaries.QualitativeNaturalAbcCondition_14

namespace NaturalInequalityAtPrimeCondition_2

theorem mulLePow_142 (hCompInProof_11 : NaturalInequalityAtCondition_5) (δ K : ℝ) (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : NaturalInequalityAt δ K)
    (x a b c d : ℕ) (hn1 : 1 ≤ a ^ 2 * b ^ 3) (hnx : a ^ 2 * b ^ 3 ≤ x)
    (hcd : a ^ 2 * b ^ 3 + 1 = c ^ 2 * d ^ 3) (hb : b ≠ 0) (hd : d ≠ 0) :
    ((b * d : ℕ) : ℝ) ≤ (K * ((2 : ℝ) * x) ^ δ) ^ 2 := by
  have hab := hCompInProof_11 δ K hδ hK (a ^ 2 * b ^ 3) a b c d (by omega) rfl hcd
  have hn2 : ((a ^ 2 * b ^ 3 + 1 : ℕ) : ℝ) ≤ 2 * x := by
    have : a ^ 2 * b ^ 3 + 1 ≤ 2 * x := by omega
    exact_mod_cast this
  have hbd1 : (1 : ℝ) ≤ ((b * d : ℕ) : ℝ) := by
    have : 1 ≤ b * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hb hd)
    exact_mod_cast this
  have hB : ((b * d : ℕ) : ℝ) ^ ((1 + δ) / 2) ≤ K * ((2 : ℝ) * x) ^ δ :=
    hab.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hn2 hδ.le) hK0)
  exact yLePow δ _ _ hδ.le hbd1 hB

theorem primeConditionLeLog (hSqImpl : PrimeConditionCondition_11) (hP : NcardLogCondition) (hCompInProof_11 : NaturalInequalityAtCondition_5)
    (δ K : ℝ) (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : NaturalInequalityAt δ K) (x : ℕ) (hx : 1 ≤ x) :
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ PrimeCondition_6 n ∧ PrimeCondition_6 (n + 1)}.ncard : ℝ) ≤
      K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
  set M : ℝ := (K * ((2 : ℝ) * x) ^ δ) ^ 2 with hM
  have hM0Impl : 0 ≤ M := sq_nonneg _
  set N : ℕ := ⌊M⌋₊
  have hNM : (N : ℝ) ≤ M := Nat.floor_le hM0Impl
  have hcountImpl := ncardLeLog hP x N
    {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ PrimeCondition_6 n ∧ PrimeCondition_6 (n + 1)} (by
      rintro n ⟨hn1, hnx, hpn, hPowEqOneLePow_45⟩
      obtain ⟨a, b, rfl⟩ := hSqImpl _ hpn
      obtain ⟨c, d, hcd⟩ := hSqImpl _ hPowEqOneLePow_45
      have ha : a ≠ 0 := by rintro rfl; simp at hn1
      have hb : b ≠ 0 := by rintro rfl; simp at hn1
      have hd : d ≠ 0 := by rintro rfl; simp at hcd
      have hPosOfNeZero := mulLePow_142 hCompInProof_11 δ K hδ hK0 hK x a b c d hn1 hnx hcd hb hd
      have isIntegralAdjoin_72 : b ≤ N := by
        apply Nat.le_floor
        have : b ≤ b * d := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hd)
        exact (Nat.cast_le.mpr this).trans hPosOfNeZero
      have hDLeN : d ≤ N := by
        apply Nat.le_floor
        have : d ≤ b * d := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hb)
        exact (Nat.cast_le.mpr this).trans hPosOfNeZero
      have hax : a ≤ x := by
        have h1 : a ≤ a ^ 2 := by nlinarith [Nat.pos_of_ne_zero ha]
        have h2 : a ^ 2 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      exact ⟨a, b, c, d, rfl, by rw [mul_comm (d ^ 3), ← hcd]; ring, Nat.pos_of_ne_zero ha, hax,
        Nat.pos_of_ne_zero hb, isIntegralAdjoin_72, Nat.pos_of_ne_zero hd, hDLeN⟩)
  have hPrimeConditionBound : (({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ PrimeCondition_6 n ∧ PrimeCondition_6 (n + 1)}.ncard : ℕ) : ℝ) ≤
      (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := by exact_mod_cast hcountImpl
  have differentiableOnEqExp := logBound_324 δ hδ x hx
  have hENNRealIdentity : M = K ^ 2 * (2 ^ δ) ^ 2 * ((x : ℝ) ^ δ) ^ 2 := by
    rw [hM, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL0Impl : (0 : ℝ) ≤ (Nat.log 2 x : ℕ) + 1 := by positivity
  calc _ ≤ (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := hPrimeConditionBound
    _ ≤ M * M * ((1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ δ) := by
      apply mul_le_mul (mul_le_mul hNM hNM inlInr hM0Impl) differentiableOnEqExp hL0Impl (mul_nonneg hM0Impl hM0Impl)
    _ = K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
      rw [hENNRealIdentity]; ring

theorem logBound_5 (j : ℕ) (K : ℝ) :
    K ^ 4 * (2 ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 *
        (1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1) ≤
      16 * K ^ 4 * (10 * j + 11) := by
  have hδ1 : 1 / (5 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have h2 : (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 2 := Real.rpow_one 2
  have memComplSingletonIff : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) := by positivity
  have zModCastHom_3 : ((2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 ≤ 16 := by
    calc ((2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ memComplSingletonIff h2 4
      _ = 16 := by norm_num
  have hl2Impl : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hinv : 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1 ≤ 10 * j + 11 := by
    have hAlgebraMapNeZero : 0 < Real.log 2 := by linarith
    have heq : 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) = 5 * ((j : ℝ) + 1) / Real.log 2 := by
      field_simp
    have : 5 * ((j : ℝ) + 1) / Real.log 2 ≤ 10 * ((j : ℝ) + 1) := by
      rw [div_le_iff₀ hAlgebraMapNeZero]
      nlinarith
    rw [heq]
    linarith
  have extInProof_14 : 0 ≤ K ^ 4 := by positivity
  have hI0 : 0 ≤ 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  calc K ^ 4 * (2 ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 *
        (1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1)
      ≤ K ^ 4 * 16 * (10 * j + 11) :=
        mul_le_mul (mul_le_mul_of_nonneg_left zModCastHom_3 extInProof_14) hinv hI0 (by positivity)
    _ = 16 * K ^ 4 * (10 * j + 11) := by ring

end NaturalInequalityAtPrimeCondition_2

open NaturalInequalityAtPrimeCondition_2 in
theorem castNonnegRpowMu : NaturalInequalityAtPrimeCondition_2 := by
  intro hSqImpl hP hCompInProof_11 j K x hK hx
  set δ : ℝ := 1 / (5 * ((j : ℝ) + 1)) with hAddIdentity_8
  have hδ : 0 < δ := by positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hc := primeConditionLeLog hSqImpl hP hCompInProof_11 δ K hδ hK0 hK x hx
  have hSubalgebraEqLeTrans_2 : ((x : ℝ) ^ δ) ^ 5 = (x : ℝ) ^ (1 / ((j : ℝ) + 1)) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    rw [hAddIdentity_8]
    field_simp
    push_cast
    ring
  have hxe : (0 : ℝ) ≤ (x : ℝ) ^ (1 / ((j : ℝ) + 1)) := by positivity
  rw [hSubalgebraEqLeTrans_2] at hc
  refine hc.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (logBound_5 j K) hxe

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
