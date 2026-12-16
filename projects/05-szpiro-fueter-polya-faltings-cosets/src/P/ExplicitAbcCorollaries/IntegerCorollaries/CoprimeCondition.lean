module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement

namespace CoprimeCondition_3

theorem naturalRadicalLeN {m : ℕ} (hm : m ≠ 0) : naturalRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by unfold naturalRadical; exact Nat.prod_primeFactors_dvd m)

theorem naturalRadicalIdentity_2 (m : ℕ) {N : ℕ} (hN : N ≠ 0) : naturalRadical (m ^ N) = naturalRadical m := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow m hN]

theorem xLeRange_2 {x z N : ℕ} (hN : N ≠ 0) (h : x ^ N ≤ z ^ N) : x ≤ z :=
  (Nat.pow_le_pow_iff_left hN).1 h

theorem zBound_5 {N X Y Z : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : X ^ N + Y ^ N = Z ^ N) : 2 ≤ Z := by
  by_contra hZImpl
  have hZ1 : Z ^ N ≤ 1 := pow_le_one₀ (Nat.zero_le Z) (by omega)
  have hX1 : 1 ≤ X ^ N := Nat.one_le_pow _ _ hX
  have hHahnSeriesIdentity : 1 ≤ Y ^ N := Nat.one_le_pow _ _ hY
  omega

theorem nLtAdd {k N Z : ℕ} (hZImpl : 2 ≤ Z) (h : Z ^ N ≤ k * Z ^ 6) : N < k + 7 := by
  by_contra hN
  replace hN : k + 7 ≤ N := Nat.le_of_not_lt hN
  have hPowEqPowMul_3 : 0 < Z ^ 6 := by positivity
  have hsplit : Z ^ N = Z ^ (N - 6) * Z ^ 6 := by
    rw [← pow_add]; congr 1; omega
  have h1 : Z ^ (N - 6) ≤ k := by
    rw [hsplit] at h
    exact Nat.le_of_mul_le_mul_right h hPowEqPowMul_3
  have h2 : 2 ^ (N - 6) ≤ Z ^ (N - 6) := Nat.pow_le_pow_left hZImpl _
  have h3 : 2 ^ (k + 1) ≤ 2 ^ (N - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : k < 2 ^ k := Nat.lt_two_pow_self
  have h5 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end CoprimeCondition_3

open CoprimeCondition_3 in
theorem coprimeCondition : CoprimeCondition_3 := by
  intro K hK N X Y Z hX hY hXY hsum hN
  have inlInr : N ≠ 0 := by omega
  have hZ2 : 2 ≤ Z := zBound_5 hX hY hsum
  have hXZ : X ≤ Z := xLeRange_2 inlInr (by omega)
  have algebraMapInProof_154 : Y ≤ Z := xLeRange_2 inlInr (by omega)
  have h := hK 0 (X ^ N) (Y ^ N) (Z ^ N) (by positivity) (by positivity)
    (Nat.Coprime.pow N N hXY) hsum
  have hexpImpl : (1 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hexpImpl, Real.rpow_natCast] at h
  have hradImpl : naturalRadical (X ^ N * Y ^ N * Z ^ N) ≤ Z ^ 3 := by
    rw [← mul_pow, ← mul_pow, naturalRadicalIdentity_2 _ inlInr]
    calc naturalRadical (X * Y * Z) ≤ X * Y * Z := naturalRadicalLeN (by positivity)
      _ ≤ Z * Z * Z := Nat.mul_le_mul (Nat.mul_le_mul hXZ algebraMapInProof_154) le_rfl
      _ = Z ^ 3 := by ring
  have hnatImpl : Z ^ N ≤ K 0 * naturalRadical (X ^ N * Y ^ N * Z ^ N) ^ 2 := by exact_mod_cast h
  have hbound : Z ^ N ≤ K 0 * Z ^ 6 := by
    calc Z ^ N ≤ K 0 * naturalRadical (X ^ N * Y ^ N * Z ^ N) ^ 2 := hnatImpl
      _ ≤ K 0 * (Z ^ 3) ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hradImpl 2)
      _ = K 0 * Z ^ 6 := by ring
  have := nLtAdd hZ2 hbound
  omega

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
