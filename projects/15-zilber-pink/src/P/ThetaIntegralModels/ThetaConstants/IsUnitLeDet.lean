module

public import P.ThetaIntegralModels.ThetaConstants.SubmatrixIdentity

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PosDefIsUnitTheory.DependsOnMeasureCondition

open Matrix

theorem detIdentity_20 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) :
    (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := by
  rw [show U.map ((↑) : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix U from rfl, ← RingHom.map_det]
  rfl

theorem detIdentity_45 {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (Y : Matrix (Fin g) (Fin g) ℝ) :
    (congr U Y).det = Y.det := by
  have h : (U.det : ℝ) * U.det = 1 := by
    rcases Int.isUnit_iff.mp hU with h | h <;> rw [h] <;> norm_num
  rw [congr, det_mul, det_mul, det_transpose, detIdentity_20]
  calc (U.det : ℝ) * Y.det * U.det = ((U.det : ℝ) * U.det) * Y.det := by ring
    _ = Y.det := by rw [h, one_mul]

theorem chainLengthLeFinrank {g : ℕ} {d : Fin g → ℝ} (hd : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) :
    ∀ n : ℕ, ∀ k i : Fin g, (k : ℕ) + n = i → d k ≤ 2 ^ n * d i := by
  intro n
  induction n with
  | zero =>
    intro k i h
    have : k = i := Fin.ext (by simpa using h)
    simp [this]
  | succ n ih =>
    intro k i h
    have hk1Impl : (k : ℕ) + 1 < g := by have := i.isLt; omega
    set k' : Fin g := ⟨(k : ℕ) + 1, hk1Impl⟩
    have h1 := hd k k' rfl
    have h2 := ih k' i (by simp [k']; omega)
    calc d k ≤ 2 * d k' := h1
      _ ≤ 2 * (2 ^ n * d i) := by linarith
      _ = 2 ^ (n + 1) * d i := by ring

theorem isUnitLeDet (h : MatrixPosDefCondition_7) {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      eigenvaluesInProof U Y ≤ (((g : ℝ) + 1) * 2 ^ g) ^ g * Y.det := by
  obtain ⟨U, hU, N, d, hN1, inlInr, hHDvdAlgebraMap, hd0Impl, hd2Impl, hc⟩ := h g Y hY
  refine ⟨U, hU, ?_⟩
  have hentry : ∀ i, congr U Y i i = ∑ k, N k i ^ 2 * d k := by
    intro i
    rw [hc, mul_apply]
    simp only [mul_diagonal, transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have htermImpl : ∀ i k, N k i ^ 2 * d k ≤ 2 ^ g * d i := by
    intro i k
    rcases lt_or_ge i k with hik | hki
    · rw [inlInr k i hik]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact mul_nonneg (by positivity) (hd0Impl i).le
    · have hsq : N k i ^ 2 ≤ 1 := by
        rcases eq_or_lt_of_le hki with hEqImpl | hlt
        · rw [hEqImpl, hN1]; norm_num
        · have := hHDvdAlgebraMap k i hlt
          have h0 : 0 ≤ |N k i| := abs_nonneg _
          rw [← sq_abs]; nlinarith
      have hch := chainLengthLeFinrank hd2Impl ((i : ℕ) - k) k i (by have : (k : ℕ) ≤ i := hki; omega)
      have hpowImpl : (2 : ℝ) ^ ((i : ℕ) - k) ≤ 2 ^ g :=
        pow_le_pow_right₀ (by norm_num) (by have := i.isLt; omega)
      have hdk := (hd0Impl k).le
      calc N k i ^ 2 * d k ≤ 1 * d k := mul_le_mul_of_nonneg_right hsq hdk
        _ ≤ 2 ^ ((i : ℕ) - k) * d i := by linarith
        _ ≤ 2 ^ g * d i := mul_le_mul_of_nonneg_right hpowImpl (hd0Impl i).le
  have hdiag : ∀ i, congr U Y i i ≤ ((g : ℝ) + 1) * 2 ^ g * d i := by
    intro i
    rw [hentry]
    calc ∑ k, N k i ^ 2 * d k ≤ ∑ _k : Fin g, 2 ^ g * d i := Finset.sum_le_sum fun k _ => htermImpl i k
      _ = (g : ℝ) * (2 ^ g * d i) := by simp
      _ ≤ ((g : ℝ) + 1) * 2 ^ g * d i := by
        have : 0 ≤ 2 ^ g * d i := mul_nonneg (by positivity) (hd0Impl i).le
        nlinarith
  have hDetIdentity_2 : N.det = 1 := by
    rw [det_of_isUpperTriangular (fun i j hij => inlInr i j hij)]
    simp [hN1]
  have hdetImpl : Y.det = ∏ i, d i := by
    rw [← detIdentity_45 hU Y, hc, det_mul, det_mul, det_transpose, hDetIdentity_2, det_diagonal]
    ring
  rw [eigenvaluesInProof, hdetImpl]
  calc ∏ i, congr U Y i i ≤ ∏ i, (((g : ℝ) + 1) * 2 ^ g * d i) :=
        Finset.prod_le_prod₀ (fun i _ => (valuePos_60 hY hU i).le) (fun i _ => hdiag i)
    _ = (((g : ℝ) + 1) * 2 ^ g) ^ g * ∏ i, d i := by
        rw [Finset.prod_mul_distrib]; simp

end PosDefIsUnitTheory.DependsOnMeasureCondition
