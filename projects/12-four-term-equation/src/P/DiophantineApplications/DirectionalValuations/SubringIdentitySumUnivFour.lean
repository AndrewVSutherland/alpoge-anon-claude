import P.DiophantineApplications.DirectionalValuations.ArithmeticLevelSevenCondition

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers
open Classical Arithmetic.PadicValuationGraphs Equiv

namespace subringIdentitySumUnivFour

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem subringIdentityIdentity_6 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : subringIdentity D (a / b) = subringIdentity D a - subringIdentity D b := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  try ring

theorem subringIdentityEqZero_4 {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) :
    u 0 * subringIdentity D (u 0) + u 1 * subringIdentity D (u 1) + u 2 * subringIdentity D (u 2) + u 3 * subringIdentity D (u 3) = 0 := by
  have e : ∀ i, u i * subringIdentity D (u i) = D (u i) := fun i => by
    unfold subringIdentity
    field_simp [hu.ne i]
  simp only [e]
  have h := congrArg D hu.eq
  rw [map_sum, Fin.sum_univ_four, map_zero] at h
  exact h

theorem matrixEqSum_18 (w : Valuation F Γ) {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp
  rw [subringIdentityIdentity_6 D (hu.ne i) (hu.ne i), sub_self]
  simp

theorem unfoldSubringIdentityEq (w : Valuation F Γ) {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [subringIdentityIdentity_6 D (hu.ne i) (hu.ne j), subringIdentityIdentity_6 D (hu.ne j) (hu.ne i)]
  have : subringIdentity D (u j) - subringIdentity D (u i) = -(subringIdentity D (u i) - subringIdentity D (u j)) := by ring
  rw [this]
  simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg]
  rw [mul_comm (w (u i)) (w (u j))]

theorem arithmeticBound_19 (w : Valuation F Γ) {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (hAddNeZero_2 : pp D w u 0 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u) (h13 : pp D w u 1 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u)
    (hAddSubgroupBound : pp D w u 0 2 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u) (h12 : pp D w u 1 2 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u) :
    Arithmetic.LevelSeven.maxWronskianRatio D w u ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
  have h01Impl : pp D w u 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_right _ _
  have hallImpl : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j, pp D w u i j ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    intro i j
    rcases hallImpl i with rfl | rfl | rfl | rfl <;> rcases hallImpl j with rfl | rfl | rfl | rfl <;>
      first
      | assumption
      | (rw [matrixEqSum_18 D w hu]; exact zero_le')
      | rwa [unfoldSubringIdentityEq D w hu]
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  exact Finset.sup_le fun c _ => key c.1 c.2

theorem sMemEval {N P Q R S X Y Z : Γ} (hN : N ≠ 0) (hP : P ≤ N) (hQ : Q ≤ N) (hR : R ≤ N)
    (hS : S ≤ N) (h : N * X ≤ max (Q * Y) (R * Z)) :
    P * S * X ^ 7 / N ^ 2 ≤ max (P * Q * Y ^ 7 / N ^ 2) (R * S * Z ^ 7 / N ^ 2) := by
  have extInProof_21 : (0 : Γ) < N ^ 7 := pow_pos (zero_lt_iff.2 hN) 7
  have hmainImpl : P * S * X ^ 7 ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) := by
    rw [← mul_le_mul_iff_right₀ extInProof_21]
    rcases le_total (R * Z) (Q * Y) with hc | hc
    · rw [max_eq_left hc] at h
      have extInProof_25 : S * Q ^ 6 ≤ N ^ 7 := by
        calc S * Q ^ 6 ≤ N * N ^ 6 := mul_le_mul' hS (pow_le_pow_left' hQ 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (Q * Y) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (P * Q * Y ^ 7) * (S * Q ^ 6) := by
          rw [mul_pow, show Q ^ 7 = Q * Q ^ 6 from pow_succ' Q 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (P * Q * Y ^ 7) * N ^ 7 := mul_le_mul' le_rfl extInProof_25
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_left _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
    · rw [max_eq_right hc] at h
      have hPR : P * R ^ 6 ≤ N ^ 7 := by
        calc P * R ^ 6 ≤ N * N ^ 6 := mul_le_mul' hP (pow_le_pow_left' hR 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (R * Z) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (R * S * Z ^ 7) * (P * R ^ 6) := by
          rw [mul_pow, show R ^ 7 = R * R ^ 6 from pow_succ' R 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' le_rfl hPR
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_right _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
  rcases le_max_iff.1 hmainImpl with hm | hm
  · exact le_max_of_le_left (div_le_div_of_nonneg_right hm zero_le')
  · exact le_max_of_le_right (div_le_div_of_nonneg_right hm zero_le')

end subringIdentitySumUnivFour

theorem subringIdentitySumUnivFour : SubmonoidEndNonnegativeCondition := by
  intro K F _ _ _ _ _ D u hu w hn
  have hx : ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i) - subringIdentity D (u j) :=
    fun i j => subringIdentitySumUnivFour.subringIdentityIdentity_6 D (hu.ne i) (hu.ne j)
  have e1 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have e2 := subringIdentitySumUnivFour.subringIdentityEqZero_4 D hu
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : maxCoordinateValuation w u ≠ 0 := fun h0 =>
    (Valuation.ne_zero_iff w).2 (hu.ne 0) (le_antisymm (h0 ▸ hle 0) zero_le')
  constructor
  · by_contra hlt
    have hs : w (u 0 + u 1) = maxCoordinateValuation w u :=
      le_antisymm ((Valuation.map_add w _ _).trans (max_le (hle 0) (hle 1))) (not_lt.1 hlt)
    have logHeightBound : ∀ {x a b : F}, (u 0 + u 1) * x = a - b → maxCoordinateValuation w u * w x ≤ max (w a) (w b) := by
      intro x a b h
      rw [← hs, ← Valuation.map_mul, h]
      exact Valuation.map_sub w a b
    have hMaxEqMapAdd_2 := logHeightBound (x := subringIdentity D (u 0 / u 3)) (a := u 1 * subringIdentity D (u 0 / u 1))
      (b := u 2 * subringIdentity D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - subringIdentity D (u 3) * e1)
    have matrixInProof_154 := logHeightBound (x := subringIdentity D (u 1 / u 3)) (a := u 0 * -subringIdentity D (u 0 / u 1))
      (b := u 2 * subringIdentity D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - subringIdentity D (u 3) * e1)
    have hMaxEqMapAdd := logHeightBound (x := subringIdentity D (u 0 / u 2)) (a := u 1 * subringIdentity D (u 0 / u 1))
      (b := u 3 * -subringIdentity D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - subringIdentity D (u 2) * e1)
    have valueEqZero_94 := logHeightBound (x := subringIdentity D (u 1 / u 2)) (a := u 0 * -subringIdentity D (u 0 / u 1))
      (b := u 3 * -subringIdentity D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - subringIdentity D (u 2) * e1)
    simp only [Valuation.map_mul, Valuation.map_neg] at hMaxEqMapAdd_2 matrixInProof_154 hMaxEqMapAdd valueEqZero_94
    have addIdentity_62 : pp D w u 0 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      have := subringIdentitySumUnivFour.sMemEval hN (hle 0) (hle 1) (hle 2) (hle 3) hMaxEqMapAdd_2
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have hNonnegativeEqKey : pp D w u 1 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      have := subringIdentitySumUnivFour.sMemEval hN (hle 1) (hle 0) (hle 2) (hle 3) matrixInProof_154
      rw [mul_comm (w (u 1)) (w (u 0))] at this
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have hNonnegativeEqKey_2 : pp D w u 0 2 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      have := subringIdentitySumUnivFour.sMemEval hN (hle 0) (hle 1) (hle 3) (hle 2) hMaxEqMapAdd
      rw [mul_comm (w (u 3)) (w (u 2))] at this
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have nonnegativeIdentity_3 : pp D w u 1 2 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      have := subringIdentitySumUnivFour.sMemEval hN (hle 1) (hle 0) (hle 3) (hle 2) valueEqZero_94
      rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    exact absurd (subringIdentitySumUnivFour.arithmeticBound_19 D w hu addIdentity_62 hNonnegativeEqKey hNonnegativeEqKey_2 nonnegativeIdentity_3) (not_le.2 hn)
  · intro hallImpl
    by_contra hlt
    rw [not_lt] at hlt
    have mono : ∀ i j k l, w (u i) = w (u k) → w (u j) = w (u l) →
        w (subringIdentity D (u i / u j)) ≤ w (subringIdentity D (u k / u l)) → pp D w u i j ≤ pp D w u k l := by
      intro i j k l hik hjl h
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      rw [hik, hjl]
      exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) zero_le'
    have h01Impl : pp D w u 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_left _ _
    have h23 : pp D w u 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_right _ _
    have hw : ∀ i j, w (u i) = w (u j) := fun i j => (hallImpl i).trans (hallImpl j).symm
    have powBoundInProof_93 : w (subringIdentity D (u 1 / u 3)) ≤ w (subringIdentity D (u 0 / u 1)) := by
      have : subringIdentity D (u 1 / u 3) = subringIdentity D (u 0 / u 3) - subringIdentity D (u 0 / u 1) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le hlt le_rfl)
    have hSubringIdentityEqBy_16 : w (subringIdentity D (u 0 / u 2)) ≤ max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) := by
      have : subringIdentity D (u 0 / u 2) = subringIdentity D (u 0 / u 3) - subringIdentity D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max hlt le_rfl)
    have cardBound_24 : w (subringIdentity D (u 1 / u 2)) ≤ max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) := by
      have : subringIdentity D (u 1 / u 2) = subringIdentity D (u 1 / u 3) - subringIdentity D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max powBoundInProof_93 le_rfl)
    have pick : ∀ i j, w (subringIdentity D (u i / u j)) ≤ max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) →
        pp D w u i j ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      intro i j h
      rcases le_max_iff.1 h with h | h
      · exact (mono i j 0 1 (hw i 0) (hw j 1) h).trans h01Impl
      · exact (mono i j 2 3 (hw i 2) (hw j 3) h).trans h23
    exact absurd (subringIdentitySumUnivFour.arithmeticBound_19 D w hu (pick 0 3 (le_max_of_le_left hlt))
      (pick 1 3 (le_max_of_le_left powBoundInProof_93)) (pick 0 2 hSubringIdentityEqBy_16) (pick 1 2 cardBound_24)) (not_le.2 hn)

end Arithmetic.LevelSeven
