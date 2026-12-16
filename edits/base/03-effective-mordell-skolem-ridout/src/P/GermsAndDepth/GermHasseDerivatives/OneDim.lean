module
public import P.GermsAndDepth.GermHasseDerivatives.SizeDimCondition

@[expose] public section

noncomputable section
namespace ArithmeticImpl.V.depthInProof

private theorem mulLePow_32 {n : ℕ} (h : 4 ≤ n) : 3 * n ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

private theorem oneEqPow (a L : ℕ) : One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2) =
    8000 * (1000 * (a + 1)) ^ 3 * a * (L + (1000 * (a + 1)) ^ 2 + 1) := by
  unfold One.arithmeticOne_2 dimInProof; ring

private theorem oneLeDim (a L : ℕ) (ha : 0 < a) (hL : a ≤ L) :
    One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2) + dimInProof a 1 + 1 ≤ dimInProof a 9 * L := by
  rw [oneEqPow]
  simp only [dimInProof, pow_one]
  generalize hc : 1000 * (a + 1) = c
  have hc2Impl : 2000 ≤ c := by omega
  have hac : a ≤ c := by omega
  have hL1Impl : 1 ≤ L := by omega
  have hd : 4000000 ≤ c ^ 2 := by nlinarith
  have h1 : L + c ^ 2 + 1 ≤ 2 * c ^ 2 * L := by nlinarith [Nat.mul_le_mul hd hL1Impl]
  have h2 : c + 1 ≤ c ^ 6 * L := by
    have h5 : 2 ≤ c ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) c)
    have h6Impl : 2 * c ≤ c ^ 6 := by rw [pow_succ]; exact Nat.mul_le_mul_right c h5
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hL1Impl)
  have h3 : 16001 ≤ c ^ 3 := by nlinarith
  calc 8000 * c ^ 3 * a * (L + c ^ 2 + 1) + c + 1
      ≤ 8000 * c ^ 3 * c * (2 * c ^ 2 * L) + c ^ 6 * L := by rw [add_assoc]; gcongr
    _ = 16000 * (c ^ 6 * L) + c ^ 6 * L := by ring
    _ ≤ c ^ 3 * (c ^ 6 * L) := by nlinarith
    _ = c ^ 9 * L := by ring

private theorem sizeBound_37 {N c M : ℕ} (m : ℕ) (hc : 1 ≤ c) (hNM : N + 1 ≤ M)
    (hN : N + c + 1 ≤ 2 ^ N) :
    (2 * (m + 1) * size (N + c) + 2) ^ 2 ^ 2 ^ N ≤ (m + 2) ^ size M := by
  unfold size
  generalize hT : 2 ^ (N + c) = T
  have hT2Impl : 2 ≤ T := hT ▸ Nat.one_lt_two_pow (by omega)
  have hbase : 2 * (m + 1) * 2 ^ T + 2 ≤ (m + 2) ^ (T + 2) := by
    have h1 : 2 ^ T ≤ (m + 2) ^ T := Nat.pow_le_pow_left (by omega) T
    have h2 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    have h3 : 2 * (m + 1) * 2 ^ T + 2 ≤ 2 ^ T * (m + 2) ^ 2 := by
      have e : 2 ^ T * (m + 2) ^ 2 = 2 * (m + 1) * 2 ^ T + 2 ^ T * (m * m + 2 * m + 2) := by ring
      rw [e]
      exact Nat.add_le_add_left (Nat.mul_le_mul h2 (Nat.le_add_left 2 _)) _
    rw [pow_add]
    exact h3.trans (Nat.mul_le_mul_right _ h1)
  have hT' : T + 2 ≤ 2 ^ 2 ^ N :=
    calc T + 2 ≤ 2 * T := by omega
      _ = 2 ^ (N + c + 1) := by rw [← hT, pow_succ, mul_comm]
      _ ≤ 2 ^ 2 ^ N := Nat.pow_le_pow_right two_pos hN
  have hexpImpl : (T + 2) * 2 ^ 2 ^ N ≤ 2 ^ 2 ^ M :=
    calc (T + 2) * 2 ^ 2 ^ N ≤ 2 ^ 2 ^ N * 2 ^ 2 ^ N := Nat.mul_le_mul_right _ hT'
      _ = 2 ^ 2 ^ (N + 1) := by rw [← pow_add, pow_succ, mul_two]
      _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hNM)
  calc (2 * (m + 1) * 2 ^ T + 2) ^ 2 ^ 2 ^ N ≤ ((m + 2) ^ (T + 2)) ^ 2 ^ 2 ^ N :=
        Nat.pow_le_pow_left hbase _
    _ = (m + 2) ^ ((T + 2) * 2 ^ 2 ^ N) := by rw [← pow_mul]
    _ ≤ (m + 2) ^ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by omega) hexpImpl

private theorem sizeBound_47 {N c M : ℕ} (m a : ℕ) (hNM : N ≤ M) (ha : a + N + 4 ≤ 2 ^ N)
    (hN : N + c + 1 ≤ 2 ^ N) :
    2 * m * size (N + c) * (1 + a * 2 ^ (N + 2)) ≤ (m + 2) ^ size M := by
  unfold size
  have cardInProof_125 : 2 ^ N ≤ 2 ^ (N + c) := Nat.pow_le_pow_right two_pos (by omega)
  generalize hT : 2 ^ (N + c) = T at cardInProof_125
  have h1 : 1 + a * 2 ^ (N + 2) ≤ 2 ^ (a + N + 2) := by
    have ha2Impl : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    have hp : 1 ≤ 2 ^ (N + 2) := Nat.one_le_two_pow
    calc 1 + a * 2 ^ (N + 2) ≤ (a + 1) * 2 ^ (N + 2) := by rw [add_mul, one_mul]; omega
      _ ≤ 2 ^ a * 2 ^ (N + 2) := Nat.mul_le_mul_right _ ha2Impl
      _ = 2 ^ (a + N + 2) := by rw [← pow_add, add_assoc]
  have hexpImpl : T + a + N + 4 ≤ 2 ^ 2 ^ M :=
    calc T + a + N + 4 ≤ 2 * T := by omega
      _ = 2 ^ (N + c + 1) := by rw [← hT, pow_succ, mul_comm]
      _ ≤ 2 ^ 2 ^ N := Nat.pow_le_pow_right two_pos hN
      _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hNM)
  calc 2 * m * 2 ^ T * (1 + a * 2 ^ (N + 2)) ≤ 2 * m * 2 ^ T * 2 ^ (a + N + 2) := by gcongr
    _ = m * 2 ^ (T + a + N + 3) := by ring
    _ ≤ (m + 2) * (m + 2) ^ (T + a + N + 3) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = (m + 2) ^ (T + a + N + 4) := by ring
    _ ≤ (m + 2) ^ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by omega) hexpImpl

/-! The steps of `oneDim` as separate theorems (same tactics, unchanged statement of `oneDim`): checked
as one declaration, its proof term exhausts the reduction budget of some independent kernels (con-leche,
con-ron: "fuel exhausted: whnfCore"); checked step by step, it does not. -/

theorem oneDim_e1 (a L m X : ℕ) (J : ℝ) (ha : 0 < a) (hL : a ≤ L) (hX : 2 ≤ X)
  (hJImpl : ↑((m + 2) ^ size (dimInProof a 9 * L)) * Real.log ↑X ≤ J) (N : ℕ)
  (hN : One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2) = N) (hN1 : N + dimInProof a 1 + 1 ≤ dimInProof a 9 * L) :
  0 < 1000 * (a + 1) := by
  omega

theorem oneDim_e12 (a L m X : ℕ) (J : ℝ) (ha : 0 < a) (hL : a ≤ L) (hX : 2 ≤ X)
  (hJImpl : ↑((m + 2) ^ size (dimInProof a 9 * L)) * Real.log ↑X ≤ J) (N : ℕ)
  (hN : One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2) = N) (hN1 : N + dimInProof a 1 + 1 ≤ dimInProof a 9 * L)
  (hc1 : 1 ≤ dimInProof a 1) (hcc : dimInProof a 1 + a + 6 ≤ dimInProof a 2) (h2 : L + dimInProof a 2 ≤ N) : 4 ≤ N := by
  omega

theorem oneDim_e16 (a L m X : ℕ) (J : ℝ) (ha : 0 < a) (hL : a ≤ L) (hX : 2 ≤ X)
  (hJImpl : ↑((m + 2) ^ size (dimInProof a 9 * L)) * Real.log ↑X ≤ J) (N : ℕ)
  (hN : One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2) = N) (hN1 : N + dimInProof a 1 + 1 ≤ dimInProof a 9 * L)
  (hc1 : 1 ≤ dimInProof a 1) (hcc : dimInProof a 1 + a + 6 ≤ dimInProof a 2) (h2 : L + dimInProof a 2 ≤ N) (hbig : 3 * N ≤ 2 ^ N)
  (differentiableOnEqExp : 0 ≤ Real.log ↑X) : N + dimInProof a 1 ≤ dimInProof a 9 * L := by
  omega

theorem oneDim_e19 (a L m X : ℕ) (J : ℝ) (ha : 0 < a) (hL : a ≤ L) (hX : 2 ≤ X)
  (hJImpl : ↑((m + 2) ^ size (dimInProof a 9 * L)) * Real.log ↑X ≤ J) (N : ℕ)
  (hN : One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2) = N) (hN1 : N + dimInProof a 1 + 1 ≤ dimInProof a 9 * L)
  (hc1 : 1 ≤ dimInProof a 1) (hcc : dimInProof a 1 + a + 6 ≤ dimInProof a 2) (h2 : L + dimInProof a 2 ≤ N) (hbig : 3 * N ≤ 2 ^ N)
  (differentiableOnEqExp : 0 ≤ Real.log ↑X) : L ≤ L + dimInProof a 2 := by
  omega

theorem oneDim_e22 (a L m X : ℕ) (J : ℝ) (ha : 0 < a) (hL : a ≤ L) (hX : 2 ≤ X)
  (hJImpl : ↑((m + 2) ^ size (dimInProof a 9 * L)) * Real.log ↑X ≤ J) (N : ℕ)
  (hN : One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2) = N) (hN1 : N + dimInProof a 1 + 1 ≤ dimInProof a 9 * L)
  (hc1 : 1 ≤ dimInProof a 1) (hcc : dimInProof a 1 + a + 6 ≤ dimInProof a 2) (h2 : L + dimInProof a 2 ≤ N) (hbig : 3 * N ≤ 2 ^ N)
  (differentiableOnEqExp : 0 ≤ Real.log ↑X) :
  (((2 * (m + 1) * size (N + dimInProof a 1) + 2) ^ 2 ^ 2 ^ N : ℕ) : ℝ) ≤ (((m + 2) ^ size (dimInProof a 9 * L) : ℕ) : ℝ) := by
  exact_mod_cast sizeBound_37 m hc1 (by omega) (by omega)

theorem oneDim_gA (a : ℕ) (c : ℕ) (h2InProof_4 : 2 * c ≤ c ^ 2) (h6Impl : a + 6 ≤ c) : c + a + 6 ≤ c ^ 2 := by
  omega

theorem oneDim_gB (a L : ℕ) (hcc : dimInProof a 1 + a + 6 ≤ dimInProof a 2) (hK : 1 ≤ 10 ^ 12 * (2 * a + 1 + 1) ^ 3 * a) :
  L + dimInProof a 2 ≤ 10 ^ 12 * (2 * a + 1 + 1) ^ 3 * a * (L + dimInProof a 2 + 1) := by
  nlinarith

theorem oneDim_gC (m a N X : ℕ) (J s : ℝ) (differentiableOnEqExp : 0 ≤ Real.log ↑X) (hExpBound_9 : 1 / 2 < Real.log ↑X)
  (hBLeSubmoduleSystem : 2 * ↑m * s * (1 + ↑a * (2 ^ (N + 1) * 2)) * Real.log ↑X ≤ J) (hs : 0 ≤ s)
  (hP : 0 ≤ ↑m * s * (↑a * 2 ^ (N + 1))) : ↑m * s * (Real.log ↑X + ↑a * 2 ^ (N + 1)) ≤ J / 2 := by
  nlinarith

theorem oneDim_hcc (a : ℕ) : dimInProof a 1 + a + 6 ≤ dimInProof a 2 := by
  simp only [dimInProof, pow_one]
  generalize hc : 1000 * (a + 1) = c
  have h6Impl : a + 6 ≤ c := by omega
  have h2InProof_4 : 2 * c ≤ c ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right c (by omega)
  exact oneDim_gA a c h2InProof_4 h6Impl

theorem oneDim_h2 (a L N : ℕ) (ha : 0 < a) (hN : One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2) = N)
    (hcc : dimInProof a 1 + a + 6 ≤ dimInProof a 2) : L + dimInProof a 2 ≤ N := by
  rw [← hN]; unfold One.arithmeticOne_2
  have hK : 1 ≤ 10 ^ 12 * (2 * a + 1 + 1) ^ 3 * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact oneDim_gB a L hcc hK

theorem oneDim_b1 (a L m X : ℕ) (J : ℝ) (ha : 0 < a) (hL : a ≤ L) (hX : 2 ≤ X)
  (hJImpl : (((m + 2) ^ size (dimInProof a 9 * L) : ℕ) : ℝ) * Real.log X ≤ J) (N : ℕ)
  (hN : One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2) = N) (hN1 : N + dimInProof a 1 + 1 ≤ dimInProof a 9 * L)
  (hc1 : 1 ≤ dimInProof a 1) (hcc : dimInProof a 1 + a + 6 ≤ dimInProof a 2) (h2 : L + dimInProof a 2 ≤ N) (hbig : 3 * N ≤ 2 ^ N)
  (differentiableOnEqExp : 0 ≤ Real.log X) :
    (((2 * (m + 1) * size (N + dimInProof a 1) + 2) ^ 2 ^ 2 ^ N : ℕ) : ℝ) * Real.log X ≤ J :=
  le_trans (mul_le_mul_of_nonneg_right (oneDim_e22 a L m X J ha hL hX hJImpl N hN hN1 hc1 hcc h2 hbig differentiableOnEqExp) differentiableOnEqExp) hJImpl

theorem oneDim_b2 (a L m X : ℕ) (J : ℝ) (ha : 0 < a) (hL : a ≤ L) (hX : 2 ≤ X)
  (hJImpl : (((m + 2) ^ size (dimInProof a 9 * L) : ℕ) : ℝ) * Real.log X ≤ J) (N : ℕ)
  (hN : One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2) = N) (hN1 : N + dimInProof a 1 + 1 ≤ dimInProof a 9 * L)
  (hc1 : 1 ≤ dimInProof a 1) (hcc : dimInProof a 1 + a + 6 ≤ dimInProof a 2) (h2 : L + dimInProof a 2 ≤ N) (hbig : 3 * N ≤ 2 ^ N)
  (differentiableOnEqExp : 0 ≤ Real.log X) :
    ((m * size (N + dimInProof a 1) : ℕ) : ℝ) * (Real.log X + a * 2 ^ (N + 1)) ≤ J / 2 := by
  have hExpBound_9 : 1 / 2 < Real.log X := by
    have hZModEqLinearCombination : Real.log 2 ≤ Real.log X :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    linarith [Real.log_two_gt_d9]
  have hB : ((2 * m * size (N + dimInProof a 1) * (1 + a * 2 ^ (N + 2)) : ℕ) : ℝ) ≤
      (((m + 2) ^ size (dimInProof a 9 * L) : ℕ) : ℝ) := by
    exact_mod_cast sizeBound_47 m a (by omega) (by omega) (by omega)
  have hBLeSubmoduleSystem := le_trans (mul_le_mul_of_nonneg_right hB differentiableOnEqExp) hJImpl
  push_cast at hBLeSubmoduleSystem ⊢
  have hs : (0 : ℝ) ≤ (size (N + dimInProof a 1) : ℝ) := Nat.cast_nonneg _
  generalize (size (N + dimInProof a 1) : ℝ) = s at hBLeSubmoduleSystem hs ⊢
  rw [pow_succ (2 : ℝ) (N + 1)] at hBLeSubmoduleSystem
  have hP : (0 : ℝ) ≤ m * s * (a * 2 ^ (N + 1)) := by positivity
  exact oneDim_gC m a N X J s differentiableOnEqExp hExpBound_9 hBLeSubmoduleSystem hs hP

theorem oneDim : SizeDimCondition := by
  intro a L m X J ha hL hX hJImpl
  have hN1 := oneLeDim a L ha hL
  generalize hN : One.arithmeticOne_2 (2 * a + 1) a (L + dimInProof a 2) = N at hN1 ⊢
  have hc1 : 1 ≤ dimInProof a 1 := Nat.one_le_pow _ _ (oneDim_e1 a L m X J ha hL hX hJImpl N hN hN1)
  have hcc := oneDim_hcc a
  have h2 := oneDim_h2 a L N ha hN hcc
  have hbig : 3 * N ≤ 2 ^ N := mulLePow_32 (oneDim_e12 a L m X J ha hL hX hJImpl N hN hN1 hc1 hcc h2)
  have differentiableOnEqExp : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  exact ⟨oneDim_e16 a L m X J ha hL hX hJImpl N hN hN1 hc1 hcc h2 hbig differentiableOnEqExp, h2, (hL.trans Nat.lt_two_pow_self.le).trans
    (Nat.pow_le_pow_right two_pos (oneDim_e19 a L m X J ha hL hX hJImpl N hN hN1 hc1 hcc h2 hbig differentiableOnEqExp)), oneDim_b1 a L m X J ha hL hX hJImpl N hN hN1 hc1 hcc h2 hbig differentiableOnEqExp, oneDim_b2 a L m X J ha hL hX hJImpl N hN hN1 hc1 hcc h2 hbig differentiableOnEqExp⟩

end ArithmeticImpl.V.depthInProof
