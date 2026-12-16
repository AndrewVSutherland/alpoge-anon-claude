module

public import P.VojtaSharpForm.JacobianHeightDescent.System

public section

namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition

namespace DimConditionCondition_3

theorem powBoundInProof_943 {M z D e t : ℕ} (hM : 2 ≤ M) (hz : z ≤ M ^ 2 ^ e) (hD : D ≤ 2 ^ 2 ^ t) :
    4 * z ^ D ≤ M ^ 2 ^ (e + 2 ^ t + 1) := by
  have hM1 : 1 ≤ M := by omega
  have h4 : 4 ≤ M ^ 2 := by nlinarith
  have hzDImpl : z ^ D ≤ M ^ 2 ^ (e + 2 ^ t) :=
    calc z ^ D ≤ (M ^ 2 ^ e) ^ D := Nat.pow_le_pow_left hz D
      _ = M ^ (2 ^ e * D) := (pow_mul M _ _).symm
      _ ≤ M ^ (2 ^ e * 2 ^ 2 ^ t) := Nat.pow_le_pow_right hM1 (Nat.mul_le_mul_left _ hD)
      _ = M ^ 2 ^ (e + 2 ^ t) := by rw [pow_add]
  have htwo : 2 ≤ 2 ^ (e + 2 ^ t) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (e + 2 ^ t) := Nat.pow_le_pow_right two_pos (by have := Nat.two_pow_pos t; omega)
  have hexpImpl : 2 + 2 ^ (e + 2 ^ t) ≤ 2 ^ (e + 2 ^ t + 1) := by rw [pow_succ]; omega
  calc 4 * z ^ D ≤ M ^ 2 * M ^ 2 ^ (e + 2 ^ t) := Nat.mul_le_mul h4 hzDImpl
    _ = M ^ (2 + 2 ^ (e + 2 ^ t)) := (pow_add M _ _).symm
    _ ≤ M ^ 2 ^ (e + 2 ^ t + 1) := Nat.pow_le_pow_right hM1 hexpImpl

theorem monotoneGtPow_3 (primeCharP : DimCondition_4) {a A L : ℕ} (hA : dimInProof a 3 ≤ A) (hL : 0 < L) {i j : ℕ} (hij : i ≤ j) :
    existsLogCard a A L i ≤ existsLogCard a A L j :=
  monotone_nat_of_le_succ (fun k => (primeCharP a A L k hA hL).2.1) hij

theorem addBound_593 (a A L m n : ℕ) : ∀ k, m + 1 ≤ sizeDim_4 a A L m n k
  | 0 => le_rfl
  | k + 1 => by
    have ih := addBound_593 a A L m n k
    have hs : size (A * (existsLogCard a A L (n - k) + dimInProof a 1)) ≠ 0 := by unfold size; positivity
    rw [sizeDim_4]
    calc m + 1 ≤ sizeDim_4 a A L m n k + 2 := by omega
      _ ≤ (sizeDim_4 a A L m n k + 2) ^ size (A * (existsLogCard a A L (n - k) + dimInProof a 1)) := Nat.le_self_pow hs _
      _ ≤ 2 * (sizeDim_4 a A L m n k + 2) ^ size (A * (existsLogCard a A L (n - k) + dimInProof a 1)) :=
        Nat.le_mul_of_pos_left _ two_pos

theorem addLePow_135 {a A L m n t : ℕ}
    (hD : ∀ k ≤ n, size (A * (existsLogCard a A L k + dimInProof a 1)) ≤ 2 ^ 2 ^ t) :
    ∀ k ≤ n, sizeDim_4 a A L m n k + 2 ≤ (m + 2) ^ 2 ^ (1 + k * (2 ^ t + 1))
  | 0, _ => by
    simp only [sizeDim_4, zero_mul, add_zero, pow_one]
    nlinarith
  | k + 1, hk => by
    have ih := addLePow_135 (m := m) hD k (by omega)
    have key := powBoundInProof_943 (M := m + 2) (by omega) ih (hD (n - k) (by omega))
    have hpos : 1 ≤ (sizeDim_4 a A L m n k + 2) ^ size (A * (existsLogCard a A L (n - k) + dimInProof a 1)) :=
      Nat.one_le_pow _ _ (by omega)
    have hsum : 1 + k * (2 ^ t + 1) + 2 ^ t + 1 = 1 + (k + 1) * (2 ^ t + 1) := by ring
    rw [sizeDim_4, ← hsum]
    calc 2 * (sizeDim_4 a A L m n k + 2) ^ size (A * (existsLogCard a A L (n - k) + dimInProof a 1)) + 2
        ≤ 4 * (sizeDim_4 a A L m n k + 2) ^ size (A * (existsLogCard a A L (n - k) + dimInProof a 1)) := by linarith
      _ ≤ _ := key

end DimConditionCondition_3

open DimConditionCondition_3 in
theorem hsizeSize : DimConditionCondition_3 := by
  intro primeCharP argumentInProof_4 a A L m n X J hA hL hX hn hJImpl i hi
  have hMatrixBound := argumentInProof_4 a A L n hA hL hn
  have hsize : ∀ k ≤ n, size (A * (existsLogCard a A L k + dimInProof a 1)) ≤ 2 ^ 2 ^ (A * (existsLogCard a A L n + dimInProof a 1)) :=
    fun k hk => by
      unfold size
      exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (monotoneGtPow_3 primeCharP hA hL hk) _)))
  have hc : 0 < dimInProof a 1 := by unfold dimInProof; positivity
  have hLogNonneg_2 : a + 2 ≤ dimInProof a 3 := by
    have : 1000 * (a + 1) ≤ dimInProof a 3 := Nat.le_self_pow (by norm_num) _
    omega
  have hLogLeAdd_5 : A ≤ A * (existsLogCard a A L n + dimInProof a 1) := Nat.le_mul_of_pos_right A (by omega)
  have hℓ : n + 2 ≤ 2 ^ (A * (existsLogCard a A L n + dimInProof a 1)) := by
    have := Nat.lt_two_pow_self (n := A * (existsLogCard a A L n + dimInProof a 1))
    omega
  have hexpImpl : 1 + (n - i + 1) * (2 ^ (A * (existsLogCard a A L n + dimInProof a 1)) + 1) ≤ 2 ^ (A ^ (2 * n + 2) * L) := by
    have h1 : n + 2 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self (n := n + 1)
    have h2 : n - i + 1 ≤ n + 1 := by omega
    calc 1 + (n - i + 1) * (2 ^ (A * (existsLogCard a A L n + dimInProof a 1)) + 1)
        ≤ 1 + (n + 1) * (2 ^ (A * (existsLogCard a A L n + dimInProof a 1)) + 1) := by gcongr
      _ ≤ (n + 2) * 2 ^ (A * (existsLogCard a A L n + dimInProof a 1)) := by nlinarith
      _ ≤ 2 ^ (n + 1) * 2 ^ (A * (existsLogCard a A L n + dimInProof a 1)) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (A * (existsLogCard a A L n + dimInProof a 1) + n + 1) := by ring
      _ ≤ 2 ^ (A ^ (2 * n + 2) * L) := Nat.pow_le_pow_right two_pos hMatrixBound
  have hlowImpl := addBound_593 a A L m n (n - i)
  refine ⟨by unfold matrixIdentity_3; omega, by unfold matrixIdentity_3; omega, ?_, ?_⟩
  · have hr := addLePow_135 (m := m) hsize (n - i) (by omega)
    have key := powBoundInProof_943 (M := m + 2) (by omega) hr (hsize i hi)
    have hN : 4 * (matrixIdentity_3 a A L m n i + 2) ^ size (A * (existsLogCard a A L i + dimInProof a 1)) ≤
        (m + 2) ^ size (A ^ (2 * n + 2) * L) := by
      refine key.trans (Nat.pow_le_pow_right (by omega) ?_)
      unfold size
      refine Nat.pow_le_pow_right two_pos (le_trans (le_of_eq ?_) hexpImpl)
      ring
    have differentiableOnEqExp : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    calc _ ≤ ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hN) differentiableOnEqExp
      _ ≤ J := hJImpl
  · intro hinImpl
    have hk : n - i = n - (i + 1) + 1 := by omega
    have hk2Impl : n - (n - (i + 1)) = i + 1 := by omega
    unfold matrixIdentity_3
    rw [hk, sizeDim_4, hk2Impl]

end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition
