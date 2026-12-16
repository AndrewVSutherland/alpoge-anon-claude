import P.NumberFieldHouses.EffectiveCurveHeights.Factorial

namespace Arithmetic.IntegralPoints.AllDegrees
open D NumberField Polynomial

def factorialInProof_39 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

private theorem logLeFactorial_3 {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ factorialInProof_39 a N d * (1 + L) := by
  set Q : ℕ := (N + 1) * (N + 2) * (a * N + 1) ^ 2 with hQEqAdd
  set e : ℕ := N * (N + 1) with hedef
  have hF0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hAevalGtElim : (0 : ℝ) < Q := by rw [hQEqAdd]; positivity
  have hK0 : (0 : ℝ) < ((N.factorial * Q ^ e : ℕ) : ℝ) := by push_cast; positivity
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e := by
    refine max_le ?_ hx
    have hK1 : (1 : ℝ) ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos N) (by positivity))
    exact one_le_mul_of_one_le_of_one_le hK1 hE
  have h2 : Real.log (max 1 x) ≤ Real.log N.factorial + e * Real.log Q + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log N.factorial + e * Real.log Q + e * L := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hF0.ne' (by positivity),
            Real.log_pow, Real.log_pow, Real.log_exp]
  have differentiableOnEqExp : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ n := fun n => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hfac : Real.log N.factorial ≤ (N : ℝ) * N := by
    have hle : N.factorial ≤ (N + 1) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
    calc Real.log N.factorial ≤ Real.log (((N + 1) ^ N : ℕ) : ℝ) :=
          Real.log_le_log hF0 (by exact_mod_cast hle)
      _ = N * Real.log ((N : ℝ) + 1) := by push_cast; rw [Real.log_pow]
      _ ≤ N * N := mul_le_mul_of_nonneg_left (differentiableOnEqExp N) (Nat.cast_nonneg N)
  have hleInProof : Real.log Q ≤ 2 * (a : ℝ) * N + 2 * N + 1 := by
    have h3 := differentiableOnEqExp N
    have h4 := differentiableOnEqExp (N + 1)
    have h5 := differentiableOnEqExp (a * N)
    rw [hQEqAdd]
    push_cast at h4 h5 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have h4Impl : Real.log ((N : ℝ) + 2) ≤ N + 1 := by
      rw [show (N : ℝ) + 2 = N + 1 + 1 by ring]
      exact h4
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hA : Real.log N.factorial + e * Real.log Q ≤
      (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have := mul_le_mul_of_nonneg_left hleInProof he0
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hHedefIdentity : (e : ℝ) = N * (N + 1) := by rw [hedef]; push_cast; ring
  have hcrImpl : (factorialInProof_39 a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [hHedefIdentity]
    unfold factorialInProof_39
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have germInProof_15 : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have h6Impl : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [hcrImpl]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 germInProof_15) hL]

theorem factorialInProof_64 : NumberFieldFinrankCondition_35 factorialInProof_39 := by
  intro a N d F _ _ _ G H L hL hG hHN coeffInProof_60 logMax_19 hHL m
  have monicInProof_33 : G.Monic := hG.monic
  have encodeInProof_9 : G.natDegree = N := hG.deg
  have hs1 : (1 : ℝ) ≤ ((a * N + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hE1 : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hCoeffMemSubring : ∀ k, supportHouse (G.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    supportHouseLeExp_4 _ (hG.coeffLeNatDegree_2 k) (logMax_19 k)
  have hHc : ∀ k, supportHouse (H.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    supportHouseLeExp_4 _ (coeffInProof_60 k) (hHL k)
  obtain ⟨B, hBdefImpl⟩ : ∃ B : ℝ, B = 1 + ∑ k ∈ Finset.range (N + 1), supportHouse (G.coeff k) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hBdefImpl]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => supportHouseNonneg _)
  have hBle : B ≤ 1 + (N + 1) * (((a * N + 1) ^ 2 : ℕ) * Real.exp L) := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k _ => hCoeffMemSubring k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h ⊢
    rw [hBdefImpl]
    linarith
  have hM : ∀ i j, supportHouse
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' monicInProof_33).basis (AdjoinRoot.root G) i j) ≤ B := by
    intro i j
    rw [hBdefImpl, ← encodeInProof_9]
    exact supportHouseLeRange G monicInProof_33 i j
  have hcard : Fintype.card (Fin (AdjoinRoot.powerBasis' monicInProof_33).dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, encodeInProof_9]
  have hP : ∀ i j, supportHouse
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' monicInProof_33).basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k := by
    intro i j
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hHN), Matrix.sum_apply]
    refine (supportHouseBound_3 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (supportHouseBound _ _).trans (mul_le_mul (hHc k) ?_ (supportHouseNonneg _) (by positivity))
    have h := supportHouseLeCard_3 _ hB0 hM k i j
    rwa [hcard] at h
  have hdetImpl : supportHouse (mvPolynomialInProof_112 G H) ≤ N.factorial *
      (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := by
    have h := supportHouseLeCard_2 _ hP
    rw [hcard, ← Algebra.norm_eq_matrix_det] at h
    exact h
  have hsum := rangeLePow_6 N hs1 hE1 hB0 hBle
  refine logLeFactorial_3 a N d hL ?_
  calc house (((mvPolynomialInProof_112 G H).coeff m : 𝓞 F) : F) ≤ supportHouse (mvPolynomialInProof_112 G H) := houseLeSupportHouse _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := hdetImpl
    _ ≤ N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        congr 1
        norm_cast

end Arithmetic.IntegralPoints.AllDegrees
