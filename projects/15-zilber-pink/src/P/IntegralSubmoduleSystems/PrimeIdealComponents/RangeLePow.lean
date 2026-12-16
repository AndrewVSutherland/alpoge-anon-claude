module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.SumLeMul

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

variable {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem elimSplitEqSel (u : ℤ) (P N : ℕ) :
    matrixInProof_330 (elimSplit u P 1) 1 N = selImpl ℤ (fun _ : Fin 1 => ()) * monomialRow ((u, 1) : ℤ × ℤ) N := by
  ext r i
  have hb : elimSplit u P 1 = Polynomial.X - Polynomial.C u := by
    simp [elimSplit]
  have hr : (r : ℕ) = 0 := by omega
  simp only [matrixInProof_330, hb]
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hr, Polynomial.coeff_C_zero, Polynomial.eval_pow,
    Polynomial.eval_X]
  simp [Matrix.mul_apply, selImpl, monomialRow]

theorem selIdentity_12 (n : T.Sub Unit) : n.pow (Fin 1) = n.map (selImpl ℤ (fun _ : Fin 1 => ())) := by
  have hEF : selImpl ℤ (fun _ : Fin 1 => ()) * selImpl ℤ (fun _ : Unit => (0 : Fin 1)) = (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, selImpl]
  have hFE : selImpl ℤ (fun _ : Unit => (0 : Fin 1)) * selImpl ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, selImpl]
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity hEF hFE, SubmoduleSystem.Sub.powEqENNReal]
  simp

theorem mulBoundInProof_479 {P : ℕ} (hP : 0 < P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o) (G : IsLocalRingIdealCondition M) {N : ℕ} (hN : 1 ≤ N) (u : ℤ) :
    rankLeMinpoly b n E G N u 2 ≤ 2 * G.dg := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hrem := mulLeRel b hE hn hon hNLtE G u hP 1 k (s := 2) (by norm_num)
  have hC : n ∈ T.C Unit := T.L_le_C Unit hn
  have hFE : selImpl ℤ (fun _ : Unit => (0 : Fin 1)) * selImpl ℤ (fun _ : Fin 1 => ()) = (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, selImpl]
  have hlam : lam b n E G (k + 1) u 2 =
      (T.rel ((aevalEqRange b n E (G.S (k + 1))).map (matrixInProof_330 (elimSplit u P 1) 1 (k + 1)))
        (T.scale 2 (n.pow (Fin 1)))).toReal := by
    rw [elimSplitEqSel, ← SubmoduleSystem.Sub.hIdentity, selIdentity_12, ClosedSubmoduleSystem.mapMatrixEqUnits 2 _ hC,
      relIdentity_10 _ _ hFE]
    rfl
  unfold rankLeMinpoly
  rw [hlam]
  push_cast at hrem
  linarith

theorem rangeIdentity_295 (f : ℕ → ℝ) (a J : ℕ) :
    ∑ j ∈ Finset.range (a * J), f j = ∑ m ∈ Finset.range a, ∑ r : Fin J, f (m * J + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun r => f (a * J + r)) J]

theorem rangeLePow_34 {P : ℕ} (hP : P.Prime) (isIntegralInProof_181 : T.SubmoduleSystemSubCondition P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o) (G : IsLocalRingIdealCondition M) (v : ℤ) {K N i : ℕ}
    (hi : 1 ≤ i) (hILeK : i ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)),
      (rankLeMinpoly b n E G N (v + P * j) (2 ^ (i + 1)) - rankLeMinpoly b n E G N (v + P * j) (2 ^ i)) ≤ 2 ^ K * G.dg := by
  obtain ⟨J, hJImpl⟩ : ∃ J, J = 2 ^ (i - 1) := ⟨_, rfl⟩
  have hsplit : 2 ^ (K - 1) = 2 ^ (K - i) * J := by
    rw [hJImpl, ← pow_add]; congr 1; omega
  have hJEqVolume : J ≤ N := hJImpl ▸ le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hN
  have hZModIdentity_9 : 2 * J = 2 ^ i := by
    rw [hJImpl, ← pow_succ']; congr 1; omega
  have hw : (padicValNat P (factorialInProof_97 P J) : ℝ) ≤ (2 : ℝ) ^ i := by
    have h1 := (padicValNatEqZero hP J).1
    have h2 : padicValNat P (factorialInProof_97 P J) ≤ 2 ^ i := hZModIdentity_9 ▸ h1
    exact_mod_cast h2
  rw [hsplit, rangeIdentity_295]
  have hSumEqZero : ∀ m : ℕ, ∑ r : Fin J,
      (rankLeMinpoly b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ (i + 1)) -
        rankLeMinpoly b n E G N (v + P * ((m * J + (r : ℕ) : ℕ) : ℤ)) (2 ^ i)) ≤ 2 ^ i * G.dg := by
    intro m
    have h := sumLeMul_8 b hP isIntegralInProof_181 hE hn hon hNLtE G (v + P * ((m * J : ℕ) : ℤ)) J (N - J) hw
    rw [Nat.sub_add_cancel hJEqVolume] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun r _ => ?_) h
    have hptImpl : v + (P : ℤ) * ((m * J + (r : ℕ) : ℕ) : ℤ) = v + P * ((m * J : ℕ) : ℤ) + P * ((r : ℕ) : ℤ) := by
      push_cast; ring
    rw [hptImpl, pow_succ']
  calc _ ≤ ∑ m ∈ Finset.range (2 ^ (K - i)), (2 : ℝ) ^ i * G.dg := Finset.sum_le_sum fun m _ => hSumEqZero m
    _ = 2 ^ K * G.dg := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hILeK]

theorem rangeLePow_11 {P : ℕ} (hP : P.Prime) (isIntegralInProof_181 : T.SubmoduleSystemSubCondition P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o) (G : IsLocalRingIdealCondition M) (v : ℤ) {K N : ℕ}
    (hK : 1 ≤ K) (hN : 2 ^ (K - 1) ≤ N) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), rankLeMinpoly b n E G N (v + P * j) (2 ^ (K + 1)) ≤
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have key : ∀ m, m ≤ K → ∑ j ∈ Finset.range (2 ^ (K - 1)), rankLeMinpoly b n E G N (v + P * j) (2 ^ (m + 1)) ≤
      2 ^ (K - 1) * (2 * G.dg) + m * (2 ^ K * G.dg) := by
    intro m
    induction m with
    | zero =>
      intro _
      calc _ ≤ ∑ j ∈ Finset.range (2 ^ (K - 1)), 2 * G.dg :=
            Finset.sum_le_sum fun j _ => by
              simpa using mulBoundInProof_479 b hP.pos hE hn hon hNLtE G hN1 (v + P * j)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
    | succ m ih =>
      intro hm
      have hs := rangeLePow_34 b hP isIntegralInProof_181 hE hn hon hNLtE G v (i := m + 1) (by omega) hm hN
      have hsum : ∑ j ∈ Finset.range (2 ^ (K - 1)), rankLeMinpoly b n E G N (v + P * j) (2 ^ (m + 1 + 1)) =
          ∑ j ∈ Finset.range (2 ^ (K - 1)), rankLeMinpoly b n E G N (v + P * j) (2 ^ (m + 1)) +
          ∑ j ∈ Finset.range (2 ^ (K - 1)),
            (rankLeMinpoly b n E G N (v + P * j) (2 ^ (m + 1 + 1)) - rankLeMinpoly b n E G N (v + P * j) (2 ^ (m + 1))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      have := ih (by omega)
      push_cast
      linarith
  have hK2 : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have := key K le_rfl
  rw [hK2] at this
  linarith

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
