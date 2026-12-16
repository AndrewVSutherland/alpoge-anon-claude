module

public import P.EffectiveAbelianVarieties.TowerConstants.AckCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

open Finset

private lemma xLtPow_2 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma powLeAck_19 (t : ℕ) : 2 ^ ((t + 2) ^ 2) ≤ ack 26 t := by
  have h1 : (t + 2) ^ 2 ≤ ack 3 t := by
    have := ack_add_one_sq_lt_ack_add_three 0 t
    rw [ack_zero] at this
    simpa [add_assoc] using this
  have h2 : ∀ y, 2 ^ y ≤ ack 3 y := by
    intro y
    have hy : 0 < 2 ^ y := by positivity
    have h8Impl : 2 ^ (y + 3) = 8 * 2 ^ y := by rw [pow_add]; ring
    rw [ack_three, h8Impl]
    omega
  calc 2 ^ ((t + 2) ^ 2) ≤ ack 3 (ack 3 t) := (h2 _).trans (ack_mono_right 3 h1)
    _ ≤ ack (max 3 3 + 2) t := (ack_ack_lt_ack_max_add_two 3 3 t).le
    _ ≤ ack 26 t := ack_mono_left t (by norm_num)

private lemma ackBound_54 {x j t : ℕ} (ht : t ≤ ack 27 (x + j)) :
    ack 26 t ≤ ack 27 (x + (j + 1)) :=
  calc ack 26 t ≤ ack 26 (ack 27 (x + j)) := ack_mono_right 26 ht
    _ = ack 27 (x + (j + 1)) := (ack_succ_succ 26 (x + j)).symm

private lemma cLeAck {x j₁ j₂ k a b c : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k)
    (hc : ∀ t, a ≤ t → b ≤ t → c ≤ 2 ^ ((t + 2) ^ 2)) : c ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact (hc _ (ha.trans (ack_mono_right 27 (by omega)))
    (hb.trans (ack_mono_right 27 (by omega)))).trans
    ((powLeAck_19 _).trans (ackBound_54 le_rfl))

private lemma powBoundInProof_1241 {a b t : ℕ} (ha : a ≤ t) (hb : b ≤ t) :
    a ^ b ≤ 2 ^ ((t + 2) ^ 2) :=
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left (xLtPow_2 a).le b
    _ = 2 ^ (a * b) := (pow_mul 2 a b).symm
    _ ≤ 2 ^ ((t + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma addLeAck_6 {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a + b ≤ ack 27 (x + k) :=
  cLeAck ha hb h₁ h₂ fun t ha hb =>
    (show a + b ≤ (t + 2) ^ 2 by nlinarith).trans (xLtPow_2 _).le

private lemma mulLeAck_4 {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a * b ≤ ack 27 (x + k) :=
  cLeAck ha hb h₁ h₂ fun t ha hb =>
    (show a * b ≤ (t + 2) ^ 2 by nlinarith [Nat.mul_le_mul ha hb]).trans
      (xLtPow_2 _).le

private lemma powLeAck_8 {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a ^ b ≤ ack 27 (x + k) :=
  cLeAck ha hb h₁ h₂ fun _ ha hb => powBoundInProof_1241 ha hb

private lemma factorialLeAck_2 {x j k a : ℕ} (ha : a ≤ ack 27 (x + j)) (h : j < k) :
    a.factorial ≤ ack 27 (x + k) :=
  cLeAck ha ha h h fun _ ha _ => (Nat.factorial_le_pow a).trans (powBoundInProof_1241 ha ha)

private lemma aLeAck_2 {x j k r a u : ℕ} (hr : r ≤ 26) (ha : a ≤ ack r u)
    (hu : u ≤ ack 27 (x + j)) (h : j < k) : a ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ha.trans ((ack_le_ack hr le_rfl).trans
    (ackBound_54 (hu.trans (ack_mono_right 27 (by omega)))))

private lemma aLeAck {x a : ℕ} (ha : a ≤ x + 27) : a ≤ ack 27 (x + 0) := by
  have := add_lt_ack 27 x
  rw [add_zero]
  omega

private lemma aLeAck_3 {x j a : ℕ} (ha : a ≤ ack 27 (x + j)) (hj : j ≤ 27) :
    a ≤ ack 40 x :=
  calc a ≤ ack 27 (ack 27 x) :=
        ha.trans (ack_mono_right 27 (by have := add_lt_ack 27 x; omega))
    _ ≤ ack (max 27 27 + 2) x := (ack_ack_lt_ack_max_add_two 27 27 x).le
    _ ≤ ack 40 x := ack_mono_left x (by norm_num)

private lemma logFactorialFactorial (D d : ℕ) :
    |logFactorial D d| ≤ ((D * d * (D + D.factorial) : ℕ) : ℝ) := by
  unfold logFactorial
  have h1 := Real.log_natCast_nonneg D
  have h2 := Real.log_natCast_nonneg D.factorial
  have h3 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D)
  have h4 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D.factorial)
  rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma logFactorialLeFactorial {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {g M d' A K : ℕ}
    (hN : N g M ≤ K) (hδ : δ g M ≤ K) (hb : 1 ≤ b g M * A) (hA : A ≤ K) :
    ⌈logFactorial_2 N δ b g M d'⌉₊ ≤ d' * (K * K.factorial ^ (4 * g) + K) := by
  apply Nat.ceil_le.mpr
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h
      simp at hb
      linarith
    · exact h
  have hA1' : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hA0Impl : (0 : ℝ) < A := by linarith
  have hb0Impl : 0 < b g M := by
    by_contra! h
    nlinarith
  have hinv : 1 / (A : ℝ) ≤ b g M := by rw [div_le_iff₀ hA0Impl]; linarith
  have hu1 : 1 / (A : ℝ) ≤ 1 := by rw [div_le_one hA0Impl]; exact hA1'
  have hu0 : 0 < 1 / (A : ℝ) := by positivity
  have hsq : 1 / (A : ℝ) ≤ Real.sqrt (b g M) := by
    by_contra! h
    nlinarith [Real.sq_sqrt hb0Impl.le, Real.sqrt_nonneg (b g M)]
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ g := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hp : 1 / (A : ℝ) ≤ (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    hsq.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hpi)
  have hLogEqLogNonneg_2 : -Real.log A ≤ Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) := by
    have := Real.log_le_log hu0 hp
    rwa [one_div, Real.log_inv] at this
  have hLogLeAdd_3 : Real.log A ≤ K :=
    (Real.log_le_self hA0Impl.le).trans (by exact_mod_cast hA)
  have hLogBound_38 : Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) ≤
      ((K * K.factorial ^ (4 * g) : ℕ) : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr
      (Nat.mul_le_mul hN (Nat.pow_le_pow_left (Nat.factorial_le hδ) _)))
  unfold logFactorial_2
  calc (d' : ℝ) * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))
      ≤ d' * (((K * K.factorial ^ (4 * g) : ℕ) : ℝ) + K) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = ((d' * (K * K.factorial ^ (4 * g) + K) : ℕ) : ℝ) := by push_cast; ring

theorem ackCondition_8 : AckCondition_16 := by
  intro r M₁ C₁ L₁ L₂ R N δ b hr hAckBound_5 hAckBound_2 hAckBound_3 hAckBound_4 hAckBound bN powBoundInProof_293 bbImpl g n d
  unfold ackInProof_2 at hAckBound_5 hAckBound_2 hAckBound_3 hAckBound_4 hAckBound bN powBoundInProof_293 bbImpl
  dsimp only [subalgebraRange]
  set x := g + n + d + 5 with hx
  set M := 8 * (M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g))) with hM
  set D := factorialInProof_49 M g d with hD
  set K := ack 26 (g + M + 5) with hK
  set Q := ack 26 (g + n + M + D * d + 5) with hQ
  have hsum : ∑ d' ∈ range (D * d + 1), (C₁ g n M d' + ⌈logFactorial_2 N δ b g M d'⌉₊) ≤
      (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
    calc _ ≤ (range (D * d + 1)).card • (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun d' hd' => ?_
          have hMulEqLtSuccIff : d' ≤ D * d := Nat.lt_succ_iff.mp (mem_range.mp hd')
          refine Nat.add_le_add ((hAckBound_2 g n M d').trans (ack_le_ack hr (by omega))) ?_
          exact (logFactorialLeFactorial ((bN g M).trans (ack_le_ack hr le_rfl))
            ((powBoundInProof_293 g M).trans (ack_le_ack hr le_rfl)) (bbImpl g M) (ack_le_ack hr le_rfl)).trans
            (Nat.mul_le_mul_right _ hMulEqLtSuccIff)
      _ = _ := by rw [card_range, smul_eq_mul]
  have hε : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hRealEqTrue : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |logFactorial D d| +
      ∑ d' ∈ range (D * d + 1), ((C₁ g n M d' + ⌈logFactorial_2 N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
      (((g + 1) * (D * d * (D + D.factorial)) +
        (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
    have h1 : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |logFactorial D d| ≤
        ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) :=
      mul_le_mul (by linarith) (logFactorialFactorial D d) (abs_nonneg _) (by positivity)
    have h2 : ∑ d' ∈ range (D * d + 1),
        ((C₁ g n M d' + ⌈logFactorial_2 N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
        (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hsum
    calc _ ≤ ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) +
          (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) :=
          add_le_add h1 h2
      _ = _ := by push_cast; ring
  refine Nat.ceil_le.mpr (hRealEqTrue.trans (Nat.cast_le.mpr (aLeAck_3 (j := 20) ?_ (by norm_num))))
  have hg : g ≤ ack 27 (x + 0) := aLeAck (by omega)
  have hn : n ≤ ack 27 (x + 0) := aLeAck (by omega)
  have hd : d ≤ ack 27 (x + 0) := aLeAck (by omega)
  have h1 : 1 ≤ ack 27 (x + 0) := aLeAck (by omega)
  have h2 : 2 ≤ ack 27 (x + 0) := aLeAck (by omega)
  have h4 : 4 ≤ ack 27 (x + 0) := aLeAck (by omega)
  have h5 : 5 ≤ ack 27 (x + 0) := aLeAck (by omega)
  have h8Impl : 8 ≤ ack 27 (x + 0) := aLeAck (by omega)
  have hM₁ : M₁ g n ≤ ack 27 (x + 1) :=
    aLeAck_2 hr (hAckBound_5 g n) (aLeAck (by omega)) (by norm_num)
  have hL₁ : L₁ g ≤ ack 27 (x + 1) :=
    aLeAck_2 hr (hAckBound_3 g) (aLeAck (by omega)) (by norm_num)
  have hL₂ : L₂ g ≤ ack 27 (x + 1) :=
    aLeAck_2 hr (hAckBound_4 g) (aLeAck (by omega)) (by norm_num)
  have hR : R g ≤ ack 27 (x + 1) :=
    aLeAck_2 hr (hAckBound g) (aLeAck (by omega)) (by norm_num)
  have hP : L₁ g * L₂ g * R g ≤ ack 27 (x + 3) :=
    mulLeAck_4 (mulLeAck_4 hL₁ hL₂ (j₁ := 1) (j₂ := 1) (k := 2) (by norm_num) (by norm_num)) hR
      (by norm_num) (by norm_num)
  have logHeightInProof_11 : L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g) ≤ ack 27 (x + 4) :=
    mulLeAck_4 hP hP (by norm_num) (by norm_num)
  have hOneBound_23 : M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g)) ≤ ack 27 (x + 5) :=
    mulLeAck_4 hM₁ logHeightInProof_11 (by norm_num) (by norm_num)
  have hMb : M ≤ ack 27 (x + 6) := mulLeAck_4 h8Impl hOneBound_23 (by norm_num) (by norm_num)
  have hM2 : M ^ 2 ≤ ack 27 (x + 7) := powLeAck_8 hMb h2 (by norm_num) (by norm_num)
  have hAckIdentity : 4 * M ^ 2 ≤ ack 27 (x + 8) := mulLeAck_4 h4 hM2 (by norm_num) (by norm_num)
  have h2g : 2 * g ≤ ack 27 (x + 1) := mulLeAck_4 h2 hg (by norm_num) (by norm_num)
  have hAevalEqPow : (4 * M ^ 2) ^ (2 * g) ≤ ack 27 (x + 9) :=
    powLeAck_8 hAckIdentity h2g (by norm_num) (by norm_num)
  have hfac : ((4 * M ^ 2) ^ (2 * g)).factorial ≤ ack 27 (x + 10) :=
    factorialLeAck_2 hAevalEqPow (by norm_num)
  have hMulBound_28 : d * (4 * M ^ 2) ≤ ack 27 (x + 9) := mulLeAck_4 hd hAckIdentity (by norm_num) (by norm_num)
  have hprodImpl : ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) ≤ ack 27 (x + 11) :=
    mulLeAck_4 hfac hMulBound_28 (by norm_num) (by norm_num)
  have hDb : D ≤ ack 27 (x + 12) := by
    rw [hD, factorialInProof_49]
    exact addLeAck_6 hprodImpl hAckIdentity (by norm_num) (by norm_num)
  have hDd : D * d ≤ ack 27 (x + 13) := mulLeAck_4 hDb hd (by norm_num) (by norm_num)
  have hGLeM : g + M ≤ ack 27 (x + 7) := addLeAck_6 hg hMb (by norm_num) (by norm_num)
  have hAckIdentity_3 : g + M + 5 ≤ ack 27 (x + 8) := addLeAck_6 hGLeM h5 (by norm_num) (by norm_num)
  have aevalPderiv_5 : K ≤ ack 27 (x + 9) := aLeAck_2 le_rfl le_rfl hAckIdentity_3 (by norm_num)
  have hKf : K.factorial ≤ ack 27 (x + 10) := factorialLeAck_2 aevalPderiv_5 (by norm_num)
  have hAckIdentity_2 : 4 * g ≤ ack 27 (x + 1) := mulLeAck_4 h4 hg (by norm_num) (by norm_num)
  have hKpImpl : K.factorial ^ (4 * g) ≤ ack 27 (x + 11) :=
    powLeAck_8 hKf hAckIdentity_2 (by norm_num) (by norm_num)
  have hKInclusion : K * K.factorial ^ (4 * g) ≤ ack 27 (x + 12) :=
    mulLeAck_4 aevalPderiv_5 hKpImpl (by norm_num) (by norm_num)
  have hKK' : K * K.factorial ^ (4 * g) + K ≤ ack 27 (x + 13) :=
    addLeAck_6 hKInclusion aevalPderiv_5 (by norm_num) (by norm_num)
  have hFactorialIdentity_21 : D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 14) :=
    mulLeAck_4 hDd hKK' (by norm_num) (by norm_num)
  have hgn : g + n ≤ ack 27 (x + 1) := addLeAck_6 hg hn (by norm_num) (by norm_num)
  have hAckIdentity_6 : g + n + M ≤ ack 27 (x + 7) := addLeAck_6 hgn hMb (by norm_num) (by norm_num)
  have hAckIdentity_5 : g + n + M + D * d ≤ ack 27 (x + 14) :=
    addLeAck_6 hAckIdentity_6 hDd (by norm_num) (by norm_num)
  have hAckIdentity_4 : g + n + M + D * d + 5 ≤ ack 27 (x + 15) :=
    addLeAck_6 hAckIdentity_5 h5 (by norm_num) (by norm_num)
  have hQb : Q ≤ ack 27 (x + 16) := aLeAck_2 le_rfl le_rfl hAckIdentity_4 (by norm_num)
  have htermImpl : Q + D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 17) :=
    addLeAck_6 hQb hFactorialIdentity_21 (by norm_num) (by norm_num)
  have hFinrankEqOneLePow : D * d + 1 ≤ ack 27 (x + 14) := addLeAck_6 hDd h1 (by norm_num) (by norm_num)
  have hS : (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) ≤ ack 27 (x + 18) :=
    mulLeAck_4 hFinrankEqOneLePow htermImpl (by norm_num) (by norm_num)
  have hDf : D.factorial ≤ ack 27 (x + 13) := factorialLeAck_2 hDb (by norm_num)
  have hFactorialIdentity_24 : D + D.factorial ≤ ack 27 (x + 14) := addLeAck_6 hDb hDf (by norm_num) (by norm_num)
  have hdisc : D * d * (D + D.factorial) ≤ ack 27 (x + 15) :=
    mulLeAck_4 hDd hFactorialIdentity_24 (by norm_num) (by norm_num)
  have hg1 : g + 1 ≤ ack 27 (x + 1) := addLeAck_6 hg h1 (by norm_num) (by norm_num)
  have hFactorialIdentity_8 : (g + 1) * (D * d * (D + D.factorial)) ≤ ack 27 (x + 16) :=
    mulLeAck_4 hg1 hdisc (by norm_num) (by norm_num)
  exact addLeAck_6 hFactorialIdentity_8 hS (by norm_num) (by norm_num)

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
