module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private def cexpInProof_5 (τ : Matrix (Fin g) (Fin g) ℂ) (u w : Fin g → ℂ) : ℂ :=
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ w))

private def cexpInProof_14 (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, cexpInProof_5 τ ((fun j => (n j : ℂ)) + α) w

private lemma cexpIdentity_12 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M) :
    expInProof_2 M τ z c = cexpInProof_14 τ (fun j => ((c.1 j : ℕ) : ℂ) / M)
      (z + fun j => ((c.2 j : ℕ) : ℂ) / M) := rfl

private lemma dotProductMulVecDotProductCommEq {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u P : Fin g → ℂ) : P ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ P := by
  rw [dotProduct_mulVec, dotProduct_comm (P ᵥ* τ), ← mulVec_transpose, hτ.eq]

private lemma cexpEqExp_10 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α P w : Fin g → ℂ) :
    cexpInProof_14 τ (α + P) w =
      exp (Real.pi * I * (P ⬝ᵥ τ *ᵥ P) + 2 * Real.pi * I * (P ⬝ᵥ w)) *
        cexpInProof_14 τ α (w + τ *ᵥ P) := by
  unfold cexpInProof_14
  rw [← tsum_mul_left]
  congr 1
  funext n
  rw [← add_assoc]
  unfold cexpInProof_5
  rw [← exp_add]
  congr 1
  generalize (fun j => (n j : ℂ)) + α = u
  simp only [add_dotProduct, dotProduct_add, mulVec_add]
  rw [dotProductMulVecDotProductCommEq hτ u P]
  ring

private lemma cexpIdentity_11 (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ)
    (k : Fin g → ℤ) :
    cexpInProof_14 τ (α + fun j => (k j : ℂ)) w = cexpInProof_14 τ α w := by
  unfold cexpInProof_14
  refine Eq.trans ?_ ((Equiv.addRight k).tsum_eq _)
  congr 1
  funext n
  refine congrArg (fun u => cexpInProof_5 τ u w) ?_
  funext j
  simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
  ring

private lemma cexpEqExp_9 (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ)
    (l : Fin g → ℤ) :
    cexpInProof_14 τ α (w + fun j => (l j : ℂ)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (l j : ℂ))) * cexpInProof_14 τ α w := by
  unfold cexpInProof_14
  rw [← tsum_mul_left]
  congr 1
  funext n
  unfold cexpInProof_5
  have hn : ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (l j : ℂ)) = ((n ⬝ᵥ l : ℤ) : ℂ) := by
    simp [dotProduct]
  have hu : ((fun j => (n j : ℂ)) + α) ⬝ᵥ (fun j => (l j : ℂ)) =
      ((n ⬝ᵥ l : ℤ) : ℂ) + α ⬝ᵥ fun j => (l j : ℂ) := by
    rw [add_dotProduct, hn]
  rw [dotProduct_add, hu, ← exp_add]
  have key : Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ τ *ᵥ ((fun j => (n j : ℂ)) + α)) +
        2 * Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ w +
          (((n ⬝ᵥ l : ℤ) : ℂ) + α ⬝ᵥ fun j => (l j : ℂ))) =
      (2 * Real.pi * I * (α ⬝ᵥ fun j => (l j : ℂ)) +
        (Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ τ *ᵥ ((fun j => (n j : ℂ)) + α)) +
          2 * Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ w))) +
        ((n ⬝ᵥ l : ℤ) : ℂ) * (2 * Real.pi * I) := by
    ring
  rw [key, exp_add _ ((n ⬝ᵥ l : ℤ) * (2 * Real.pi * I)), exp_int_mul_two_pi_mul_I, mul_one]

private lemma addIdentity_398 {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (a x : ℕ) :
    (((a + K * x) % (N * K) : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) =
      (a : ℂ) / ((N * K : ℕ) : ℂ) + (x : ℂ) / N +
        (((-(((a + K * x) / (N * K) : ℕ) : ℤ)) : ℤ) : ℂ) := by
  have h := Nat.mod_add_div (a + K * x) (N * K)
  generalize (a + K * x) / (N * K) = q at h ⊢
  have hc : (((a + K * x) % (N * K) : ℕ) : ℂ) = a + K * x - (N * K : ℂ) * (q : ℂ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [hc, Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
  field_simp
  ring

private lemma addDivisibility_2 (N K a x : ℕ) :
    (K : ℤ) ∣ (a : ℤ) - (((a + K * x) % (N * K) : ℕ) : ℤ) := by
  have h := Nat.mod_add_div (a + K * x) (N * K)
  refine ⟨N * (((a + K * x) / (N * K) : ℕ) : ℤ) - x, ?_⟩
  have h' : (((a + K * x) % (N * K) : ℕ) : ℤ) +
      N * K * (((a + K * x) / (N * K) : ℕ) : ℤ) = a + K * x := by
    exact_mod_cast h
  linear_combination -h'

private def modLt_2 (N K : ℕ) (extInProof_15 : 0 < N * K) (c : CharZeroDerivationRankGermData g (N * K))
    (d : CharZeroDerivationRankGermData g N) : CharZeroDerivationRankGermData g (N * K) :=
  (fun j => ⟨((c.1 j : ℕ) + K * (d.1 j : ℕ)) % (N * K), Nat.mod_lt _ extInProof_15⟩,
    fun j => ⟨((c.2 j : ℕ) + K * (d.2 j : ℕ)) % (N * K), Nat.mod_lt _ extInProof_15⟩)

private lemma modLt_3 {N K : ℕ} (hN : 0 < N) (extInProof_15 : 0 < N * K)
    (c : CharZeroDerivationRankGermData g (N * K)) (d : CharZeroDerivationRankGermData g N) :
    ArithmeticAbelianHeightsCondition_10 (N * K) N c (modLt_2 N K extInProof_15 c d) := by
  intro j
  rw [Nat.mul_div_cancel_left K hN]
  exact ⟨addDivisibility_2 N K _ _, addDivisibility_2 N K _ _⟩

private lemma modLtNeZero {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (c : CharZeroDerivationRankGermData g (N * K))
    (d : CharZeroDerivationRankGermData g N)
    (hd : expInProof_2 N τ (τ *ᵥ (fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) +
      fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) d ≠ 0) :
    expInProof (N * K) τ (modLt_2 N K (Nat.mul_pos hN hK) c d) ≠ 0 := by
  set P : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) with hP
  set Q : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) with hQ
  set D : Fin g → ℂ := fun j => ((d.1 j : ℕ) : ℂ) / N with hD
  set E : Fin g → ℂ := fun j => ((d.2 j : ℕ) : ℂ) / N with hE
  set c' := modLt_2 N K (Nat.mul_pos hN hK) c d with hc'
  obtain ⟨k, hk⟩ : ∃ k : Fin g → ℤ,
      (fun j => ((c'.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) = P + D + fun j => (k j : ℂ) :=
    ⟨fun j => -(((c.1 j + K * d.1 j) / (N * K) : ℕ) : ℤ), by
      funext j
      exact addIdentity_398 hN hK _ _⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin g → ℤ,
      (fun j => ((c'.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) = Q + E + fun j => (l j : ℂ) :=
    ⟨fun j => -(((c.2 j + K * d.2 j) / (N * K) : ℕ) : ℤ), by
      funext j
      exact addIdentity_398 hN hK _ _⟩
  rw [cexpIdentity_12] at hd
  rw [expInProof, cexpIdentity_12, zero_add, hk, hl, cexpIdentity_11,
    cexpEqExp_9, add_comm P D, cexpEqExp_10 hτ,
    show Q + E + τ *ᵥ P = τ *ᵥ P + Q + E by abel]
  exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (exp_ne_zero _) hd)

theorem inlInrPosOfNeZero : ArithmeticAbelianHeightsCondition_180 := by
  intro periodPair g N M τ c hN hM hNM hτ
  obtain ⟨K, rfl⟩ := hNM
  have inlInr : 0 < N := by omega
  have hK0 : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
  obtain ⟨d, hd⟩ := Function.ne_iff.mp (periodPair g N τ
    (τ *ᵥ (fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) +
      fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) hN hτ)
  refine ⟨modLt_2 N K (Nat.mul_pos inlInr hK0) c d, modLt_3 inlInr _ c d,
    modLtNeZero inlInr hK0 hτ.1 c d ?_⟩
  simpa only [expInProof_9, Pi.zero_apply] using hd

end Arithmetic.AbelianHeights
