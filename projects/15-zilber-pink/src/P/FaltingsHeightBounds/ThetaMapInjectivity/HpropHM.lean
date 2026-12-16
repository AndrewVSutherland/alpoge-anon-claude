module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition4
public import P.FaltingsHeightBounds.ThetaMapInjectivity.CexpIdentityTsumMulLeft

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem addLtMul_5 {a M s : ℕ} (ha : a < M) (hs : s < 2) : a + M * s < 2 * M := by
  interval_cases s <;> omega

private def isLtInProof_5 (M : ℕ) (a b : Fin g → ℕ) (ha : ∀ j, a j < M)
    (hb : ∀ j, b j < M) (c : CharZeroDerivationRankGermData g 2) : CharZeroDerivationRankGermData g (2 * M) :=
  (fun j => ⟨a j + M * (c.1 j : ℕ), addLtMul_5 (ha j) (c.1 j).isLt⟩,
    fun j => ⟨b j + M * (c.2 j : ℕ), addLtMul_5 (hb j) (c.2 j).isLt⟩)

private theorem addIdentity_743 (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm)
    (u α z γ : Fin g → ℂ) :
    Real.pi * I * ((u + α) ⬝ᵥ τ *ᵥ (u + α)) + 2 * Real.pi * I * ((u + α) ⬝ᵥ (z + γ)) =
      (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + γ))) +
      (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + τ *ᵥ α + γ))) := by
  have h1 : α ᵥ* τ = τ *ᵥ α := by rw [← vecMul_transpose, hτ.eq]
  have hsym : α ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α := by
    rw [dotProduct_mulVec, h1, dotProduct_comm]
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [hsym]
  ring

private theorem isLtEqExp (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M)
    (c : CharZeroDerivationRankGermData g 2) :
    expInProof_2 (2 * M) τ z (isLtInProof_5 M a b ha hb c) =
      exp (Real.pi * I * ((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ τ *ᵥ fun j => (a j : ℂ) / (2 * M)) +
          2 * Real.pi * I * ((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ
            (z + ((fun j => (b j : ℂ) / (2 * M)) + fun j => ((c.2 j : ℕ) : ℂ) / 2)))) *
        expInProof_2 2 τ (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
          fun j => (b j : ℂ) / (2 * M)) c := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold expInProof_2
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add]
  have hvImpl : (fun j => (n j : ℂ) + (((isLtInProof_5 M a b ha hb c).1 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) +
        fun j => (a j : ℂ) / (2 * M) := by
    funext j
    simp only [isLtInProof_5, Pi.add_apply]
    push_cast
    field_simp
    ring
  have hw : (fun j => z j + (((isLtInProof_5 M a b ha hb c).2 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = z + ((fun j => (b j : ℂ) / (2 * M)) +
        fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [isLtInProof_5, Pi.add_apply]
    push_cast
    field_simp
  have hw2Impl : (fun j => (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
      fun j => (b j : ℂ) / (2 * M)) j + ((c.2 j : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
        z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
          ((fun j => (b j : ℂ) / (2 * M)) + fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  simp only []
  rw [hvImpl, hw, hw2Impl, addIdentity_743 τ hτ]

private theorem mulIdentity_318 (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    toAffinePoint_3 τ (fun j => k * p j) (fun j => k * q j) = (k : ℂ) • toAffinePoint_3 τ p q := by
  ext i
  simp only [toAffinePoint_3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    Int.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private def arithmeticAbelianHeights_284 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (a b : Fin g → ℕ) : ℂ :=
  -(Real.pi * I * ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((2 * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ z) +
    2 * Real.pi * I * (((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ fun j => ((2 * q j : ℤ) : ℂ)) -
      (fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ fun j => (b j : ℂ) / (2 * M))

private theorem mulEqSum_30 (p : Fin g → ℤ) (t : Fin g → Fin 2) :
    ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ fun j => ((t j : ℕ) : ℂ) / 2) =
      ((∑ j, p j * ((t j : ℕ) : ℤ) : ℤ) : ℂ) := by
  simp only [dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem isLtEqExp_2 (M : ℕ) (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M) (c : CharZeroDerivationRankGermData g 2) :
    expInProof_2 (2 * M) τ (z + toAffinePoint_3 τ (fun j => 2 * p j) (fun j => 2 * q j))
        (isLtInProof_5 M a b ha hb c) =
      exp (arithmeticAbelianHeights_284 M τ z p q a b) *
        expInProof_2 (2 * M) τ z (isLtInProof_5 M a b ha hb c) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [cexpIdentityTsumMulLeft g (2 * M) τ z _ _ _ hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have h1 : (fun j => z j + (((isLtInProof_5 M a b ha hb c).2 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = z + ((fun j => (b j : ℂ) / (2 * M)) +
        fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [isLtInProof_5, Pi.add_apply]
    push_cast
    field_simp
  have h2 : (fun j => (((isLtInProof_5 M a b ha hb c).1 j : ℕ) : ℂ) / ((2 * M : ℕ) : ℂ)) =
      (fun j => (a j : ℂ) / (2 * M)) + fun j => ((c.1 j : ℕ) : ℂ) / 2 := by
    funext j
    simp only [isLtInProof_5, Pi.add_apply]
    push_cast
    field_simp
  have h3 : ((fun j => ((c.1 j : ℕ) : ℂ) / 2) ⬝ᵥ fun j => ((2 * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    rw [dotProduct_comm, mulEqSum_30]
    push_cast
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]
  simp only [dotProduct_add, add_dotProduct, mulEqSum_30, h3, arithmeticAbelianHeights_284]
  push_cast
  ring

public theorem hpropHM : ArithmeticAbelianHeightsCondition_214 := by
  intro factorialInProof_9 hNZ g N τ z z' hN hN2 hτ hprop
  obtain ⟨M, rfl⟩ := hN2
  have hM : 0 < M := by omega
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨κ, hValueNonneg_22, hκ⟩ := hprop
  have hContentIdentity : ∀ c, expInProof_2 (2 * M) τ z' c = κ * expInProof_2 (2 * M) τ z c :=
    fun c => congrFun hκ c
  have h0 : ∀ (w : Fin g → ℂ) (c : CharZeroDerivationRankGermData g 2),
      expInProof_2 (2 * M) τ w (isLtInProof_5 M 0 0 (fun _ => hM) (fun _ => hM) c) =
        expInProof_2 2 τ w c := by
    intro w c
    rw [isLtEqExp M hM τ hτ.1 w 0 0 _ _ c]
    simp only [Pi.zero_apply, Nat.cast_zero, zero_div]
    rw [show (fun _ : Fin g => (0 : ℂ)) = 0 from rfl]
    simp
  obtain ⟨p, q, hz'⟩ := factorialInProof_9 g τ z z' hτ ⟨κ, hValueNonneg_22, funext fun c => by
    simp only [expInProof_9, Pi.smul_apply, smul_eq_mul]
    rw [← h0, ← h0, hContentIdentity]⟩
  have submoduleSpanInProof_52 : z' = z + toAffinePoint_3 τ (fun j => 2 * p j) (fun j => 2 * q j) := by
    rw [hz', mulIdentity_318]
    norm_num
  have complexInProof_22 : ∀ (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M),
      exp (arithmeticAbelianHeights_284 M τ z p q a b) = κ := by
    intro a b ha hb
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (hNZ g 2 τ
      (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) + fun j => (b j : ℂ) / (2 * M))
      two_pos dvd_rfl hτ)
    have hNeInProof : expInProof_2 (2 * M) τ z (isLtInProof_5 M a b ha hb c) ≠ 0 := by
      rw [isLtEqExp M hM τ hτ.1 z a b ha hb c]
      exact mul_ne_zero (Complex.exp_ne_zero _) hc
    have := hContentIdentity (isLtInProof_5 M a b ha hb c)
    rw [submoduleSpanInProof_52, isLtEqExp_2 M hM τ hτ.1 z p q a b ha hb c] at this
    exact mul_right_cancel₀ hNeInProof this
  have hdivImpl : ∀ j, (∃ m : ℤ, q j = M * m) ∧ ∃ m : ℤ, p j = M * m := by
    intro j
    rcases Nat.lt_or_ge 1 M with h1 | h1
    · have ha : ∀ i, (Pi.single j 1 : Fin g → ℕ) i < M := fun i => by
        rcases eq_or_ne i j with rfl | hij
        · simpa using h1
        · simpa [hij] using hM
      have e0 := complexInProof_22 0 0 (fun _ => hM) (fun _ => hM)
      have e1 := complexInProof_22 _ 0 ha (fun _ => hM)
      have e2 := complexInProof_22 0 _ (fun _ => hM) ha
      rw [← e0, Complex.exp_eq_exp_iff_exists_int] at e1 e2
      obtain ⟨m1, hm1⟩ := e1
      obtain ⟨prodEqMul, hm2Impl⟩ := e2
      simp only [arithmeticAbelianHeights_284] at hm1 hm2Impl
      have hq1Impl : ((fun i => ((Pi.single j 1 : Fin g → ℕ) i : ℂ) / (2 * M)) ⬝ᵥ
          fun i => ((2 * q i : ℤ) : ℂ)) = q j / M := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
        simp only [Pi.single_eq_same]
        push_cast
        field_simp
      have hp1 : ((fun i => ((2 * p i : ℤ) : ℂ)) ⬝ᵥ
          fun i => ((Pi.single j 1 : Fin g → ℕ) i : ℂ) / (2 * M)) = p j / M := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
        simp only [Pi.single_eq_same]
        push_cast
        field_simp
      have hz0Impl : ((fun i => ((0 : Fin g → ℕ) i : ℂ) / (2 * M)) ⬝ᵥ
          fun i => ((2 * q i : ℤ) : ℂ)) = 0 := by
        simp [dotProduct]
      have hz1Impl : ((fun i => ((2 * p i : ℤ) : ℂ)) ⬝ᵥ
          fun i => ((0 : Fin g → ℕ) i : ℂ) / (2 * M)) = 0 := by
        simp [dotProduct]
      rw [hq1Impl, hz0Impl, hz1Impl] at hm1
      rw [hp1, hz0Impl, hz1Impl] at hm2Impl
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have k1Impl : (q j : ℂ) / M = m1 := mul_left_cancel₀ hpi (by linear_combination hm1)
      have k2Impl : (p j : ℂ) / M = -prodEqMul := mul_left_cancel₀ hpi (by linear_combination -hm2Impl)
      rw [div_eq_iff hM'] at k1Impl k2Impl
      refine ⟨⟨m1, ?_⟩, ⟨-prodEqMul, ?_⟩⟩
      · exact_mod_cast (by rw [k1Impl]; ring : (q j : ℂ) = M * m1)
      · exact_mod_cast (by rw [k2Impl]; push_cast; ring : (p j : ℂ) = M * (-prodEqMul : ℤ))
    · obtain rfl : M = 1 := by omega
      exact ⟨⟨q j, by simp⟩, ⟨p j, by simp⟩⟩
  choose q' hq' using fun j => (hdivImpl j).1
  choose p' hp' using fun j => (hdivImpl j).2
  refine ⟨p', q', ?_⟩
  rw [hz', show p = fun j => (M : ℤ) * p' j from funext hp',
    show q = fun j => (M : ℤ) * q' j from funext hq', mulIdentity_318, smul_smul,
    show ((2 * M : ℕ) : ℂ) = 2 * ((M : ℤ) : ℂ) by push_cast; ring]

end Arithmetic.AbelianHeights
