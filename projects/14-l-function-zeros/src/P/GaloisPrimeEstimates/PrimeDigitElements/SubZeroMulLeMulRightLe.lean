module
public import P.GaloisPrimeEstimates.PrimeDigitElements.Small

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.PowLePowRightLeSelfPowTheory
open ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem logLePow_41 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c) {M : ℕ} {T d : ℝ} (hTBound_2 : 100 ≤ T)
    (hn : (G.n : ℝ) ≤ T + 1) (hd : 0 ≤ d) (hM : G.M 0 ≤ M) (hQR : G.MatrixTraceCondition ≤ G.B₀) (differentiableOnEqExp : d * Real.log M ≤ T) :
    ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) ≤ T ^ 20 := by
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hMBound_8 : G.B₀ ≤ M := (Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)).trans hM
  have hx : G.S * G.u * G.B₀ * G.MatrixTraceCondition ≤ M ^ 3 := by
    have h1 : G.S * G.B₀ = G.M 0 := by simp only [BasisPrimesNeZeroData.S, BasisPrimesNeZeroData.M, Nat.sub_zero]
    have h2 : G.u ≤ M := (Nat.le_of_dvd G.valuePos_25 G.hPowDivisibility).trans hMBound_8
    have h3 : G.MatrixTraceCondition ≤ M := hQR.trans hMBound_8
    calc G.S * G.u * G.B₀ * G.MatrixTraceCondition = (G.S * G.B₀) * G.u * G.MatrixTraceCondition := by ring
      _ ≤ M * M * M := by rw [h1]; gcongr
      _ = M ^ 3 := by ring
  have hx0 : 0 < G.S * G.u * G.B₀ * G.MatrixTraceCondition :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.valuePos_25)
      (Nat.pos_of_ne_zero (NeZero.ne G.MatrixTraceCondition))
  have hl : Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) ≤ 3 * Real.log (M : ℝ) := by
    have h0 : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) := by exact_mod_cast hx0
    have hc : ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast hx
    refine (Real.log_le_log h0 hc).trans (le_of_eq ?_)
    rw [Real.log_pow]
    norm_num
  have h6Impl := mul_le_mul_of_nonneg_left hl hd
  have h7 : d * (3 * Real.log (M : ℝ)) ≤ 3 * T := by linarith only [differentiableOnEqExp]
  have h8Impl : (G.n : ℝ) + 2 ≤ 2 * T := by linarith only [hn, hTBound_2]
  have h9Impl : 0 ≤ d * Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ) := by exact_mod_cast hx0
    exact mul_nonneg hd (Real.log_nonneg this)
  calc ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ)
      = ((G.n : ℝ) + 2) * (d * Real.log ((G.S * G.u * G.B₀ * G.MatrixTraceCondition : ℕ) : ℝ)) := by ring
    _ ≤ (2 * T) * (3 * T) := mul_le_mul h8Impl (h6Impl.trans h7) h9Impl (by positivity)
    _ = 6 * T ^ 2 := by ring
    _ ≤ T * T ^ 2 := by gcongr; linarith
    _ = T ^ 3 := by ring
    _ ≤ T ^ 20 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)

theorem submoduleBound_42 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c) (hn : 1 ≤ G.n) (k : ℕ) :
    G.submoduleInProof_18 k ≤ G.M 0 := by
  simp only [BasisPrimesNeZeroData.submoduleInProof_18, BasisPrimesNeZeroData.M, Nat.sub_zero]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right G.q₀.2.pos
  have h1 : 2 * G.e * (G.n - k - 1) ≤ 2 * G.e * (G.n - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : G.e + 2 * G.e * (G.n - 1) ≤ 2 * G.e * G.n := by
    obtain ⟨m, hm⟩ : ∃ m, G.n = m + 1 := ⟨G.n - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring_nf
    omega
  omega

theorem subZeroMulLeMulRightLe {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c) (k : ℕ) : G.M k ≤ G.M 0 := by
  simp only [BasisPrimesNeZeroData.M, Nat.sub_zero]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right G.q₀.2.pos (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

end ZeroFreeHalfPlane.Field.QuantitativeImpl.PowLePowRightLeSelfPowTheory
