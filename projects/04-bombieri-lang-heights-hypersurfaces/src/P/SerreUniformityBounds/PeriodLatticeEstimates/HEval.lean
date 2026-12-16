module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory

open AbcStatement Real Module MvPolynomial

namespace CorollariesCondition_141

private theorem supportEqComputableGt {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ P.support, |(P.coeff m : ℝ)| = (computableGt_3 P : ℝ) := by
  simp [computableGt_3, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

private theorem logBound_73 {n : ℕ} {B : ℝ} (hB : 1 ≤ B) (hn : (n : ℝ) ≤ B) :
    Real.log n ≤ Real.log B := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using Real.log_nonneg hB
  · exact Real.log_le_log (by exact_mod_cast hpos) hn

private theorem zModEqWeierstrassP_2 {p : ℕ} (Λ : PeriodPair) (i : arithmeticAbelianHeights_24 p) :
    weierstrassPDerivWeierstrassP Λ i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      weierstrassPDerivWeierstrassP Λ i = Λ.weierstrassP (elimCexp_2 Λ h a) ∨
        weierstrassPDerivWeierstrassP Λ i = Λ.derivWeierstrassP (elimCexp_2 Λ h a) := by
  rcases i with _ | ⟨_ | _, h, a⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h, a, Or.inl rfl⟩
  · exact Or.inr ⟨h, a, Or.inr rfl⟩

end CorollariesCondition_141

open CorollariesCondition_141 in
theorem hEval_3 : CorollariesCondition_141 := by
  intro wittVector_118 weierstrassPInProof_14 hEval modelCondition_11 skelInProof_8 hquotInProof_2 p _ L _ j Λ A N T S b a k hp hred hMem_20 hN hT hS hb ha hk
  choose Q hQ using wittVector_118
  have matrixInProof_954 := hEval p Λ Q N S b a k hp (fun r z hz => (hQ r).2.2 Λ z hz)
  obtain ⟨γ, hγ⟩ := skelInProof_8 p L j Λ A Q N S b a k hMem_20 hS
  rw [matrixInProof_954, ← hγ]
  by_cases hValueNonneg_24 : γ = 0
  · left
    simp [hValueNonneg_24]
  right
  set l := evalIff (finrank ℚ L) (ht j) p with hl
  have hlowImpl := (weierstrassPInProof_14 p L j Λ A l hp hred hMem_20 rfl).2.2 (arithmeticAbelianHeights_24 p) (mvPolynomialInProof_204 Q S b a k)
    (weierstrassPDerivWeierstrassP Λ) γ (zModEqWeierstrassP_2 Λ) hγ hValueNonneg_24
  obtain ⟨hdegImpl, hlen⟩ := modelCondition_11 p Q N T S b a k (fun r => ⟨(hQ r).1, (hQ r).2.1⟩) hN hb ha hk
  have coefficientNormInProof : 1 ≤ T := by omega
  have hFinrankIdentity : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hnum := hquotInProof_2 (finrank ℚ L) p T (ht j) (by omega) coefficientNormInProof hT hFinrankIdentity
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hAlgebraMapNeZero : 0 ≤ l := by
    have := Real.log_nonneg hp1
    simp only [hl, evalIff]
    positivity
  have hB : (1 : ℝ) ≤ 7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T := by
    have hMulBound_26 : (1 : ℝ) ≤ T := by exact_mod_cast coefficientNormInProof
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 10 := one_le_pow₀ hp1
    have h2 : (1 : ℝ) ≤ (14 * (T : ℝ) ^ 2) ^ T := one_le_pow₀ (by nlinarith)
    nlinarith
  have differentiableOnEqExp : Real.log (∑ m ∈ (mvPolynomialInProof_204 Q S b a k).support,
      |((mvPolynomialInProof_204 Q S b a k).coeff m : ℝ)|) ≤ Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) := by
    rw [supportEqComputableGt]
    exact logBound_73 hB (by exact_mod_cast hlen)
  have coeffInProof_54 : ((mvPolynomialInProof_204 Q S b a k).totalDegree : ℝ) ≤ T + 3 := by exact_mod_cast hdegImpl
  have hsum : (finrank ℚ L : ℝ) * Real.log (∑ m ∈ (mvPolynomialInProof_204 Q S b a k).support,
      |((mvPolynomialInProof_204 Q S b a k).coeff m : ℝ)|) + l / 10 * (mvPolynomialInProof_204 Q S b a k).totalDegree ≤
      l ^ 2 * T / 10 := by
    have h1 := mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg (finrank ℚ L) : (0 : ℝ) ≤ finrank ℚ L)
    have h2 := mul_le_mul_of_nonneg_left coeffInProof_54 (by positivity : (0 : ℝ) ≤ l / 10)
    linarith
  have hpos : 0 < ‖((γ : AlgebraicImpl) : ℂ)‖ := by
    rw [norm_pos_iff]
    exact_mod_cast hValueNonneg_24
  calc Real.exp (-(l ^ 2 * T / 10)) ≤ Real.exp (Real.log ‖((γ : AlgebraicImpl) : ℂ)‖) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ‖((γ : AlgebraicImpl) : ℂ)‖ := Real.exp_log hpos

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory
