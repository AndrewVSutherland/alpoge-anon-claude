import P.AbcPolynomialMethod.TowerConstants.SizeSizes
import P.ResidueGeometry.PrimeErrorTerms.ContainsSpecialLinearIdentity

noncomputable section
namespace Arithmetic.SubIffFamCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction E E.LeFloorIffPrimesTheory E.DenseGeometryEstimates

theorem containsSpecialLinearMax_2 {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((maxInProof_2 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJImpl : t ^ maxInProof_36 n ≤ J)
    (differentiableOnEqExp : Real.log J ≤ t) : ContainsSpecialLinearImpl n (maxInProof_24 n) (maxInProof_24 n * maxInProof_23 n) 2000 J t := by
  have m0 : (0 : ℝ) ≤ maxInProof_2 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ maxInProof_2 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have prodEqMul : 2000 ≤ maxInProof_2 2000 n := le_max_right _ _
  have expIdentity : (maxInProof_2 2000 n : ℝ) + 1 ≤ ((maxInProof_2 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((maxInProof_2 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have finrankEqSubmodule : ∀ k ≤ maxInProof_36 n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJImpl
  have fromRowsEqMul : t ≤ J := by simpa using finrankEqSubmodule 1 (by unfold maxInProof_36; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (maxInProof_24 n * maxInProof_23 n) ≤ J := finrankEqSubmodule _ (by unfold maxInProof_36; omega)
  have MvPolynomialTotalDegreeCondition : ((maxInProof_24 n * maxInProof_23 n : ℕ) : ℝ) ≤ t :=
    calc ((maxInProof_24 n * maxInProof_23 n : ℕ) : ℝ) ≤ (maxInProof_24 n * maxInProof_23 n : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (maxInProof_24 n * maxInProof_23 n)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := differentiableOnEqExp
  exact ⟨differentiableOnEqExp, by linarith, by unfold maxInProof_24; omega, ⟨MvPolynomialTotalDegreeCondition, by linarith, by nlinarith⟩, hC,
    finrankEqSubmodule _ (by unfold maxInProof_36; omega)⟩

theorem arithmeticInProof_12 : AbcStatementRelativeInequalityAt_2 := by
  intro hL A d hc n J t 𝔖 hn hT hJImpl differentiableOnEqExp h𝔖 card
  have hB := containsSpecialLinearMax_2 hT hJImpl differentiableOnEqExp
  have hTBound_5 : (20 : ℝ) ≤ t := by linarith [hB.hLe_6.2.1, Nat.cast_nonneg (α := ℝ) n]
  have finrankEqSubmodule : ∀ k ≤ maxInProof_36 n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJImpl
  have lifts := hL d hc n J t hn hT hB.hPowLeJ_2 differentiableOnEqExp
  have small : 3 * LeFloorIffPrimesTheory.subringMembership t < 1 - 1 / 2 := by
    have : LeFloorIffPrimesTheory.subringMembership t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hTBound_5) 2
    linarith
  obtain ⟨ζ, ζ', logInProof_11, comapSubmodule_3⟩ := primesRes (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.hBBound])
    (by linarith) small (finrankEqSubmodule _ (by unfold maxInProof_36; omega)) (by linarith [hB.powBoundInProof_9]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := LeFloorIffPrimesTheory.PairMemDomUpperData.castNonnegLog (Arithmetic.E.PairMemDomUpperData.filterInProof.leTransLtOfLtOfLe Arithmetic.E.PairMemDomUpperData.filterInProof.leTransOneLePow)
    (LeFloorIffPrimesTheory.PairMemDomUpperData.hzErr LeFloorIffPrimesTheory.PairMemDomUpperData.hzCastNonneg) (LeFloorIffPrimesTheory.PairMemDomUpperData.logPowBound Arithmetic.E.PairMemDomUpperData.partsDep)
    LeFloorIffPrimesTheory.PairMemDomUpperData.powBoundLog LeFloorIffPrimesTheory.PairMemDomUpperData.ZetaCarrier.logTpos
    ⟨maxInProof_24 n, maxInProof_24 n * maxInProof_23 n, 2000, J, t, hc, hB, ζ, ζ', logInProof_11, comapSubmodule_3⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end Arithmetic.SubIffFamCondition_2
