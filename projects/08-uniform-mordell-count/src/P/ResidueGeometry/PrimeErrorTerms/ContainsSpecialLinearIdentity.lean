import P.ResidueGeometry.PrimeErrorTerms.LogTpos2
import P.ResidueGeometry.PrimeErrorTerms.HzErr2
import P.ResidueGeometry.PrimeErrorTerms.LogPowBound2
import P.ResidueGeometry.PrimeErrorTerms.PowBoundLog2
import P.ResidueGeometry.PrimeErrorTerms.CastNonnegLog2
import P.ResidueGeometry.PrimeErrorTerms.LogPowBound
import P.ResidueGeometry.PrimeErrorTerms.LeTransLtOfLtOfLe

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeFloorIffPrimesTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

theorem cRkRange {M n : ℕ} {c₀ J t : ℝ} (hM : c₀ ≤ M) (hT : 10 ^ 6 * ((maxInProof_2 M n : ℝ) + 1) ^ 3 ≤ t)
    (hK : t ^ maxSubmodule M n ≤ J) (differentiableOnEqExp : Real.log J ≤ t) :
    ContainsSpecialLinearImpl n (rootsInProof_2 M n) (maxInProof_13 M n) c₀ J t ∧ ∀ k ≤ maxSubmodule M n, t ^ k ≤ J := by
  have m0 : (0 : ℝ) ≤ maxInProof_2 M n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ maxInProof_2 M n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have maxLeMaxRightMap : (M : ℝ) ≤ maxInProof_2 M n := Nat.cast_le.2 (le_max_right _ _)
  have expIdentity : (maxInProof_2 M n : ℝ) + 1 ≤ ((maxInProof_2 M n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((maxInProof_2 M n : ℝ) + 1) ≤ t := by linarith
  have hTBound_5 : (20 : ℝ) ≤ t := by linarith
  have finrankEqSubmodule : ∀ k ≤ maxSubmodule M n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hC : t ^ maxInProof_13 M n ≤ J := finrankEqSubmodule _ (by unfold maxSubmodule; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have MvPolynomialTotalDegreeCondition : (maxInProof_13 M n : ℝ) ≤ t :=
    calc (maxInProof_13 M n : ℝ) ≤ maxInProof_13 M n * Real.log t := le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ maxInProof_13 M n) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := differentiableOnEqExp
  have pos : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨⟨differentiableOnEqExp, hTBound_5.trans (by simpa using finrankEqSubmodule 1 (by unfold maxSubmodule; omega)), by unfold rootsInProof_2; omega,
    ⟨MvPolynomialTotalDegreeCondition, by linarith, by nlinarith⟩, hC, finrankEqSubmodule _ (by unfold maxSubmodule; omega)⟩, finrankEqSubmodule⟩

theorem containsSpecialLinearIdentity {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {c₀ : ℝ} {M n : ℕ} {J t : ℝ} (hc : d.NumberFieldAlgebraMapCondition c₀) (hM : c₀ ≤ M)
    (hT : 10 ^ 6 * ((maxInProof_2 M n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ maxSubmodule M n ≤ J) (differentiableOnEqExp : Real.log J ≤ t) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) (card : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3) :
    ∃ S : PrimesPminLogPminData d n, PowBoundAddBoundLamSqLeData S (rootsInProof_2 M n) J t ∧ ContainsSpecialLinearImpl n (rootsInProof_2 M n) (maxInProof_13 M n) S.c₀ J t ∧ S.sizes = 𝔖 ∧ S.c₀ = c₀ := by
  obtain ⟨hB, finrankEqSubmodule⟩ := cRkRange hM hT hK differentiableOnEqExp
  have m1 : n ≤ maxInProof_2 M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have prodEqMul : 10 ≤ maxInProof_2 M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have modelInProof : (2 : ℝ) ≤ (maxInProof_2 M n : ℝ) := by exact_mod_cast (show 2 ≤ maxInProof_2 M n by omega)
  have sizeInProof : c₀ ≤ (maxInProof_2 M n : ℝ) := hM.trans (Nat.cast_le.2 (le_max_right _ _))
  have hTBound_5 : (20 : ℝ) ≤ t := by linarith [hB.hLe_6.2.1, Nat.cast_nonneg (α := ℝ) n]
  have lifts := Arithmetic.ScaleRegime.resLogGt d hc (b := rootsInProof_2 M n) (c := cW n) le_rfl m1 prodEqMul modelInProof sizeInProof le_rfl le_rfl hT
    (finrankEqSubmodule _ (by unfold maxSubmodule; omega)) differentiableOnEqExp
  have small : 3 * subringMembership t < 1 - 1 / 2 := by
    have : subringMembership t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hTBound_5) 2
    linarith
  obtain ⟨ζ, ζ', logInProof_11, comapSubmodule_3⟩ := primesRes (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.hBBound])
    (by linarith) small (finrankEqSubmodule _ (by unfold maxSubmodule; omega)) (by linarith [hB.powBoundInProof_9]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := PairMemDomUpperData.castNonnegLog (Arithmetic.E.PairMemDomUpperData.filterInProof.leTransLtOfLtOfLe Arithmetic.E.PairMemDomUpperData.filterInProof.leTransOneLePow)
    (PairMemDomUpperData.hzErr PairMemDomUpperData.hzCastNonneg) (PairMemDomUpperData.logPowBound Arithmetic.E.PairMemDomUpperData.partsDep) PairMemDomUpperData.powBoundLog PairMemDomUpperData.ZetaCarrier.logTpos
    ⟨rootsInProof_2 M n, maxInProof_13 M n, c₀, J, t, hc, hB, ζ, ζ', logInProof_11, comapSubmodule_3⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes, e⟩

end Arithmetic.E.LeFloorIffPrimesTheory
