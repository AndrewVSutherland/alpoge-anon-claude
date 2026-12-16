module
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ZeroFreeHalfPlane

namespace IcoEqEmptyOfLeTelescopeTheory

theorem expBound_132 {η : ℝ} (hη : η < 1) : (1 - η) * (Real.exp η - 1) ≤ η := by
  have hpos := Real.exp_pos η
  have h := Real.add_one_le_exp (-η)
  rw [Real.exp_neg] at h
  have h1 : (-η + 1) * Real.exp η ≤ (Real.exp η)⁻¹ * Real.exp η :=
    mul_le_mul_of_nonneg_right h hpos.le
  rw [inv_mul_cancel₀ hpos.ne', neg_add_eq_sub] at h1
  have h2 : (1 - η) * (Real.exp η - 1) = (1 - η) * Real.exp η - (1 - η) := by ring
  linarith

theorem telescope (g : TendstoFinsetSumCondition) {m n : ℕ} (hmn : m ≤ n) :
    (1 - g.η) * (g.β * Real.exp (n * g.η) - g.β * Real.exp (m * g.η)) ≤
      ∑ i ∈ Finset.Ico m n, g.η * (g.β * Real.exp (i * g.η)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    have hE : Real.exp (((n + 1 : ℕ) : ℝ) * g.η) = Real.exp (n * g.η) * Real.exp g.η := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hstepImpl := expBound_132 (η := g.η) (by linarith [g.hLe_3])
    have hB : 0 < g.β * Real.exp (n * g.η) := mul_pos g.hValuePos (Real.exp_pos _)
    have h3 : (1 - g.η) * (g.β * Real.exp (((n + 1 : ℕ) : ℝ) * g.η) - g.β * Real.exp (n * g.η)) =
        (g.β * Real.exp (n * g.η)) * ((1 - g.η) * (Real.exp g.η - 1)) := by rw [hE]; ring
    have h4 : (g.β * Real.exp (n * g.η)) * ((1 - g.η) * (Real.exp g.η - 1)) ≤
        (g.β * Real.exp (n * g.η)) * g.η := mul_le_mul_of_nonneg_left hstepImpl hB.le
    nlinarith

theorem mvPolynomialEqIco (g : TendstoFinsetSumCondition) {iA tA : ℕ} (htA : tA ≤ g.K) {a₂ : ℝ} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (tA * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (tA * g.η) ≤ a₂) :
    (g.leRfl iA tA).mvPolynomialInProof_4 (g.β * Real.exp (tA * g.η)) a₂ Q =
      ∑ i ∈ Finset.Ico iA tA, g.η * (g.β * Real.exp (i * g.η)) := by
  have hIcoIdentity_4 : Finset.Ico iA tA = (Finset.range g.K).filter (fun i => iA ≤ i ∧ i < tA) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  rw [hIcoIdentity_4, DepTauCardDepData.mvPolynomialInProof_4, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have htop : 0 < g.β * Real.exp (tA * g.η) := mul_pos g.hValuePos (Real.exp_pos _)
  have ha0 : 0 ≤ a₂ := le_trans htop.le ha
  by_cases hA : iA ≤ i ∧ i < tA
  · have hmono : g.β * Real.exp (iA * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA.1) g.hValuePos_2.le)) g.hValuePos.le
    have hExpIdentity_57 : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (tA * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA.2.le) g.hValuePos_2.le)) g.hValuePos.le
    have hfil : 3 * (g.β * Real.exp (tA * g.η)) / (Q : ℝ) ≤ g.β * Real.exp (i * g.η) := by
      rcases Nat.eq_zero_or_pos Q with hQ | hQ
      · subst hQ; simp only [Nat.cast_zero, div_zero]; exact (mul_pos g.hValuePos (Real.exp_pos _)).le
      · have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
        rw [div_le_iff₀ hQ']
        nlinarith
    rw [if_pos hfil, if_pos hA]
    simp only [TendstoFinsetSumCondition.leRfl, if_pos hA, Nat.cast_one, one_mul, NNReal.coe_one, mul_one]
    rw [min_eq_left (le_trans hExpIdentity_57 ha)]
  · rw [if_neg hA]
    split_ifs
    · simp only [TendstoFinsetSumCondition.leRfl, if_neg hA, Nat.cast_zero, zero_mul, min_eq_left ha0, mul_zero]
    · rfl

end IcoEqEmptyOfLeTelescopeTheory

theorem expLeMvPolynomial (g : TendstoFinsetSumCondition) {iA tA : ℕ} (htA : tA ≤ g.K) {a₂ : ℝ} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (tA * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (tA * g.η) ≤ a₂) :
    (1 - g.η) * (g.β * Real.exp (tA * g.η) - g.β * Real.exp (iA * g.η)) ≤
        (g.leRfl iA tA).mvPolynomialInProof_4 (g.β * Real.exp (tA * g.η)) a₂ Q ∧
      0 ≤ (g.leRfl iA tA).mvPolynomialInProof_4 (g.β * Real.exp (tA * g.η)) a₂ Q := by
  rw [IcoEqEmptyOfLeTelescopeTheory.mvPolynomialEqIco g htA h3 ha]
  refine ⟨?_, Finset.sum_nonneg fun i _ => ?_⟩
  · rcases le_total iA tA with h | h
    · exact IcoEqEmptyOfLeTelescopeTheory.telescope g h
    · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
      have hle : g.β * Real.exp (tA * g.η) ≤ g.β * Real.exp (iA * g.η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) g.hValuePos_2.le)) g.hValuePos.le
      have h1 : 0 ≤ 1 - g.η := by linarith [g.hLe_3]
      exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
  · exact mul_nonneg g.hValuePos_2.le (mul_nonneg g.hValuePos.le (Real.exp_pos _).le)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
