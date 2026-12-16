module
public import Mathlib
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.DepthMeasures.MatrixEqCard
public import P.GaloisPrimeEstimates.DepthMeasures.ExistsLogCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory

noncomputable section
namespace ZeroFreeHalfPlane.HpqLeMinTheory

open ZeroFreeHalfPlane.DepTauCardDepData

theorem iEqJ_2 {g : ZeroFreeHalfPlane.TendstoFinsetSumCondition} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) (hj : μ ∈ g.tendstoGtElimDistinct j) :
    i = j := by
  have key : ∀ p q : ℕ, p < q → μ ∈ g.tendstoGtElimDistinct p → μ ∈ g.tendstoGtElimDistinct q → False := by
    intro p q hpq hp hq
    unfold TendstoFinsetSumCondition.tendstoGtElimDistinct at hp hq
    have hpq' : ((p : ℝ) + 1) ≤ q := by exact_mod_cast hpq
    have he : Real.exp (((p : ℝ) + 1) * g.η) ≤ Real.exp (q * g.η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpq' g.hValuePos_2.le)
    have := mul_le_mul_of_nonneg_left he g.hValuePos.le
    linarith [hp.2, hq.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hi hj).elim
  · exact h
  · exact (key j i h hj hi).elim

theorem valueNonneg_119 (A a : ℕ) (x : ℝ) : 0 ≤ ZeroFreeHalfPlane.matrixEqCard A a x ∧ ZeroFreeHalfPlane.matrixEqCard A a x ≤ 1 := by
  unfold ZeroFreeHalfPlane.matrixEqCard
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem dStrictBound {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (h : c < iccLog_2 B y d) : d < existsLogCard B c y := by
  have distInProof_16 : d < memIcc B := by
    by_contra hd
    rw [not_lt] at hd
    have hcongInProof_3 : (memIcc B : ℝ) / 8 + 2 ≤ d := by
      have h12 : (12 : ℝ) ≤ memIcc B := by
        unfold memIcc
        push_cast
        have : (2 : ℝ) ≤ B := by exact_mod_cast hB
        linarith
      have : (memIcc B : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [iccLogEqZero_2 hy hcongInProof_3] at h
    linarith
  have hsub : Finset.range (d + 1) ⊆ (Finset.range (memIcc B)).filter fun i => c < iccLog_2 B y i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h.trans_le (antitoneIccLog_2 B y (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold existsLogCard rangeFilter_7
  exact lt_of_lt_of_le (Nat.lt_succ_self d) (hcard.trans (le_max_right _ _))

theorem cLtIccLog {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) (h : d < existsLogCard B c y) :
    c < iccLog_2 B y d := by
  by_contra hW
  rw [not_lt] at hW
  have hsub : ((Finset.range (memIcc B)).filter fun i => c < iccLog_2 B y i) ⊆ Finset.range d := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    by_contra hidImpl
    rw [not_lt] at hidImpl
    have := antitoneIccLog_2 B y hidImpl
    linarith [hi.2]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold existsLogCard rangeFilter_7 at h
  rcases le_total 1 (((Finset.range (memIcc B)).filter fun i => c < iccLog_2 B y i).card) with h1 | h1
  · rw [max_eq_right h1] at h
    omega
  · rw [max_eq_left h1] at h
    omega

end ZeroFreeHalfPlane.HpqLeMinTheory
