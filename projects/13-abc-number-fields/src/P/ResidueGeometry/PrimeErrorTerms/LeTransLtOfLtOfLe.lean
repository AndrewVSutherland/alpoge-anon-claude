import P.ResidueGeometry.PrimeErrorTerms.PrimesErr
import P.ResidueGeometry.ScaleRegimes.IocFilter

open scoped BigOperators
noncomputable section

namespace Arithmetic.E.PairMemDomUpperData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition

theorem powBoundInProof_135 {J : ℝ} (hJImpl : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primesInProof J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime :=
      Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem cardIdentity_44 (J : ℝ) : (primesInProof J).card = idealNeZero J := by
  unfold primesInProof
  convert Finset.card_subtype Nat.Prime ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
      Nat.Prime) using 1
  all_goals first
    | rfl
    | (simp only [idealNeZero, Finset.filter_filter, and_self])
    | (simp [idealNeZero, Finset.filter_filter])
    | (congr 1; ext; simp)

end Arithmetic.E.PairMemDomUpperData

namespace Arithmetic.E.PairMemDomUpperData.filterInProof
open Arithmetic.E ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition

theorem leTransOneLePow : PrimesCondition_4 := by
  intro J hJImpl
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJImpl
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ h1
  set m := ⌊J ^ 10⌋₊ with hm
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (le_trans zero_le_one hx)
  have hsub : ArithmeticProofFramework.ResidueGeometry.UltrafilterTendstoAtTopRepData.iocFilter m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1Impl, hq2Impl⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1Impl)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2Impl
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hTendstoEqBy : J ^ 10 ≤ 2 * (m : ℝ) := by linarith
  exact (ArithmeticProofFramework.ResidueGeometry.UltrafilterTendstoAtTopRepData.powLeIocFilter hJImpl hTendstoEqBy).trans
      (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem leTransLtOfLtOfLe : PrimesConditionCondition_3 := by
  intro hW J hJImpl B hB
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJImpl
  have hJ0Impl : (0 : ℝ) < J := lt_of_lt_of_le one_pos h1
  have hValueNeZero_34 : (0 : ℝ) < J ^ 10 := pow_pos hJ0Impl 10
  refine ⟨?_, ?_⟩
  · have hn : (primesInProof J).card ≤ ((primesInProof J) \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    have hr : ((primesInProof J).card : ℝ) ≤ (((primesInProof J) \ B).card : ℝ) + B.card := by exact_mod_cast hn
    rw [cardIdentity_44] at hr
    have h9Impl := hW J hJImpl
    have h4 : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    have h5 : 3 * J ^ 5 ≤ J ^ 9 := by
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_right h4 (pow_pos hJ0Impl 5).le
        _ = J ^ 9 := by ring
    linarith
  · intro P hP
    obtain ⟨ha, hA, hB2⟩ := powBoundInProof_135 hJ0Impl.le hP
    refine ⟨hA, hB2, ha, ?_⟩
    have hP0 : 0 < ((P : ℕ) : ℝ) := lt_of_lt_of_le hValueNeZero_34 hA
    have hl2Impl : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log ((P : ℕ) : ℝ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log hP0 hB2
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) hValueNeZero_34.ne', Real.log_pow]; push_cast; ring
      _ ≤ 11 * Real.log J := by linarith

end Arithmetic.E.PairMemDomUpperData.filterInProof
