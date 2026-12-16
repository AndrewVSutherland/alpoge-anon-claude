import P.PointedCurveHeights.PointedCurveCells.CellsTrunc
import P.PointedCurveHeights.PointedCurveCells.InrInl
import P.PointedCurveHeights.PointedCurveCells.RangeLePow
import P.PointedCurveHeights.PointedCurveCells.HahnSeriesEqCoeff
import P.PointedCurveHeights.PointedCurveCells.InrInlBound

noncomputable section

open scoped LaurentSeries
open PowerSeries Finset
open HahnSeries (single)

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells

open SumIcoIcoCommCoeffZeroXMulTheory PowMulIterateSuccApplyTheory CoeffSingleMulSinglePowTheory CharZeroIntermediateFieldCondition_9

private theorem yLeGenus (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans ?_
    unfold ex
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

theorem hWposCoeffCondition : ArithmeticGenusCondition_8 := by
  intro hS _ R _ ν a s t y z Φ ha hasImpl hat onePoint_30 hLe_124 hΦ hSingleIdentity hy hz
  obtain ⟨W, V, hWV, hW1Impl, hWpos, hDominantPartEqBy⟩ := mulEqConstantCoeff hΦ
  have hΦs : CoeffCondition_4 (1 : Rˣ)⁻¹ Φ.symm := (((hS.genusInProof_2 R).2 1).2 Φ hΦ).1
  have hsingImpl : ∀ m < -(a : ℤ), (single (-(a : ℤ)) (1 : R) : R⸨X⸩).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_single_of_ne hm.ne]
  have hy' := hΦs (-(a : ℤ)) _ hsingImpl
  rw [← hSingleIdentity, AlgEquiv.symm_apply_apply] at hy'
  obtain ⟨hSumBound_4, hya⟩ := hy'
  simp only [inv_one, one_zpow, Units.val_one, one_mul] at hya
  set E : PowerSeries R := PowerSeries.mk fun k => y.coeff ((k : ℤ) - a) with hBallIdentity_2
  have isAlgebraicInProof_148 : y = single (-(a : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R E := by
    ext m
    rw [singleEqPowerSeries]
    split_ifs with hm
    · rw [hBallIdentity_2, PowerSeries.coeff_mk]
      congr 1
      omega
    · exact hSumBound_4 m (by omega)
  have hEa : single (a : ℤ) 1 * y = HahnSeries.ofPowerSeries ℤ R E := by
    rw [isAlgebraicInProof_148, ← mul_assoc, HahnSeries.single_mul_single]
    simp
  have hHahnSeriesIdentity_11 : Φ (HahnSeries.ofPowerSeries ℤ R E) = HahnSeries.ofPowerSeries ℤ R (W ^ a) := by
    rw [← hEa, map_mul, hWpos a, hSingleIdentity, mul_right_comm, HahnSeries.single_mul_single]
    simp
  have heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k) := fun n => by
    rw [← hahnSeriesEqCoeff_2 hΦ hWpos E n, hHahnSeriesIdentity_11, HahnSeries.ofPowerSeries_apply_coeff]
  have hE : ∀ k, ν (coeff k E) ≤ 2 ^ (s * (s + 1)) * ((2 : ℝ) ^ s) ^ k := by
    intro k
    rw [hBallIdentity_2, PowerSeries.coeff_mk]
    have h1 := hy.2 (k + s - a)
    have hcast : (((k + s - a : ℕ) : ℤ) - s) = (k : ℤ) - a := by omega
    rw [hcast] at h1
    refine h1.trans ?_
    rw [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : k + s - a + 1 ≤ (s + 1) + k := by omega
    calc s * (k + s - a + 1) ≤ s * ((s + 1) + k) := Nat.mul_le_mul_left _ this
      _ = s * (s + 1) + s * k := by ring
  have coefficientNormInProof : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have oneLeExpExp := inrInlBound_5 ν onePoint_30 ha hat hLe_124 coefficientNormInProof (one_le_pow₀ (by norm_num)) coefficientNormInProof hW1Impl hE heq
  set K : ℝ := 32 * a ^ 2 * ((2 : ℝ) ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s with hLogIdentity_4
  have hK : 0 < K := by positivity
  have hbdImpl := coeffBound_4 ν onePoint_30 (r := 1 / K) (by positivity) hWV hW1Impl oneLeExpExp
  have hsS : s ≤ ex^[6] s := yLeGenus 6 s
  have hHahnSeries_5 := (hΦ (-(s : ℤ)) z hz.1).1
  refine ⟨fun n hn => hHahnSeries_5 n (by omega), fun w => ?_⟩
  by_cases hm : (w : ℤ) - (ex^[6] s : ℕ) < -(s : ℤ)
  · rw [hHahnSeries_5 _ hm, map_zero]
    positivity
  replace hm := not_lt.mp hm
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (w : ℤ) - (ex^[6] s : ℕ) = (p : ℤ) - s := ⟨((w : ℤ) - (ex^[6] s : ℕ) + s).toNat, by omega⟩
  have hAevalEqPow : p ≤ w := by omega
  rw [coeffEqIco hΦ z hz.1 (lt_add_one _), hp]
  have hIcoIdentity_4 : ∑ n ∈ Ico (-(s : ℤ)) ((p : ℤ) - s + 1), z.coeff n * (Φ (single n 1)).coeff ((p : ℤ) - s) =
      ∑ q ∈ range (p + 1), z.coeff ((q : ℤ) - s) * (Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s) := by
    symm
    refine Finset.sum_nbij' (fun q : ℕ => (q : ℤ) - s) (fun n => (n + s).toNat) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [mem_range, mem_Ico] at hq ⊢
      omega
    · intro n hn
      simp only [mem_range, mem_Ico] at hn ⊢
      omega
    · intro q _
      simp
    · intro n hn
      simp only [mem_Ico] at hn
      omega
    · intro q _
      rfl
  have htermImpl : ∀ q ≤ p, ν ((Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s)) ≤ 2 ^ (q + s) * K ^ (p - q) := by
    intro q hq
    have hpowImpl : ∀ j ≤ q + s, ∀ P : PowerSeries R, (∀ n, ν (coeff n P) ≤ 2 ^ j / (1 / K) ^ n) →
        ν (coeff (p - q) P) ≤ 2 ^ (q + s) * K ^ (p - q) := by
      intro j hj P hP
      refine (hP _).trans ?_
      rw [one_div, inv_pow, div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    by_cases hqs : s ≤ q
    · have hn : ((q : ℤ) - s) = ((q - s : ℕ) : ℤ) := by omega
      rw [hn, hWpos, singleEqPowerSeries]
      simp only [show ((q - s : ℕ) : ℤ) ≤ (p : ℤ) - s by omega, ↓reduceIte]
      have : (((p : ℤ) - s) - ((q - s : ℕ) : ℤ)).toNat = p - q := by omega
      rw [this]
      exact hpowImpl (q - s) (by omega) _ fun n => (hbdImpl (q - s) n).1
    · have hn : ((q : ℤ) - s) = -((s - q : ℕ) : ℤ) := by omega
      rw [hn, hDominantPartEqBy, singleEqPowerSeries]
      simp only [show -((s - q : ℕ) : ℤ) ≤ (p : ℤ) - s by omega, ↓reduceIte]
      have : (((p : ℤ) - s) - -((s - q : ℕ) : ℤ)).toNat = p - q := by omega
      rw [this]
      exact hpowImpl (s - q) (by omega) _ fun n => (hbdImpl (s - q) n).2
  rw [hIcoIdentity_4]
  refine (Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans ?_
  refine (Finset.sum_le_sum fun q hq => ?_).trans ((rangeLePow_16 s a p hasImpl).trans ?_)
  · have hq' : q ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hq)
    refine (map_mul_le_mul ν _ _).trans ?_
    have h1 : ν (z.coeff ((q : ℤ) - s)) ≤ 2 ^ (s * (q + 1)) := hz.2 q
    have h2 := htermImpl q hq'
    calc ν (z.coeff ((q : ℤ) - s)) * ν ((Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s))
        ≤ 2 ^ (s * (q + 1)) * (2 ^ (q + s) * K ^ (p - q)) :=
          mul_le_mul h1 h2 (apply_nonneg _ _) (by positivity)
      _ = _ := by rw [hLogIdentity_4]; ring
  · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
