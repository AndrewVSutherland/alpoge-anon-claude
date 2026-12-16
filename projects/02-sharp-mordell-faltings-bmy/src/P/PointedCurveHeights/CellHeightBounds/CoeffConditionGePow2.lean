import P.PointedCurveHeights.CurvesDiscsAndForms.NotInPrime

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds.LeadingCoeffEqOrderMulTheory

variable {k : Type} [Field k]

theorem coeffConditionIffOrder {a : ℕ} {y : k⸨X⸩} :
    CoeffCondition_2 a y ↔ y ≠ 0 ∧ y.order = -(a : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y ≠ 0 := fun h => by simp [h] at h1
    have hle : y.order ≤ -(a : ℤ) :=
      HahnSeries.order_le_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)
    have hgeImpl : -(a : ℤ) ≤ y.order := by
      by_contra h
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (not_le.mp h))
    have ho : y.order = -(a : ℤ) := le_antisymm hle hgeImpl
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (ho ▸ hn)⟩
    rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

theorem coeffCondition_2 {a b : ℕ} {x y : k⸨X⸩} (hx : CoeffCondition_2 a x) (hy : CoeffCondition_2 b y) : CoeffCondition_2 (a + b) (x * y) := by
  rw [coeffConditionIffOrder] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨hy0, hyo, uniformPoints_2⟩ := hy
  refine ⟨mul_ne_zero hx0 hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hx0 hy0, hxo, hyo]; push_cast; ring
  · rw [HahnSeries.leadingCoeff_mul, hxl, uniformPoints_2, one_mul]

theorem coeffCondition_6 {a : ℕ} {x : k⸨X⸩} (hx : CoeffCondition_2 a x) (n : ℕ) : CoeffCondition_2 (a * n) (x ^ n) := by
  induction n with
  | zero =>
    simp only [mul_zero, pow_zero]
    exact ⟨by simp, fun m hm => by
      simp only [CharP.cast_eq_zero, neg_zero] at hm
      simp [HahnSeries.coeff_one, hm.ne]⟩
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact coeffCondition_2 ih hx

theorem coeffCondition_37 {a b : ℕ} {y z : k⸨X⸩} (hab : b ≤ a) (hx : CoeffCondition_2 a (y * z)) (hz : CoeffCondition_2 b z) :
    CoeffCondition_2 (a - b) y := by
  rw [coeffConditionIffOrder] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨hz0Impl, hzo, hzlImpl⟩ := hz
  have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
  refine ⟨hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy0 hz0Impl, hzo] at hxo
    push_cast [hab]; linarith
  · rw [HahnSeries.leadingCoeff_mul, hzlImpl, mul_one] at hxl; exact hxl

theorem vEqOne {e : k⸨X⸩} {n : ℕ} (he : CoeffCondition_2 0 e) (hn : (n : k) ≠ 0) (hpowImpl : e ^ n = 1) :
    e = 1 := by
  have hsum : (∑ i ∈ Finset.range n, e ^ i) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : k⸨X⸩ => x.coeff 0) h
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
    have hc : ∀ i, (e ^ i).coeff 0 = 1 := fun i => by
      have := (coeffCondition_6 he i).1
      simpa using this
    simp only [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
    exact hn h0
  have h := geom_sum_mul e n
  rw [hpowImpl, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hsum)

theorem natDegreeEqZMod {g : ℕ} (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), CoeffCondition_2 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
    ∃ T : k⸨X⸩, CoeffCondition_2 1 T ∧ ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), T ^ j = Y j := by
  have h0 : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have h1 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have hY0Impl := hY _ h0
  have hHahnSeriesIdentity := hY _ h1
  have hMulDistinct_8 : Y (2 * g) ≠ 0 := (coeffConditionIffOrder.mp hY0Impl).1
  set T := Y (2 * g + 1) * (Y (2 * g))⁻¹ with hTdef
  have hT : T * Y (2 * g) = Y (2 * g + 1) := by rw [hTdef, mul_assoc, inv_mul_cancel₀ hMulDistinct_8, mul_one]
  have hTm : CoeffCondition_2 1 T := by
    have := coeffCondition_37 (a := 2 * g + 1) (b := 2 * g) (by omega) (hT ▸ hHahnSeriesIdentity) hY0Impl
    simpa using this
  have hT2Impl : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ h0
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, ← e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ hMulDistinct_8) this
  have coefficientNormMvPolynomial : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, hT2Impl, mul_comm, hT]
  refine ⟨T, hTm, fun j hj => ?_⟩
  have hTj : CoeffCondition_2 j (T ^ j) := by simpa using coeffCondition_6 hTm j
  have hPowNePowNeZero_10 : T ^ j ≠ 0 := (coeffConditionIffOrder.mp hTj).1
  set e := Y j * (T ^ j)⁻¹ with hedef
  have he : e * T ^ j = Y j := by rw [hedef, mul_assoc, inv_mul_cancel₀ hPowNePowNeZero_10, mul_one]
  have hem : CoeffCondition_2 0 e := by
    have := coeffCondition_37 (a := j) (b := j) le_rfl (he ▸ hY j hj) hTj
    simpa using this
  have hpowImpl : e ^ (2 * g + 1) = 1 := by
    have h := hrel j hj
    rw [← he, mul_pow, ← coefficientNormMvPolynomial, ← pow_mul, ← pow_mul, mul_comm j] at h
    exact (mul_eq_right₀ (pow_ne_zero _ (coeffConditionIffOrder.mp hTm).1)).mp h
  rw [← he, vEqOne hem hn hpowImpl, one_mul]

theorem coeffConditionGePow {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ CoeffCondition_2 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
    ∃ T : k⸨X⸩, CoeffCondition_2 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ A := by
  obtain ⟨T, hT, hTY⟩ := natDegreeEqZMod hn Y (fun j hj => (hY j hj).2) hrel
  refine ⟨T, hT, fun j hj => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj' : j ≤ 4 * g + 1
    · rw [hTY j ⟨hj, hj'⟩]; exact (hY j ⟨hj, hj'⟩).1
    · have e : j = (2 * g + 1) + (j - (2 * g + 1)) := by omega
      rw [e, pow_add]
      exact A.mul_mem (by rw [hTY _ ⟨by omega, by omega⟩]; exact (hY _ ⟨by omega, by omega⟩).1)
        (ih _ (by omega) (by omega))

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds.LeadingCoeffEqOrderMulTheory
