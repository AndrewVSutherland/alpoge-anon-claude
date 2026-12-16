import P.PointedCurveHeights.CellHeightBounds.CoeffConditionGePow2

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds.MulEqRightEqOrLtOfLeTheory

open LeadingCoeffEqOrderMulTheory

variable {k : Type} [Field k]

theorem natDegreeEqZMod {g : ℕ} (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), CoeffCondition_2 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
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
  have hT0Impl : T ≠ 0 := (coeffConditionIffOrder.mp hTm).1
  have hT2Impl : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ ⟨le_rfl, by omega⟩
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ hMulDistinct_8) this
  have coefficientNormMvPolynomial : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, hT2Impl, mul_comm, hT]
  have step : ∀ j, 2 * g + 1 ≤ j → j ≤ 4 * g + 1 → T ^ j = Y j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact coefficientNormMvPolynomial
    | succ j hj ih =>
      intro hj'
      have ih := ih (by omega)
      have hmonImpl := hY (j + 1) ⟨by omega, hj'⟩
      have hTj : CoeffCondition_2 (j + 1) (T ^ (j + 1)) := by simpa using coeffCondition_6 hTm (j + 1)
      have hPowNePowNeZero_10 : T ^ (j + 1) ≠ 0 := pow_ne_zero _ hT0Impl
      set e := Y (j + 1) * (T ^ (j + 1))⁻¹ with hedef
      have he : e * T ^ (j + 1) = Y (j + 1) := by rw [hedef, mul_assoc, inv_mul_cancel₀ hPowNePowNeZero_10, mul_one]
      have hem : CoeffCondition_2 0 e := by
        have := coeffCondition_37 (a := j + 1) (b := j + 1) le_rfl (he ▸ hmonImpl) hTj
        simpa using this
      have hpowImpl : e ^ j = 1 := by
        have h := hrel j ⟨by omega, by omega⟩
        rw [← he, ← ih, mul_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1) j] at h
        exact (mul_eq_right₀ (pow_ne_zero _ hT0Impl)).mp h
      rw [← he, vEqOne hem (hn j (by omega) (by omega)) hpowImpl, one_mul]
  refine ⟨T, hTm, fun j hj => ?_⟩
  rcases Nat.eq_or_lt_of_le hj.1 with h | h
  · rw [← h]; exact hT2Impl
  · exact step j h hj.2

theorem coeffConditionGePow {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0)
    (Y : ℕ → k⸨X⸩) (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ CoeffCondition_2 j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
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

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds.MulEqRightEqOrLtOfLeTheory
