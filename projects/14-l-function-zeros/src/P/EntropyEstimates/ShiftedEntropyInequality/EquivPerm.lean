module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open MeasureTheory

noncomputable section

namespace ArtinLSeries.FractAddIntCastFractFractTheory

def equivPerm (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2

theorem maxEqEquivPerm_3 {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * equivPerm (2 * t) + equivPerm t + equivPerm (5 * t) - 2 * equivPerm (3 * t) - equivPerm (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hcoordEach : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [equivPerm, Int.fract, hcoordEach]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 0 (by push_cast; linarith) (by push_cast; linarith),
    F 4 0 (by push_cast; linarith) (by push_cast; linarith),
    F 5 0 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem maxEqEquivPerm_6 {t : ℝ} (h0 : 1 / 5 ≤ t) (h1 : t < 1 / 4) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * equivPerm (2 * t) + equivPerm t + equivPerm (5 * t) - 2 * equivPerm (3 * t) - equivPerm (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hcoordEach : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [equivPerm, Int.fract, hcoordEach]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 0 (by push_cast; linarith) (by push_cast; linarith),
    F 4 0 (by push_cast; linarith) (by push_cast; linarith),
    F 5 1 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem maxEqEquivPerm_12 {t : ℝ} (h0 : 1 / 4 ≤ t) (h1 : t < 1 / 3) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * equivPerm (2 * t) + equivPerm t + equivPerm (5 * t) - 2 * equivPerm (3 * t) - equivPerm (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hcoordEach : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [equivPerm, Int.fract, hcoordEach]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 0 (by push_cast; linarith) (by push_cast; linarith),
    F 4 1 (by push_cast; linarith) (by push_cast; linarith),
    F 5 1 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem maxEqEquivPerm_2 {t : ℝ} (h0 : 1 / 3 ≤ t) (h1 : t < 2 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * equivPerm (2 * t) + equivPerm t + equivPerm (5 * t) - 2 * equivPerm (3 * t) - equivPerm (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hcoordEach : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [equivPerm, Int.fract, hcoordEach]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 1 (by push_cast; linarith) (by push_cast; linarith),
    F 5 1 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem maxEqEquivPerm_10 {t : ℝ} (h0 : 2 / 5 ≤ t) (h1 : t < 1 / 2) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * equivPerm (2 * t) + equivPerm t + equivPerm (5 * t) - 2 * equivPerm (3 * t) - equivPerm (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hcoordEach : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [equivPerm, Int.fract, hcoordEach]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 1 (by push_cast; linarith) (by push_cast; linarith),
    F 5 2 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem maxEqEquivPerm_9 {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t < 3 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * equivPerm (2 * t) + equivPerm t + equivPerm (5 * t) - 2 * equivPerm (3 * t) - equivPerm (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hcoordEach : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [equivPerm, Int.fract, hcoordEach]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 2 (by push_cast; linarith) (by push_cast; linarith),
    F 5 2 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem maxEqEquivPerm_7 {t : ℝ} (h0 : 3 / 5 ≤ t) (h1 : t < 2 / 3) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * equivPerm (2 * t) + equivPerm t + equivPerm (5 * t) - 2 * equivPerm (3 * t) - equivPerm (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hcoordEach : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [equivPerm, Int.fract, hcoordEach]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 2 (by push_cast; linarith) (by push_cast; linarith),
    F 5 3 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem maxEqEquivPerm_8 {t : ℝ} (h0 : 2 / 3 ≤ t) (h1 : t < 3 / 4) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * equivPerm (2 * t) + equivPerm t + equivPerm (5 * t) - 2 * equivPerm (3 * t) - equivPerm (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hcoordEach : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [equivPerm, Int.fract, hcoordEach]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 2 (by push_cast; linarith) (by push_cast; linarith),
    F 4 2 (by push_cast; linarith) (by push_cast; linarith),
    F 5 3 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem maxEqEquivPerm_5 {t : ℝ} (h0 : 3 / 4 ≤ t) (h1 : t < 4 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * equivPerm (2 * t) + equivPerm t + equivPerm (5 * t) - 2 * equivPerm (3 * t) - equivPerm (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hcoordEach : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [equivPerm, Int.fract, hcoordEach]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 2 (by push_cast; linarith) (by push_cast; linarith),
    F 4 3 (by push_cast; linarith) (by push_cast; linarith),
    F 5 3 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem maxEqEquivPerm_11 {t : ℝ} (h0 : 4 / 5 ≤ t) (h1 : t < 1) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * equivPerm (2 * t) + equivPerm t + equivPerm (5 * t) - 2 * equivPerm (3 * t) - equivPerm (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have hcoordEach : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [equivPerm, Int.fract, hcoordEach]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 2 (by push_cast; linarith) (by push_cast; linarith),
    F 4 3 (by push_cast; linarith) (by push_cast; linarith),
    F 5 4 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem maxEqEquivPerm_4 {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * equivPerm (2 * t) + equivPerm t + equivPerm (5 * t) - 2 * equivPerm (3 * t) - equivPerm (4 * t) := by
  rcases lt_or_ge t (1 / 5) with c | c
  · exact maxEqEquivPerm_3 (by linarith) c
  rcases lt_or_ge t (1 / 4) with c | c
  · exact maxEqEquivPerm_6 (by linarith) c
  rcases lt_or_ge t (1 / 3) with c | c
  · exact maxEqEquivPerm_12 (by linarith) c
  rcases lt_or_ge t (2 / 5) with c | c
  · exact maxEqEquivPerm_2 (by linarith) c
  rcases lt_or_ge t (1 / 2) with c | c
  · exact maxEqEquivPerm_10 (by linarith) c
  rcases lt_or_ge t (3 / 5) with c | c
  · exact maxEqEquivPerm_9 (by linarith) c
  rcases lt_or_ge t (2 / 3) with c | c
  · exact maxEqEquivPerm_7 (by linarith) c
  rcases lt_or_ge t (3 / 4) with c | c
  · exact maxEqEquivPerm_8 (by linarith) c
  rcases lt_or_ge t (4 / 5) with c | c
  · exact maxEqEquivPerm_5 (by linarith) c
  exact maxEqEquivPerm_11 c h1

theorem maxEqEquivPerm (y : ℝ) :
    max 0 (1 - 2 * |3 * y - 1 - ⌊2 * y⌋ - ⌊y⌋| - |4 * y - 1 - 2 * ⌊2 * y⌋|) / 2 =
      2 * equivPerm (2 * y) + equivPerm y + equivPerm (5 * y) - 2 * equivPerm (3 * y) - equivPerm (4 * y) := by
  have hs : ∀ k : ℤ, equivPerm ((k : ℝ) * y) = equivPerm ((k : ℝ) * Int.fract y) := by
    intro k
    unfold equivPerm
    have e : (k : ℝ) * y = k * Int.fract y + ((k * ⌊y⌋ : ℤ) : ℝ) := by
      push_cast; unfold Int.fract; ring
    rw [e, Int.fract_add_intCast]
  have h2 : ⌊2 * y⌋ = ⌊2 * Int.fract y⌋ + 2 * ⌊y⌋ := by
    rw [show 2 * y = 2 * Int.fract y + ((2 * ⌊y⌋ : ℤ) : ℝ) by push_cast; unfold Int.fract; ring,
      Int.floor_add_intCast]
  have hy : equivPerm y = equivPerm (Int.fract y) := by unfold equivPerm; rw [Int.fract_fract]
  have s2 := hs 2
  have s3Impl := hs 3
  have s4Impl := hs 4
  have cardGt := hs 5
  push_cast at s2 s3Impl s4Impl cardGt
  have e3Impl : 3 * y - 1 - (⌊2 * y⌋ : ℝ) - ⌊y⌋ = 3 * Int.fract y - 1 - ⌊2 * Int.fract y⌋ := by
    rw [h2]; push_cast; unfold Int.fract; ring
  have e4 : 4 * y - 1 - 2 * (⌊2 * y⌋ : ℝ) = 4 * Int.fract y - 1 - 2 * ⌊2 * Int.fract y⌋ := by
    rw [h2]; push_cast; unfold Int.fract; ring
  rw [e3Impl, e4, s2, s3Impl, s4Impl, cardGt, hy]
  exact maxEqEquivPerm_4 (Int.fract_nonneg y) (Int.fract_lt_one y)

theorem equivPermNonneg (t : ℝ) : 0 ≤ equivPerm t ∧ equivPerm t ≤ 1 / 8 := by
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  unfold equivPerm
  constructor <;> nlinarith [sq_nonneg (2 * Int.fract t - 1)]

theorem measurableEquivPerm : Measurable equivPerm := by
  unfold equivPerm
  exact Measurable.div_const (Measurable.mul measurable_fract (measurable_const.sub measurable_fract)) 2

theorem intervalIntegrableGtEquivPerm (χ a b : ℝ) : IntervalIntegrable (fun x => equivPerm (χ / x)) volume a b := by
  have hm : Measurable (fun x : ℝ => equivPerm (χ / x)) :=
    measurableEquivPerm.comp (measurable_const.div measurable_id)
  have hb : ∀ x : ℝ, ‖equivPerm (χ / x)‖ ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := equivPermNonneg (χ / x)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    linarith
  constructor <;>
    exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
      (ae_of_all _ hb)

theorem equivPermIdentity_55 {χ : ℝ} (hχ : 0 < χ) :
    ∫ x in (0 : ℝ)..χ, equivPerm (χ / x) = χ * ∫ s in (0 : ℝ)..1, equivPerm (1 / s) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := χ)
    (fun s => equivPerm (1 / s)) (inv_ne_zero hχ.ne')
  simp only [mul_zero, inv_mul_cancel₀ hχ.ne', inv_inv, smul_eq_mul] at h
  rw [← h]
  congr 1
  funext x
  congr 1
  field_simp

theorem equivPermEqLog {χ : ℝ} (hχ : 0 < χ) (h1 : χ ≤ 1) :
    ∫ x in χ..1, equivPerm (χ / x) = (χ ^ 2 - χ * Real.log χ - χ) / 2 := by
  have hpos : ∀ x ∈ Set.uIcc χ 1, 0 < x := fun x hx => by
    rw [Set.uIcc_of_le h1] at hx
    exact lt_of_lt_of_le hχ hx.1
  have heq : Set.EqOn (fun x => equivPerm (χ / x)) (fun x => (χ * x⁻¹ + χ ^ 2 * (-(x ^ 2)⁻¹)) / 2)
      (Set.uIcc χ 1) := by
    intro x hx
    have hx0 := hpos x hx
    rw [Set.uIcc_of_le h1] at hx
    have hle : χ / x ≤ 1 := (div_le_one hx0).mpr hx.1
    simp only [equivPerm]
    rcases hle.eq_or_lt with he | hlt
    · have hxe : x = χ := by
        field_simp at he
        linarith
      subst hxe
      rw [div_self hχ.ne']
      simp
      field_simp
      ring
    · rw [Int.fract_eq_self.mpr ⟨div_nonneg hχ.le hx0.le, hlt⟩]
      field_simp
      ring
  rw [intervalIntegral.integral_congr heq]
  have hd : ∀ x ∈ Set.uIcc χ 1, HasDerivAt (fun x => (χ * Real.log x + χ ^ 2 * x⁻¹) / 2)
      ((χ * x⁻¹ + χ ^ 2 * (-(x ^ 2)⁻¹)) / 2) x := fun x hx => by
    have hx0 := (hpos x hx).ne'
    exact (((Real.hasDerivAt_log hx0).const_mul χ).add
      ((hasDerivAt_inv hx0).const_mul (χ ^ 2))).div_const 2
  have hc : ContinuousOn (fun x : ℝ => (χ * x⁻¹ + χ ^ 2 * (-(x ^ 2)⁻¹)) / 2) (Set.uIcc χ 1) := by
    apply ContinuousOn.div_const
    apply ContinuousOn.add
    · exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => (hpos x hx).ne')
    · apply continuousOn_const.mul
      apply ContinuousOn.neg
      exact ((continuous_pow 2).continuousOn).inv₀ fun x hx => pow_ne_zero 2 (hpos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [Real.log_one]
  field_simp
  ring

theorem equivPermIdentity_7 {χ : ℝ} (hχ : 0 < χ) (h1 : χ ≤ 1) :
    ∫ x in (0 : ℝ)..1, equivPerm (χ / x) =
      χ * (∫ s in (0 : ℝ)..1, equivPerm (1 / s)) + (χ ^ 2 - χ * Real.log χ - χ) / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrableGtEquivPerm χ 0 χ) (intervalIntegrableGtEquivPerm χ χ 1),
    equivPermIdentity_55 hχ, equivPermEqLog hχ h1]


end ArtinLSeries.FractAddIntCastFractFractTheory
