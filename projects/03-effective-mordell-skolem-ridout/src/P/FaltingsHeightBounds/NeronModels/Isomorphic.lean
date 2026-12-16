module
public import P.FaltingsHeightBounds.NeronModels.NumberFieldHeightOneSpectrum2
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.Data.Int.WithZero
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.LogConditionCondition
open scoped WithZero

variable {L : Type} [Field L] {g : ℕ} (v : Valuation L ℤᵐ⁰) (q : ℤᵐ⁰)

def ReducedBaseCondition (F : MvPowerSeries (Fin g) L) : Prop := ∀ α, v (MvPowerSeries.coeff α F) ≤ q ^ α.degree

variable {v q}

theorem MvPowerSeriesCoeffCondition.isomorphicImpl {F : MvPowerSeries (Fin g) L} {a b : ℤᵐ⁰} (ha : MvPowerSeriesCoeffCondition v F a)
    (hb : MvPowerSeriesCoeffCondition v F b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  exact le_antisymm (hα ▸ hb.1 α) (hβ ▸ ha.1 β)

theorem MvPowerSeriesCoeffCondition.iffGIdentity {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : MvPowerSeriesCoeffCondition v F a) :
    a = 0 ↔ F = 0 := by
  constructor
  · rintro rfl
    exact MvPowerSeries.ext fun n => by simpa using le_antisymm (ha.1 n) zero_le'
  · rintro rfl
    obtain ⟨α, hα⟩ := ha.2
    simpa using hα.symm

theorem mvPowerSeries_45 : MvPowerSeriesCoeffCondition v (0 : MvPowerSeries (Fin g) L) 0 :=
  ⟨fun β => by simp, 0, by simp⟩

theorem mvPowerSeries_26 : MvPowerSeriesCoeffCondition v (1 : MvPowerSeries (Fin g) L) 1 := by
  classical
  refine ⟨fun β => ?_, 0, by simp [MvPowerSeries.coeff_one]⟩
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> simp

theorem mvPowerSeries_33 {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : MvPowerSeriesCoeffCondition v F a) (c : L) :
    MvPowerSeriesCoeffCondition v (MvPowerSeries.C c * F) (v c * a) := by
  refine ⟨fun β => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_C_mul, map_mul]
    exact mul_le_mul' le_rfl (ha.1 β)
  · obtain ⟨α, hα⟩ := ha.2
    exact ⟨α, by rw [MvPowerSeries.coeff_C_mul, map_mul, hα]⟩

theorem existsMvPowerSeriesCoeff (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : ReducedBaseCondition v q F) :
    ∃ a, MvPowerSeriesCoeffCondition v F a := by
  by_cases h0 : F = 0
  · exact ⟨0, h0 ▸ mvPowerSeries_45⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α, MvPowerSeries.coeff α F ≠ 0 := by
    by_contra! h
    exact h0 (MvPowerSeries.ext fun n => by simp [h n])
  have hc : v (MvPowerSeries.coeff α₀ F) ≠ 0 := (Valuation.ne_zero_iff v).2 hα₀
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hc)
  let S : Finset (Fin g →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)
  have finsuppSingle_53 : ∀ β ∉ S, v (MvPowerSeries.coeff β F) < v (MvPowerSeries.coeff α₀ F) := by
    intro β hβ
    have hdegImpl : N ≤ β.degree := by
      simp only [S, Finset.mem_Iic, Finsupp.le_def, not_forall, not_le] at hβ
      obtain ⟨j, hj⟩ := hβ
      rw [Finsupp.degree_eq_sum]
      exact (le_of_lt (by simpa using hj)).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j))
    calc v (MvPowerSeries.coeff β F) ≤ q ^ β.degree := hF β
      _ ≤ q ^ N := pow_le_pow_right_of_le_one' hq.le hdegImpl
      _ < _ := by simpa using hN
  have hByIdentity_275 : α₀ ∈ S := by
    by_contra h
    exact lt_irrefl _ (finsuppSingle_53 α₀ h)
  obtain ⟨α₁, hExistsMaxImageMvPowerSeries, hmax⟩ := Finset.exists_max_image S (fun β => v (MvPowerSeries.coeff β F)) ⟨α₀, hByIdentity_275⟩
  refine ⟨v (MvPowerSeries.coeff α₁ F), fun β => ?_, α₁, rfl⟩
  by_cases hβ : β ∈ S
  · exact hmax β hβ
  · exact (finsuppSingle_53 β hβ).le.trans (hmax α₀ hByIdentity_275)

open Classical in
variable (v) in
def hrankHsupp (F : MvPowerSeries (Fin g) L) : ℤᵐ⁰ :=
  if h : ∃ a, MvPowerSeriesCoeffCondition v F a then h.choose else 0

theorem MvPowerSeriesCoeffCondition.hrankHsuppEqA {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : MvPowerSeriesCoeffCondition v F a) :
    hrankHsupp v F = a := by
  have h : ∃ a, MvPowerSeriesCoeffCondition v F a := ⟨a, ha⟩
  rw [hrankHsupp, dif_pos h]
  exact h.choose_spec.isomorphicImpl ha

theorem hrankHsupp_2 (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : ReducedBaseCondition v q F) :
    MvPowerSeriesCoeffCondition v F (hrankHsupp v F) := by
  obtain ⟨a, ha⟩ := existsMvPowerSeriesCoeff hq hF
  rwa [ha.hrankHsuppEqA]

variable {A : Type} [CommRing A] (τ : A →+* MvPowerSeries (Fin g) L)

def valuationMvPolynomial (hq : q < 1) (hτ : ∀ r, ReducedBaseCondition v q (τ r)) (hG : LinearOrderedCommGroupWithZeroInProof) : Valuation A ℤᵐ⁰ where
  toFun r := hrankHsupp v (τ r)
  map_zero' := by rw [map_zero]; exact mvPowerSeries_45.hrankHsuppEqA
  map_one' := by rw [map_one]; exact mvPowerSeries_26.hrankHsuppEqA
  map_mul' r s := by
    rw [map_mul]
    exact (hG L ℤᵐ⁰ g v _ _ _ _ (hrankHsupp_2 hq (hτ r))
      (hrankHsupp_2 hq (hτ s))).hrankHsuppEqA
  map_add_le_max' r s := by
    obtain ⟨α, hα⟩ := (hrankHsupp_2 hq (hτ (r + s))).2
    show hrankHsupp v (τ (r + s)) ≤ max (hrankHsupp v (τ r)) (hrankHsupp v (τ s))
    rw [← hα, map_add, map_add]
    exact (v.map_add _ _).trans (max_le_max ((hrankHsupp_2 hq (hτ r)).1 α)
      ((hrankHsupp_2 hq (hτ s)).1 α))

theorem hrankHsuppIdentity (hq : q < 1) (hτ : ∀ r, ReducedBaseCondition v q (τ r)) (hG : LinearOrderedCommGroupWithZeroInProof) (r : A) :
    valuationMvPolynomial τ hq hτ hG r = hrankHsupp v (τ r) := rfl

end Arithmetic.AbelianHeights.Neron.LogConditionCondition
