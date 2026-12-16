module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.RpowPosOfPosNEqTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}

theorem logLeSubalgebra (hx : 1 ≤ subalgebraInProof.x) (ν : Fin subalgebraInProof.N) (τ : L ≃ₐ[ℚ] L) :
    ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x,
        polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u ^ 2 * Real.exp (-u) ≤
      (subalgebraInProof.num ν : ℝ) ^ 2 * Real.exp (-((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η)) := by
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hη : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8
  have differentiableOnEqExp : 0 ≤ Real.log subalgebraInProof.x := Real.log_nonneg hx
  have hSubalgebraEqMulNonneg : 0 ≤ (subalgebraInProof.start ν : ℝ) * subalgebraInProof.η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hULtSubalgebra : ∀ u, u < (subalgebraInProof.start ν : ℝ) * subalgebraInProof.η →
      polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u = 0 := by
    intro u hu
    simp [polyInProof, not_le.mpr hu]
  have hPolyEqBy : ∀ u, polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u ^ 2 ≤ (subalgebraInProof.num ν : ℝ) ^ 2 := by
    intro u
    simp only [polyInProof]
    split_ifs
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast subalgebraInProof.hNumBound ν τ _) 2
    · rw [zero_pow two_ne_zero]
      positivity
  have hE : ∀ p q : ℝ, ∫ u in p..q, Real.exp (-u) = Real.exp (-p) - Real.exp (-q) := by
    intro p q
    rw [intervalIntegral.integral_comp_neg (fun u => Real.exp u), integral_exp]
  have hR : 0 ≤ (subalgebraInProof.num ν : ℝ) ^ 2 * Real.exp (-((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η)) := by positivity
  suffices H : ∀ f : ℝ → ℝ,
      (∀ u, f u = polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u ^ 2 * Real.exp (-u)) →
      ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, f u ≤ (subalgebraInProof.num ν : ℝ) ^ 2 * Real.exp (-((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η)) from
    H (fun u => polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u ^ 2 * Real.exp (-u)) (fun _ => rfl)
  intro f hfe
  have rEqZero : ∀ u, u < (subalgebraInProof.start ν : ℝ) * subalgebraInProof.η → f u = 0 := by
    intro u hu
    rw [hfe, hULtSubalgebra u hu]
    ring
  have hfb : ∀ u, f u ≤ (subalgebraInProof.num ν : ℝ) ^ 2 * Real.exp (-u) := by
    intro u
    rw [hfe]
    exact mul_le_mul_of_nonneg_right (hPolyEqBy u) (Real.exp_pos _).le
  by_cases hf : IntervalIntegrable f MeasureTheory.volume 0 (Real.log subalgebraInProof.x)
  swap
  · rw [intervalIntegral.integral_undef hf]
    exact hR
  rcases le_or_gt ((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η) (Real.log subalgebraInProof.x) with hle | hlt
  · have h1 : IntervalIntegrable f MeasureTheory.volume 0 ((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le hSubalgebraEqMulNonneg, Set.uIcc_of_le differentiableOnEqExp]
        exact Set.Icc_subset_Icc le_rfl hle)
    have h2 : IntervalIntegrable f MeasureTheory.volume ((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η) (Real.log subalgebraInProof.x) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le differentiableOnEqExp]
        exact Set.Icc_subset_Icc hSubalgebraEqMulNonneg le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have A : ∫ u in (0 : ℝ)..((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η), f u ≤
        ∫ u in (0 : ℝ)..((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η), (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hSubalgebraEqMulNonneg h1 intervalIntegrable_const
        (fun u hu => (rEqZero u hu.2).le)
    have B : ∫ u in ((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η)..Real.log subalgebraInProof.x, f u ≤
        ∫ u in ((subalgebraInProof.start ν : ℝ) * subalgebraInProof.η)..Real.log subalgebraInProof.x, (subalgebraInProof.num ν : ℝ) ^ 2 * Real.exp (-u) :=
      intervalIntegral.integral_mono_on hle h2
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u _ => hfb u)
    rw [intervalIntegral.integral_zero] at A
    rw [intervalIntegral.integral_const_mul, hE] at B
    have hpos : 0 ≤ (subalgebraInProof.num ν : ℝ) ^ 2 * Real.exp (-Real.log subalgebraInProof.x) := by positivity
    nlinarith
  · have A : ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, f u ≤ ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo differentiableOnEqExp hf intervalIntegrable_const
        (fun u hu => (rEqZero u (hu.2.trans hlt)).le)
    rw [intervalIntegral.integral_zero] at A
    linarith

end ArtinLSeries.RpowPosOfPosNEqTheory
