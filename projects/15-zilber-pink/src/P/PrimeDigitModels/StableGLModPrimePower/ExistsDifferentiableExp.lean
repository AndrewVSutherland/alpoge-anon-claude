module

public import P.PrimeDigitModels.StableGLModPrimePower.Shift

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {η l : ℝ}

theorem indicatorBaseEqOne {μ : ℝ} (hμ : μ ∈ window η l) : windowIndicator η l μ = 1 := by simp [windowIndicator, hμ]

theorem indicatorBaseEqZero {μ : ℝ} (hμ : μ ∉ window η l) : windowIndicator η l μ = 0 := by simp [windowIndicator, hμ]

omit [Fact p.Prime] in
theorem valuePos_9 (h : IsAdmissibleWindow p η l) : 0 < lo η l := mul_pos (by linarith [h.expLeY]) (by linarith [h.eta_lt])

omit [Fact p.Prime] in
theorem expIdentity_21 (h : IsAdmissibleWindow p η l) : hiEnd η l = lo η l * Real.exp (windowMass η) := by
  have h1 : 0 < 1 - η / 4 := by linarith [h.eta_lt]
  rw [windowMass, Real.exp_log (div_pos (by linarith [h.eta_pos]) h1), lo, hiEnd, mul_assoc,
    mul_div_cancel₀ _ h1.ne']

section Dist
variable (B : WeightedProjectiveModel p M) (hm : B.m = logMeasure p) (h : IsAdmissibleWindow p η l) {d : FpSpace p} (hd : d ≠ 0)
  {a a' : ℝ → ℝ≥0} (ha : IsBoundedWeight p a) (ha' : IsBoundedWeight p a')
private theorem aevalMemAdjoin_2 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.icoEqZero

private theorem indicatorBaseIdentity_4 (μ : ℝ) : (windowIndicator η l μ : ℝ) ^ 2 = windowIndicator η l μ := by
  by_cases w : μ ∈ window η l <;> simp [windowIndicator, w]

private theorem integrableGtIndicatorIdentity (n : ℕ) (c : ℝ) :
    Integrable (fun μ => c * (μ ^ n * (windowIndicator η l μ : ℝ))) B.m := by
  refine Integrable.const_mul ?_ c
  convert ((continuous_pow n).integrableOn_Icc.mono_set (Set.Ioo_subset_Icc_self : window η l ⊆ _)
    |>.integrable_indicator (measurableSet_Ioo : MeasurableSet (window η l))) using 1
  · funext μ; by_cases w : μ ∈ window η l <;> simp_all [windowIndicator, window]
  · infer_instance

include hm h in
private theorem integralEqLog (f : ℝ → ℝ) (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = (A + b * μ) * windowIndicator η l μ) :
    ∫ μ, f μ ^ 2 ∂B.m =
      A ^ 2 * windowMass η + 2 * A * b * (hiEnd η l - lo η l) + b ^ 2 * ((hiEnd η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨h0, h1, h2⟩ := hm ▸ h.indicatorBaseIdentity
  have : ∫ μ, f μ ^ 2 ∂B.m = ∫ μ, A ^ 2 * (μ ^ 0 * (windowIndicator η l μ : ℝ))
      + 2 * A * b * (μ ^ 1 * windowIndicator η l μ) + b ^ 2 * (μ ^ 2 * windowIndicator η l μ) ∂B.m :=
    integral_congr_ae ((aevalMemAdjoin_2 B).mono fun μ hμ => by
      dsimp only; rw [e μ hμ, mul_pow, indicatorBaseIdentity_4]; ring)
  rw [this, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [pow_zero, one_mul, pow_one, h0, h1, h2]
  all_goals first
    | exact integrableGtIndicatorIdentity B _ _ | exact (integrableGtIndicatorIdentity B _ _).add (integrableGtIndicatorIdentity B _ _)

include hm h hd ha ha'
theorem distEqPow_2 (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * windowIndicator η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * windowMass η + 2 * A * b * (hiEnd η l - lo η l) + b ^ 2 * ((hiEnd η l ^ 2 - lo η l ^ 2) / 2) :=
  (distIdentity_42 B ha ha' hd).trans (integralEqLog B hm h _ A b e)

omit ha' in
theorem powIdentity_35 (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * windowIndicator η l μ) :
    radius (B.F a d) ^ 2 =
      A ^ 2 * windowMass η + 2 * A * b * (hiEnd η l - lo η l) + b ^ 2 * ((hiEnd η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [← matrixEqPow, B.matrixEqIntegral ha ha hd, ← integralEqLog B hm h _ A b e]
  simp only [sq]

theorem distLeReal {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * windowIndicator η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(windowMass η) := by
  have key : dist (B.F a d) (B.F a' d) ^ 2 ≤ c ^ 2 * windowMass η := by
    rw [distIdentity_42 B ha ha' hd, ← h.indicatorBaseIdentity.1, ← hm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (by simpa using integrableGtIndicatorIdentity (η := η) (l := l) B 0 (c ^ 2))
      ((aevalMemAdjoin_2 B).mono fun μ hμ => ?_)
    dsimp only
    rw [← indicatorBaseIdentity_4, ← mul_pow, ← sq_abs ((a μ : ℝ) - a' μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (e μ hμ) 2
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end Dist

def expEqPow_2 (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def existsDifferentiableExp (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem smulMeasurableRealToNNReal (hγ : IsBoundedWeight p γ) (k : ℕ) : IsBoundedWeight p (expEqPow_2 k γ) :=
  ((IsBoundedWeight.const (k : ℝ≥0)).mul hγ).intermediateFieldGt measurable_real_toNNReal

theorem indicatorMeasurableSetSingleton (hγ : IsBoundedWeight p γ) : IsBoundedWeight p (existsDifferentiableExp γ) :=
  IsBoundedWeight.idImpl.indicatorInProof (hγ.1 (measurableSet_singleton 0).compl)

theorem toNNRealToNNRealLeIffLeCoeEq (h : γ μ = 0) : expEqPow_2 k γ μ = 0 ∧ existsDifferentiableExp γ μ = 0 := by
  simp [expEqPow_2, existsDifferentiableExp, h]

theorem mulIdentity_124 (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (expEqPow_2 k γ μ : ℝ) = k * γ μ - μ ∧ (existsDifferentiableExp γ μ : ℝ) = μ := by
  have hγ : γ μ ≠ 0 := fun e => by simp [e] at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := by rw [Real.toNNReal_le_iff_le_coe]; push_cast; linarith
  exact ⟨by simp [expEqPow_2, NNReal.coe_sub le, h0.le], by simp [existsDifferentiableExp, hγ, h0.le]⟩

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
