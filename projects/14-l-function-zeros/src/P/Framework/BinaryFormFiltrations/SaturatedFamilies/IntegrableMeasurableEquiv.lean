module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoGtMatrix
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiDegBound

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L] {χ ψ : L → ℝ} {x y : L2Filtration L}

def stepInProof_9 (χ : L → ℝ) (x : L2Filtration L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem stepIdentity_30 (int : Integrable (stepInProof_9 χ x)) :
    integratedDegree χ x = ∫ a, stepInProof_9 χ x a :=
  degIdentity_2 int

theorem ioiDegEqZero (h₀ : χ ⊥ = 0) : integratedDegree χ (0 : L2Filtration L) = 0 := by
  rw [integratedDegree, setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_,
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_, add_zero]
  · simp [stepEqBot, mem_Iic.1 ha]
  · simp [stepEqBot, not_le.2 (mem_Ioi.1 ha), h₀]

theorem mulIdentity_135 (c : ℝ) (χ : L → ℝ) (x : L2Filtration L) :
    integratedDegree (fun S => c * χ S) x = c * integratedDegree χ x := by
  simp only [integratedDegree, ← mul_sub, integral_const_mul, mul_add]

private theorem integralIdentity_30 {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (intermediateFieldAlgebraicNumbers : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  have e : (s.indicator fun a => f (a / t)) = fun a => s.indicator f (a / t) := by
    ext a
    by_cases h : a ∈ s <;> simp [indicator, h, intermediateFieldAlgebraicNumbers]
  rw [← integral_indicator hs, ← integral_indicator hs, e, Measure.integral_comp_div, abs_of_pos ht,
    smul_eq_mul]

theorem mulIdentity_265 (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : L2Filtration L) :
    integratedDegree χ (t • x) = t * integratedDegree χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [ioiDegEqZero h₀]
  have ht' : (0 : ℝ) < t := by positivity
  simp only [integratedDegree, stepBoundInProof ht]
  rw [integralIdentity_30 measurableSet_Ioi ht'
      (fun a => by simp [lt_div_iff₀ ht']) (fun a => χ (x.step a)),
    integralIdentity_30 measurableSet_Iic ht'
      (fun a => by simp [div_le_iff₀ ht']) (fun a => χ (x.step a) - χ ⊤),
    mul_add]

theorem stepIdentity_48 {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : L2Filtration L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [stepEqBot, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 ht)
  have e := lintegral_map_equiv (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
    (μ := volume)
  rw [show ⇑(MeasurableEquiv.mulRight₀ _ ht') = (· * (t : ℝ)⁻¹) from rfl,
    Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv] at e
  simpa [stepBoundInProof ht, div_eq_mul_inv] using e.symm

theorem subLeDist_25 {C : ℝ} (hC : 0 ≤ C) (evalBoundInProof : ∀ S T, χ S - χ T ≤ C * rankDistance S T)
    (hx : Integrable (stepInProof_9 χ x)) (hy : Integrable (stepInProof_9 χ y)) :
    integratedDegree χ x - integratedDegree χ y ≤ C * √(totalRank L) * dist x y := by
  rw [stepIdentity_30 hx, stepIdentity_30 hy, ← integral_sub hx hy]
  have hd := integrableLeDist x y
  calc _ ≤ ∫ a, C * rankDistance (x.step a) (y.step a) :=
        integral_mono (hx.sub hy) (hd.1.const_mul C) fun a => by
          simp only [stepInProof_9, Pi.sub_apply]; linarith [evalBoundInProof (x.step a) (y.step a)]
    _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hd.2 hC

theorem _root_.ArithmeticProofFramework.RealValuedLattice.subLeMul_3 {C : ℝ}
    (botValBotGt : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T)) (S T : L) :
    χ S - χ T ≤ C * rankDistance S T := by
  have hm : C * _ = C * _ := congrArg (C * ·) (RealValuedLattice.val_sup_add_val_inf S T)
  rw [rankDistance]
  linarith [botValBotGt S (S ⊓ T) inf_le_left, botValBotGt T (S ⊓ T) inf_le_right,
    le_abs_self (χ S - χ (S ⊓ T)), neg_abs_le (χ T - χ (S ⊓ T))]

theorem integrableStep {lo hi : ℝ → ℝ} (measurableGtENNReal : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (stepInProof_9 χ x) := by
  refine integrable_of_le_of_le (measurableGtENNReal.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => ?_) (.of_forall fun a => ?_)
    hlo hhi
  all_goals simp only [stepInProof_9]; linarith [le a]

theorem iccMembership_6 (A : ℝ≥0) (x : L2Filtration L) : x.truncate A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> simp only [stepIdentity_11, stepIdentity_23, stepEqBot, stepIdentity] <;>
    split_ifs <;> first
      | exact le_top | exact bot_le | exact inf_le_left | exact le_sup_left
      | (exfalso; linarith [A.coe_nonneg]) | simp

end L2Filtration
end ArithmeticProofFramework
