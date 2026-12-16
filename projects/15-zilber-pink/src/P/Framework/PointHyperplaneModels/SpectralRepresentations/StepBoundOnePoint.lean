module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation
public import P.Framework.PointHyperplaneModels.SpectralRepresentations.Isomorphic

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsFiniteMeasureLogbTheory
open BoundedWeight
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}
theorem pStrictBound : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem logbPrimeEqZero (μ : ℝ) : logbPrime_2 p 0 μ = 0 := by simp [logbPrime_2]
omit [Fact p.Prime] in
theorem logbPrimeEqLogb (ht : 0 < t) (μ : ℝ) :
    logbPrime_2 p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := by simp [logbPrime_2, ht.ne']
theorem tLeLogbPrime (ht : 0 < t) (hμ : 0 < μ) : t ≤ logbPrime_2 p t μ ∧ logbPrime_2 p t μ < p * t := by
  rw [logbPrimeEqLogb ht]; exact RpowLtRpowOfExponentLtRpowLogbTheory.zModIff pStrictBound ht hμ
theorem logbPrimeEqPow (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n)
    (h₂ : μ * (p : ℝ) ^ n < p * t) : logbPrime_2 p t μ = μ * (p : ℝ) ^ n := by
  rw [logbPrimeEqLogb ht, RpowLtRpowOfExponentLtRpowLogbTheory.isomorphicImpl pStrictBound hμ (RpowLtRpowOfExponentLtRpowLogbTheory.zModIff pStrictBound ht hμ) ⟨h₁, h₂⟩]
theorem logbPrimeIdentity (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : logbPrime_2 p t μ = μ := by
  simpa using logbPrimeEqPow (n := 0) ht (ht.trans_le h₁) (by simpa) (by simpa)
theorem logbPrimeIdentity_2 (hμ : 0 < μ) (ht : 0 ≤ t) : logbPrime_2 p t (p * μ) = logbPrime_2 p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [logbPrime_2]
  have hp : (0 : ℝ) < p := one_pos.trans pStrictBound
  have h := tLeLogbPrime ht (mul_pos hp hμ) (p := p)
  rw [logbPrimeEqLogb ht, mul_assoc, mul_left_comm, ← zpow_one_add₀ hp.ne'] at h ⊢
  exact (logbPrimeEqPow ht hμ h.1 h.2).symm
theorem logbPrimeIdentity_7 (ht : 0 < t) (hμ : 0 < μ) (h : logbPrime_2 p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, logbPrime_2 p s μ = logbPrime_2 p t μ := by
  have hp : (0 : ℝ) < p := one_pos.trans pStrictBound
  obtain ⟨h₁, h₂⟩ := tLeLogbPrime ht hμ (p := p)
  filter_upwards [Ioo_mem_nhds ((div_lt_iff₀ hp).2 (by linarith)) (h₁.lt_of_ne' h)] with s hs
  have h₀ := (div_pos (ht.trans_le h₁) hp).trans hs.1
  have := (div_lt_iff₀ hp).1 hs.1
  rw [logbPrimeEqLogb ht] at hs this ⊢
  exact logbPrimeEqPow h₀ hμ hs.2.le (by linarith)
omit [Fact p.Prime] in
theorem measurableGtLogbPrime {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun μ => logbPrime_2 p (f μ) μ :=
  Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul
    ((measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp
      ((hf.div measurable_id).log.div_const _).ceil))
def stepBoundOnePoint (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - logbPrime_2 p t μ|
omit [Fact p.Prime] in
theorem valueNonneg_252 : 0 ≤ stepBoundOnePoint p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem powEqLogbPrime : stepBoundOnePoint p t μ ^ 2 = ((p + 1) * t / 2 - logbPrime_2 p t μ) ^ 2 := sq_abs _
theorem mulBoundInProof_175 (ht : 0 ≤ t) (hμ : 0 < μ) : stepBoundOnePoint p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [stepBoundOnePoint, logbPrime_2]
  obtain ⟨h₁, h₂⟩ := tLeLogbPrime ht hμ (p := p)
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem addBound_411 (ht : 0 ≤ t) (hμ : 0 < μ) : stepBoundOnePoint p t μ ≤ (p + 1) / 2 * t :=
  (mulBoundInProof_175 ht hμ).trans (by linarith)
theorem powBoundInProof_731 (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) :
    stepBoundOnePoint p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [stepBoundOnePoint, logbPrime_2]; positivity
  have hp := pStrictBound (p := p)
  obtain ⟨h₁, h₂⟩ := tLeLogbPrime ht hμ (p := p)
  have hx : 0 ≤ μ * (p : ℝ) ^ n := by positivity
  rcases lt_trichotomy n ⌈Real.logb p (t / μ)⌉ with h | rfl | h
  · have h₃ := RpowLtRpowOfExponentLtRpowLogbTheory.powBoundInProof_462 hp hμ h
    rw [← logbPrimeEqLogb ht] at h₃
    have := lt_of_mul_lt_mul_left (h₃.trans_lt h₂) (by linarith)
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_abs_self _)
  · rw [stepBoundOnePoint, logbPrimeEqLogb ht]
  · have h₃ := RpowLtRpowOfExponentLtRpowLogbTheory.powBoundInProof_462 hp hμ h
    rw [← logbPrimeEqLogb ht] at h₃
    have := mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ p)
    have := le_mul_of_one_le_left (ht.le.trans h₁) hp.le
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (neg_le_abs _)
theorem addBound_355 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    stepBoundOnePoint p t μ ≤ stepBoundOnePoint p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa [abs_of_nonneg ht, stepBoundOnePoint, logbPrime_2] using addBound_411 ht hμ
  have h := abs_sub_abs_le_abs_sub ((p + 1) * t / 2 - logbPrime_2 p s μ) ((p + 1) * s / 2 - logbPrime_2 p s μ)
  rw [show (p + 1) * t / 2 - logbPrime_2 p s μ - ((p + 1) * s / 2 - logbPrime_2 p s μ)
    = (p + 1) / 2 * (t - s) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (p + 1) / 2)] at h
  have := powBoundInProof_731 ht hμ ⌈Real.logb p (s / μ)⌉ (p := p)
  rw [← logbPrimeEqLogb hs] at this
  unfold stepBoundOnePoint at *
  linarith
theorem addBoundAbsSubComm (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |stepBoundOnePoint p t μ - stepBoundOnePoint p s μ| ≤ (p + 1) / 2 * |t - s| :=
  abs_sub_le_iff.2 ⟨by linarith [addBound_355 hs ht hμ (p := p)],
    by rw [abs_sub_comm t s]; linarith [addBound_355 ht hs hμ (p := p)]⟩
theorem addBoundSqSubSq (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |stepBoundOnePoint p t μ ^ 2 - stepBoundOnePoint p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h := add_le_add (addBound_411 ht hμ (p := p)) (addBound_411 hs hμ (p := p))
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg valueNonneg_252 valueNonneg_252)]
  calc _ ≤ ((p + 1) / 2 * t + (p + 1) / 2 * s) * ((p + 1) / 2 * |t - s|) :=
        mul_le_mul h (addBoundAbsSubComm hs ht hμ) (abs_nonneg _)
          ((add_nonneg valueNonneg_252 valueNonneg_252).trans h)
    _ = _ := by ring
omit [Fact p.Prime] in
theorem mulIdentity_557 (hμ : 0 < μ) : stepBoundOnePoint p t μ = μ * stepBoundOnePoint p (t / μ) 1 := by
  have : (p + 1) * t / 2 - logbPrime_2 p t μ = μ * ((p + 1) * (t / μ) / 2 - logbPrime_2 p (t / μ) 1) := by
    simp only [logbPrime_2, div_one, div_eq_zero_iff, hμ.ne', or_false]
    split_ifs with h0
    · simp [h0]
    · field_simp
  rw [stepBoundOnePoint, stepBoundOnePoint, this, abs_mul, abs_of_pos hμ]
theorem continuousOnIoi (ht : 0 ≤ t) : ContinuousOn (stepBoundOnePoint p t) (Ioi 0) := by
  have hL : LipschitzOnWith (Real.toNNReal ((p + 1) / 2)) (stepBoundOnePoint p · 1) (Ici 0) :=
    .of_dist_le_mul fun u hu v hvImpl => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact addBoundAbsSubComm hvImpl hu one_pos
  exact (continuousOn_id.mul (hL.continuousOn.comp (continuousOn_const.div continuousOn_id
    fun _ hx => hx.ne') fun _ hx => div_nonneg ht hx.le)).congr fun μ hμ => mulIdentity_557 hμ
section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem primeMeasurable (γ : BoundedWeight (p := p)) : γ.measureLogbPrime m = ∫ μ, 2 * stepBoundOnePoint p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [BoundedWeight.measureLogbPrime, powEqLogbPrime]
include h
omit [Fact p.Prime] in
theorem integrableInProof_3 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) : Integrable f m :=
  .of_bound hf.aestronglyMeasurable C (by filter_upwards [mem_ae_iff.2 h] with μ hμ using hC μ hμ)
theorem integrableMeasurable (γ : BoundedWeight (p := p)) :
    Integrable (fun μ => 2 * stepBoundOnePoint p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨B, hB⟩ := γ.2.2
  have hγ := γ.2.1.coe_nnreal_real
  refine integrableInProof_3 h (((continuous_abs.measurable.comp (((hγ.const_mul _).div_const _).sub
    (measurableGtLogbPrime hγ))).pow_const 2).const_mul 2) (2 * ((p + 1) / 2 * B) ^ 2) fun μ hμ => ?_
  have := (addBound_411 (p := p) (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hB ⟨μ, hμ, rfl⟩)) (by positivity))
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exacts [valueNonneg_252, this]
end Integral
end ArithmeticProofFramework.ResidueGeometry.IsFiniteMeasureLogbTheory
