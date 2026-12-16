module
public import P.WittLinearExtension.WittFrames.ValueEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.OnePointConeTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory

variable {p : ℕ} [Fact p.Prime]

def toNNRealInProof_14 (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (μ : ℝ) : ℝ :=
  2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
    ((μ.toNNReal * onePointZMod_7 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2

theorem continuousOnePoint (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => (onePointZMod_7 N ω : ℝ) := by
  rw [Metric.continuous_iff]
  intro ω ε hε
  refine ⟨ε / (N.card + 1), by positivity, fun ω' h => ?_⟩
  rw [Real.dist_eq]
  have hc : (0 : ℝ) ≤ N.card := by positivity
  calc |(onePointZMod_7 N ω' : ℝ) - onePointZMod_7 N ω| ≤ ∑ v ∈ N, |(ω' v : ℝ) - ω v| := subLeSum N ω' ω
    _ ≤ ∑ _v ∈ N, ε / (N.card + 1) := Finset.sum_le_sum fun v _ => by
        have h' := (dist_le_pi_dist ω' ω v).trans_lt h
        rw [NNReal.dist_eq] at h'
        exact h'.le
    _ = N.card * (ε / (N.card + 1)) := by simp
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

theorem measurableToNNReal_3 (N : Finset (OnePoint (ZMod p))) {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hd : ∀ v, Measurable (d v)) (hc : ∀ v, Measurable (c v)) : Measurable (toNNRealInProof_14 N d c) := by
  have hq : Measurable fun μ : ℝ => fun v => d v μ / μ.toNNReal :=
    Measurable.of_eval fun v => by exact (hd v).div measurable_real_toNNReal
  have hs : Measurable fun μ : ℝ => (onePointZMod_7 N (fun v => d v μ / μ.toNNReal) : ℝ) :=
    (continuousOnePoint N).measurable.comp hq
  have hsum : Measurable fun μ : ℝ => ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) :=
    Finset.measurable_sum _ fun v _ =>
      ((hd v).coe_nnreal_real.div_const 2).add (hc v).coe_nnreal_real
  unfold toNNRealInProof_14
  push_cast
  exact (measurable_const.mul (hsum.pow_const 2)).add
    (((measurable_real_toNNReal.coe_nnreal_real.mul hs).pow_const 2).div_const 2)

theorem toNNRealNonneg (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (μ : ℝ) : 0 ≤ toNNRealInProof_14 N d c μ := by
  unfold toNNRealInProof_14
  positivity

theorem toNNRealLeCard {N : Finset (OnePoint (ZMod p))} {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    {D C μ : ℝ} (hμ : μ ∈ Set.Ico 1 (p : ℝ)) (hD : ∀ v ∈ N, (d v μ : ℝ) ≤ D)
    (hC : ∀ v ∈ N, (c v μ : ℝ) ≤ C) :
    toNNRealInProof_14 N d c μ ≤ 2 * (N.card * (D / 2 + C)) ^ 2 + (N.card * D) ^ 2 / 2 := by
  have hμ0 : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    linarith [hμ.1]
  have h1 : ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) ≤ N.card * (D / 2 + C) := by
    have := Finset.sum_le_sum fun v hvImpl => add_le_add (div_le_div_of_nonneg_right (hD v hvImpl) (by norm_num : (0:ℝ) ≤ 2)) (hC v hvImpl)
    simpa [mul_add] using this
  have h2 : ((μ.toNNReal * onePointZMod_7 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤ N.card * D := by
    have h3 : μ.toNNReal * onePointZMod_7 N (fun v => d v μ / μ.toNNReal) ≤ ∑ v ∈ N, d v μ := by
      calc μ.toNNReal * onePointZMod_7 N (fun v => d v μ / μ.toNNReal)
          ≤ μ.toNNReal * ∑ v ∈ N, d v μ / μ.toNNReal := by gcongr; exact sumBound_6 N _
        _ = ∑ v ∈ N, d v μ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => mul_div_cancel₀ _ hμ0
    calc ((μ.toNNReal * onePointZMod_7 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤ ∑ v ∈ N, (d v μ : ℝ) := by
          exact_mod_cast h3
      _ ≤ ∑ _v ∈ N, D := Finset.sum_le_sum hD
      _ = N.card * D := by simp
  unfold toNNRealInProof_14
  have h0 : 0 ≤ ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) := by positivity
  have h4 := pow_le_pow_left₀ h0 h1 2
  have h5 := pow_le_pow_left₀ (NNReal.coe_nonneg _) h2 2
  linarith

theorem integrableToNNReal {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) (N : Finset (OnePoint (ZMod p)))
    {d c : OnePoint (ZMod p) → ℝ → ℝ≥0} (hd : ∀ v, IsBoundedWeight p (d v)) (hc : ∀ v, IsBoundedWeight p (c v)) :
    Integrable (toNNRealInProof_14 N d c) B.m := by
  choose Dd hDd using fun v => (hd v).2
  choose Cc hCc using fun v => (hc v).2
  refine Integrable.of_bound (measurableToNNReal_3 N (fun v => (hd v).1) fun v => (hc v).1).aestronglyMeasurable
    (2 * (N.card * ((∑ v ∈ N, (Dd v : ℝ)) / 2 + ∑ v ∈ N, (Cc v : ℝ))) ^ 2 +
      (N.card * ∑ v ∈ N, (Dd v : ℝ)) ^ 2 / 2) ?_
  filter_upwards [aevalMemAdjoin_2 B.icoEqZero] with μ hμ
  rw [Real.norm_of_nonneg (toNNRealNonneg N d c μ)]
  refine toNNRealLeCard hμ (fun v hvImpl => ?_) (fun v hvImpl => ?_)
  · calc (d v μ : ℝ) ≤ Dd v := by exact_mod_cast hDd v ⟨μ, hμ, rfl⟩
      _ ≤ ∑ v ∈ N, (Dd v : ℝ) := Finset.single_le_sum (f := fun v => (Dd v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) hvImpl
  · calc (c v μ : ℝ) ≤ Cc v := by exact_mod_cast hCc v ⟨μ, hμ, rfl⟩
      _ ≤ ∑ v ∈ N, (Cc v : ℝ) := Finset.single_le_sum (f := fun v => (Cc v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) hvImpl

theorem toNNRealIdentity_15 (N : Finset (OnePoint (ZMod p))) {γ : ℝ → ℝ≥0} {I : Set ℝ}
    (hI : γ = I.indicator Real.toNNReal) (ω β : OnePoint (ZMod p) → ℝ≥0) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v μ, γ μ * d v μ = 0) (hc : ∀ v μ, γ μ * c v μ = 0) (μ : ℝ) :
    toNNRealInProof_14 N (fun v => ω v • γ + d v) (fun v => β v • γ + c v) μ =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (onePointZMod_7 N ω : ℝ) ^ 2 / 2) *
        (γ μ * γ μ : ℝ) + toNNRealInProof_14 N d c μ := by
  by_cases h : γ μ = 0
  · simp [toNNRealInProof_14, h]
  · have hd0Impl : ∀ v, d v μ = 0 := fun v => (mul_eq_zero.1 (hd v μ)).resolve_left h
    have hc0 : ∀ v, c v μ = 0 := fun v => (mul_eq_zero.1 (hc v μ)).resolve_left h
    have hCardIdentity_23 : γ μ = μ.toNNReal := by
      rw [hI] at h ⊢
      by_cases hm : μ ∈ I
      · exact Set.indicator_of_mem hm _
      · exact absurd (Set.indicator_of_notMem hm _) h
    have hμ0 : μ.toNNReal ≠ 0 := hCardIdentity_23 ▸ h
    have e1 : (fun v => (ω v • γ + d v) μ / μ.toNNReal) = ω := by
      funext v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd0Impl, add_zero, hCardIdentity_23]
      exact mul_div_cancel_right₀ _ hμ0
    have e2 : (fun v => d v μ / μ.toNNReal) = fun _ => 0 := by
      funext v
      simp [hd0Impl]
    unfold toNNRealInProof_14
    rw [e1, e2, valueEqZero_172]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd0Impl, hc0, add_zero, ← hCardIdentity_23]
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
    simp
    ring

end ZeroFreeHalfPlane.Cone.OnePointConeTheory_2
