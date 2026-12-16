module

public import P.Framework.PointHyperplaneModels.ModelConstruction.OnePointInfty

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel

section hGInProof_12
variable {p : ℕ}
open Classical in
theorem measurablePiecewise {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedWeight (p := p)) :
    Measurable (A.piecewise γ.1 δ.1) ∧ BddAbove (A.piecewise γ.1 δ.1 '' Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2; obtain ⟨C', hC'⟩ := δ.2.2
  refine ⟨Measurable.piecewise hA γ.2.1 δ.2.1, max C C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · rw [piecewise_eq_of_mem _ _ _ h]; exact (hC ⟨μ, hμ, rfl⟩).trans (le_max_left _ _)
  · rw [piecewise_eq_of_notMem _ _ _ h]; exact (hC' ⟨μ, hμ, rfl⟩).trans (le_max_right _ _)

def normLeBoundedContinuousFunction {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedWeight (p := p)) : BoundedWeight (p := p) :=
  ⟨_, measurablePiecewise hA γ δ⟩

theorem mulMemIcc {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedWeight (p := p)) {μ} (h : μ ∈ A) :
    (normLeBoundedContinuousFunction hA γ δ).1 μ = γ.1 μ :=
  ite_eq_left h

theorem piecewiseEqOfNotMemSmul {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedWeight (p := p)) {μ} (h : μ ∉ A) :
    (normLeBoundedContinuousFunction hA γ δ).1 μ = δ.1 μ :=
  ite_eq_right h

theorem mulIdentity_129 (t : ℝ≥0) (γ : BoundedWeight (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl

theorem icoMeasurable (γ δ : BoundedWeight (p := p)) (μ) : (γ.logbPrime δ).1 μ = γ.1 μ - δ.1 μ := rfl

theorem ptsLeEval (γ : BoundedWeight (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  ⟨_, fun μ hμ => Set.Nonempty.some_mem γ.2.2 ⟨μ, hμ, rfl⟩⟩

theorem measurableGtENNReal (γ : BoundedWeight (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real

private theorem measurableSetMeasurableSetLe (matrixInProof_953 c : BoundedWeight (p := p)) (ε : ℝ) :
    MeasurableSet {μ | (matrixInProof_953.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ matrixInProof_953.1 μ + ε} :=
  (measurableSet_le (measurableGtENNReal matrixInProof_953) ((measurableGtENNReal c).add_const ε)).union
    (measurableSet_le ((measurableGtENNReal c).const_mul _) ((measurableGtENNReal matrixInProof_953).add_const ε))

end hGInProof_12

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} (B : SpectralRepresentation X)

theorem icoMembership : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.aevalMemAdjoin_2

theorem integrableGtGaussianReal (γ δ : BoundedWeight (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m :=
  B.integrableGtGaussianReal γ δ

theorem icoBoxCondition {matrixInProof_953 ψ₁ ψ : BoundedWeight (p := p)}
    (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = matrixInProof_953.1 μ + ψ₁.1 μ) :
    IsBoxSum (B.ofWeight matrixInProof_953) (B.ofWeight ψ₁) (B.ofWeight ψ) :=
  B.boxCondition_5 h

theorem distBound_35 {ψ ψ' : BoundedWeight (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε)
    (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.ofWeight ψ).f 0) ((B.ofWeight ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  have hle : ∫ μ, ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ∂B.m ≤ ∫ μ, A.indicator (fun _ => ε ^ 2) μ ∂B.m := by
    refine integral_mono_ae (((B.memLpInProof_2 ψ).sub (B.memLpInProof_2 ψ')).integrable_sq)
      ((integrable_const _).indicator hA) (B.aevalMemAdjoin_2.mono fun μ hμ => ?_)
    show ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ≤ A.indicator (fun _ => ε ^ 2) μ
    by_cases hμA : μ ∈ A
    · rw [indicator_of_mem hμA]
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2)
    · rw [indicator_of_notMem hμA, h' μ hμ hμA, sub_self]; norm_num
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, ← (B.distEqSubmodule ψ ψ').1] at hle
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem smulLowIdentity {A : Set ℝ} (hA : MeasurableSet A) (c : BoundedWeight (p := p)) :
    radius ((B.ofWeight (normLeBoundedContinuousFunction hA (c.smul p) c)).f 0) ^ 2 + p * radius ((B.ofWeight c).f 0) ^ 2 =
      (p + 1) * pairing (B.ofWeight (normLeBoundedContinuousFunction hA (c.smul p) c)) (B.ofWeight c) := by
  have e : ∀ γ : BoundedWeight (p := p), radius ((B.ofWeight γ).f 0) ^ 2 = ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂B.m :=
    fun γ => (matrixEqPow _).symm.trans (B.pairing_ofWeight_eq_integral γ γ)
  set u := normLeBoundedContinuousFunction hA (c.smul p) c
  rw [e, e, B.pairing_ofWeight_eq_integral, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (B.integrableGtGaussianReal u u) ((B.integrableGtGaussianReal c c).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ A
  · simp only [u, mulMemIcc hA _ _ hμ, mulIdentity_129]; push_cast; ring
  · simp only [u, piecewiseEqOfNotMemSmul hA _ _ hμ]; ring

def linearIndependentInProof (z : OnePoint (ZMod p) → M.F) (c : BoundedWeight (p := p)) : ℝ :=
  ((p + 1) * ∑ s, radius (z s) ^ 2 - matrixInProof_54 z ^ 2) / 2 - p * radius ((B.ofWeight c).f 0) ^ 2
def icoIsAlgClosed (c : BoundedWeight (p := p)) : Prop :=
  ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.mass = 1) {z : OnePoint (ZMod p) → M.F} (hz : OnePointZModCondition B z)
  {c : BoundedWeight (p := p)} (hc : icoIsAlgClosed c)
include hM hz hc

theorem smulLinearIndependent {A : Set ℝ} (hA : MeasurableSet A) :
    NumberFieldFinrankCondition_5 B z c (normLeBoundedContinuousFunction hA (c.smul p) c) (linearIndependentInProof B z c) := by
  have hp : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne'
  have hu : (B.ofWeight (normLeBoundedContinuousFunction hA (c.smul p) c)).IsStarExtremal := B.limIcc hM _ fun μ hμ => by
    by_cases hμA : μ ∈ A
    · rw [mulMemIcc hA _ _ hμA, mulIdentity_129]
      rcases hc μ hμ with h | ⟨n, hn⟩
      · simp [h]
      · exact .inr ⟨n + 1, by push_cast [hn]; rw [zpow_add_one₀ hp]; ring⟩
    · rw [piecewiseEqOfNotMemSmul hA _ _ hμA]; exact hc μ hμ
  intro σ
  simp only [setoidSmul, linearIndependentInProof]
  linarith [hz.powLeSum hM σ hu, smulLowIdentity B hA c]

theorem existsIcoLinearIndependent : ∃ D : ℝ, ∀ (n : ℕ) (ψ : BoundedWeight (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      NumberFieldFinrankCondition_5 B z c ψ ((n + 1) * linearIndependentInProof B z c + D) := by
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  obtain ⟨R, hR⟩ := ptsLeEval c
  refine ⟨evalBoundInProof B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have valuationAlgebraMap_5 : ∀ μ ∈ Ico (1 : ℝ) p,
        |(ψ.1 μ : ℝ) - (normLeBoundedContinuousFunction MeasurableSet.empty (c.smul p) c).1 μ| ≤ p * R := fun μ hμ => by
      have h := hψ μ hμ
      simp only [Nat.cast_zero, zero_add, one_mul] at h
      have h2 : ψ.1 μ ≤ p * R := h.2.trans (mul_le_mul_of_nonneg_left (hR μ hμ) (by positivity))
      rw [piecewiseEqOfNotMemSmul _ _ _ (notMem_empty μ)]
      exact abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast h2) (by positivity)
        (by exact_mod_cast h.1.trans h2)
    have hd := distBound_35 B MeasurableSet.univ (by positivity) valuationAlgebraMap_5
      fun μ _ h => absurd (mem_univ μ) h
    have hb := (smulLinearIndependent hM hz hc MeasurableSet.empty).evalBoundInProof_4 hd
    exact fun σ => (hb σ).trans (le_of_eq (by push_cast; ring))
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    set u := normLeBoundedContinuousFunction hA (c.smul p) c
    have key : ∀ μ ∈ Ico (1 : ℝ) p, u.1 μ ≤ ψ.1 μ ∧ ((n : ℝ≥0) + 1) * c.1 μ ≤ ψ.1 μ - u.1 μ ∧
        ψ.1 μ - u.1 μ ≤ ((n : ℝ≥0) + 1) * (p * c.1 μ) := fun μ hμ => by
      have ha : 0 ≤ (c.1 μ : ℝ) := (c.1 μ).2
      have h1 : ((n : ℝ) + 1 + 1) * c.1 μ ≤ ψ.1 μ := by exact_mod_cast (hψ μ hμ).1
      have h2 : (ψ.1 μ : ℝ) ≤ ((n : ℝ) + 1 + 1) * (p * c.1 μ) := by exact_mod_cast (hψ μ hμ).2
      have hcaseImpl : ((u.1 μ : ℝ) = p * c.1 μ ∧ ((n : ℝ) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ) ∨
          ((u.1 μ : ℝ) = c.1 μ ∧ (ψ.1 μ : ℝ) < ((n : ℝ) + 1) * c.1 μ + p * c.1 μ) := by
        by_cases hμA : μ ∈ {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
        · exact .inl ⟨by simp [u, mulMemIcc hA _ _ hμA, mulIdentity_129], by exact_mod_cast hμA⟩
        · exact .inr ⟨by simp [u, piecewiseEqOfNotMemSmul hA _ _ hμA], by exact_mod_cast not_le.1 hμA⟩
      have h4 := mul_nonneg (sub_nonneg.2 hp1) ha
      have h5 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
      have h6Impl := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h4
      rcases hcaseImpl with ⟨hu, hx⟩ | ⟨hu, hx⟩ <;>
      · have tendstoAtTop_26 : u.1 μ ≤ ψ.1 μ := by rw [← NNReal.coe_le_coe, hu]; nlinarith
        refine ⟨tendstoAtTop_26, ?_, ?_⟩ <;> rw [← NNReal.coe_le_coe, NNReal.coe_sub tendstoAtTop_26] <;> push_cast <;>
          rw [hu] <;> nlinarith
    have hB := (smulLinearIndependent hM hz hc hA).add (ih (ψ.logbPrime u) fun μ hμ => (key μ hμ).2)
      (icoBoxCondition B fun μ hμ => (add_tsub_cancel_of_le (key μ hμ).1).symm)
    exact fun σ => (hB σ).trans (le_of_eq (by push_cast; ring))

theorem icoLinearIndependent_2 {ψ : BoundedWeight (p := p)}
    (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    NumberFieldFinrankCondition_5 B z c ψ (linearIndependentInProof B z c) := by
  obtain ⟨D, hD⟩ := existsIcoLinearIndependent hM hz hc
  intro σ
  have key : ∀ n : ℕ, setoidSmul z c σ ψ ≤ linearIndependentInProof B z c + D * (1 / ((n : ℝ) + 1)) := fun n => by
    have h' := hD n (ψ.smul ((n : ℝ≥0) + 1)) (fun μ hμ =>
      ⟨mul_le_mul_of_nonneg_left (hψ μ hμ).1 (by positivity),
        mul_le_mul_of_nonneg_left (hψ μ hμ).2 (by positivity)⟩) σ
    rw [setoidSmulIdentity] at h'; push_cast at h'
    rw [mul_one_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D).const_add (linearIndependentInProof B z c)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim key

omit [IsAlgClosed K] hM hz hc in
theorem tendstoReal {matrixInProof_953 : BoundedWeight (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < matrixInProof_953.1 μ ∧ matrixInProof_953.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (matrixInProof_953.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ matrixInProof_953.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  set S := fun ε : ℝ => {μ | (matrixInProof_953.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ matrixInProof_953.1 μ + ε}
  have h₁ : Tendsto (B.m ∘ S) (𝓝[>] 0) (𝓝 (B.m (⋂ r > 0, S r))) := by
    refine tendsto_measure_biInter_gt (fun r _ => (measurableSetMeasurableSetLe matrixInProof_953 c r).nullMeasurableSet)
      (fun i j _ hij μ hμ => ?_) ⟨1, one_pos, measure_ne_top _ _⟩
    exact Or.imp (fun h => by linarith) (fun h => by linarith) hμ
  have h₂ : B.m (⋂ r > 0, S r) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    rintro μ hμ ⟨hlo, hhi⟩
    have l1 : (c.1 μ : ℝ) < matrixInProof_953.1 μ := by exact_mod_cast hlo
    have l2Impl : (matrixInProof_953.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hhi
    have m1 := min_le_left ((matrixInProof_953.1 μ : ℝ) - c.1 μ) (p * c.1 μ - matrixInProof_953.1 μ)
    have prodEqMul := min_le_right ((matrixInProof_953.1 μ : ℝ) - c.1 μ) (p * c.1 μ - matrixInProof_953.1 μ)
    rcases mem_iInter₂.1 hμ _ (half_pos (lt_min (sub_pos.2 l1) (sub_pos.2 l2Impl))) with h | h <;>
      linarith
  rw [h₂] at h₁
  have h₃ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁).sqrt
  rw [ENNReal.toReal_zero, Real.sqrt_zero] at h₃; exact h₃

theorem icoLinearIndependent {matrixInProof_953 : BoundedWeight (p := p)}
    (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ matrixInProof_953.1 μ ∧ matrixInProof_953.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < matrixInProof_953.1 μ ∧ matrixInProof_953.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ψ : BoundedWeight (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - matrixInProof_953.1 μ| ≤ ε) →
      NumberFieldFinrankCondition_5 B z c ψ (linearIndependentInProof B z c + η * ε) := by
  have hlim := (tendstoReal h).const_mul (evalBoundInProof B z c)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with ε hlt hε ψ hψ
  have hε0 : 0 < ε := hε
  have hm := measurableSetMeasurableSetLe matrixInProof_953 c ε
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ (normLeBoundedContinuousFunction hm matrixInProof_953 ψ).1 μ ∧ (normLeBoundedContinuousFunction hm matrixInProof_953 ψ).1 μ ≤ p * c.1 μ) ∧
      |(ψ.1 μ : ℝ) - (normLeBoundedContinuousFunction hm matrixInProof_953 ψ).1 μ| ≤ ε := fun μ hμ => by
    by_cases hμA : (matrixInProof_953.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ matrixInProof_953.1 μ + ε
    · rw [mulMemIcc hm _ _ hμA]; exact ⟨h₀ μ hμ, hψ μ hμ⟩
    · rw [piecewiseEqOfNotMemSmul hm _ _ hμA, sub_self, abs_zero]
      simp only [not_or, not_le] at hμA
      have := abs_le.1 (hψ μ hμ)
      refine ⟨⟨?_, ?_⟩, hε0.le⟩ <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> linarith
  have hd := distBound_35 B hm hε0.le (fun μ hμ => (key μ hμ).2)
    fun μ _ hμA => (piecewiseEqOfNotMemSmul hm _ _ hμA).symm
  have hb := (icoLinearIndependent_2 hM hz hc fun μ hμ => (key μ hμ).1).evalBoundInProof_4 hd
  exact fun σ => (hb σ).trans (by linarith [mul_le_mul_of_nonneg_left hlt.le hε0.le])

end ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
