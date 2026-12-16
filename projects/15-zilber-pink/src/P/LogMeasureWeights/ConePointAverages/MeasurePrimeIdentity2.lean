module
public import P.LogMeasureWeights.ConePointAverages.LabComputableGtEq

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.IndicatorOfNotMemIntegralConstMulTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem measurePrimeIdentity_13 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p)
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, MeasurableCondition n (a v))
    (hc : ∀ v, MeasurableCondition n (c v)) (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) (i : ℕ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_8 N a c i)) (gam U) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N a c i)) (gam U) =
      ∑ v ∈ N, (weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (gam U) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (gam U)) := by
  have hA := measurableCondition_6 hW ha hc hac (N := N)
  have hC := measurableCondition_5 hW ha hc hac (N := N)
  have hγ := gam_8 hU hUI
  have hfunImpl : ZeroFreeHalfPlane.aevalEqRange p (coneInProof_8 N a c i) + ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N a c i) =
      ∑ v ∈ N, (ZeroFreeHalfPlane.aevalEqRange p (a v i) + ZeroFreeHalfPlane.aevalEqRange p (c v i)) := by
    funext μ
    rw [Finset.sum_apply, Pi.add_apply]
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.add_apply]
      exact_mod_cast addEqSum_3 ha hc hac i μ hμ
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  rw [measurePrimeIdentity_2, measurePrimeIdentity_2 (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N a c i)), ← measurePrimeIdentity (indicatorMeasurableSetIoo_2 (hA.1 i) ⟨hA.2.1.choose, hA.2.1.choose_spec i⟩)
    (indicatorMeasurableSetIoo_2 (hC.1 i) ⟨hC.2.1.choose, hC.2.1.choose_spec i⟩) hγ, hfunImpl,
    measurePrimeIdentity_17 hγ _ (fun v => (indicatorMeasurableSetIoo_2 ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩).add
      (indicatorMeasurableSetIoo_2 ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [measurePrimeIdentity (indicatorMeasurableSetIoo_2 ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩)
    (indicatorMeasurableSetIoo_2 ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩) hγ, measurePrimeIdentity_2, measurePrimeIdentity_2 (gam U)]

theorem measurePrimeIdentity_28 {U : Set ℝ} {f f' : ℝ → ℝ≥0} (h : ∀ μ ∈ U, 0 < μ → f μ = f' μ) :
    weightInner p f (gam U) = weightInner p f' (gam U) := by
  unfold weightInner
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · by_cases hpos : 0 < μ
    · rw [h μ hμ hpos]
    · have h0 : gam U μ = 0 := by
        simp only [gam, Set.indicator_of_mem hμ]
        exact Real.toNNReal_of_nonpos (not_lt.1 hpos)
      simp [h0]
  · have h0 : gam U μ = 0 := by simp [gam, hμ]
    simp [h0]

theorem measurePrimeIdentity_24 {U : Set ℝ} (hU : MeasurableSet U) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f) (t : ℝ≥0) :
    weightInner p (f + t • gam U) (gam U) = weightInner p f (gam U) + t * weightInner p (gam U) (gam U) := by
  have hγ : IsBoundedWeight p (gam U) := IsBoundedWeight.idImpl.indicatorInProof hU
  rw [measurePrimeIdentity_2, measurePrimeIdentity hf (hγ.smul t) hγ, measurePrimeIdentity_2 (gam U) f]
  congr 1
  unfold weightInner
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem measurePrimeIdentity_40 {U : Set ℝ} (hU : MeasurableSet U) {ι : Type} {f : ι → ℝ → ℝ≥0}
    (hf : ∀ v, IsBoundedWeight p (f v)) (s : Finset ι) :
    IsBoundedWeight p (∑ v ∈ s, f v) ∧ weightInner p (∑ v ∈ s, f v) (gam U) = ∑ v ∈ s, weightInner p (f v) (gam U) := by
  classical
  have hγ : IsBoundedWeight p (gam U) := IsBoundedWeight.idImpl.indicatorInProof hU
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by rw [Finset.sum_empty]; exact IsBoundedWeight.const (p := p) 0, ?_⟩
    simp [weightInner]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨(hf j).add ih.1, ?_⟩
    rw [measurePrimeIdentity_2, measurePrimeIdentity (hf j) ih.1 hγ, measurePrimeIdentity_2, measurePrimeIdentity_2 (gam U), ih.2]

theorem measurePrimeIdentity_15 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ}
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, MeasurableCondition n (a v))
    (hc : ∀ v, MeasurableCondition n (c v)) (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < toNNRealMin N (a - c) m μ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_8 N a c m)) (gam U) + ∑ v ∈ N, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v m)) (gam U) +
            2 * weightInner p (gam U) (gam U) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N a c m)) (gam U) + ∑ v ∈ N, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v m)) (gam U) +
        2 * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * weightInner p (gam U) (gam U) := by
  classical
  set Θ : ℝ≥0 := ∑ v ∈ N, min (ω v) 1 with hΘ
  set Ω : ℝ≥0 := ∑ v ∈ N, ω v with mvPowerSeriesPderiv
  have hIooIdentity : MeasurableSet (windowRange p) := measurableSetInProof_4
  have hcp : ∀ v, IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p (c v m)) := fun v => by
    obtain ⟨hm', ⟨B, hB⟩, -, -⟩ := hc v
    exact IsBoundedWeight.indicatorInProof ⟨hm' m, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB m μ⟩⟩ hIooIdentity
  by_cases h0 : ∃ μ ∈ U, 0 < μ
  swap
  · push_neg at h0
    have hz : gam U = 0 := funext fun μ => by
      by_cases hμ : μ ∈ U
      · simp [gam, Set.indicator_of_mem hμ, Real.toNNReal_of_nonpos (h0 μ hμ)]
      · simp [gam, hμ]
    simp [hz, weightInner]
  obtain ⟨μ₀, hCoeSum_3, hμ₀⟩ := h0
  have sumBound : ∀ μ ∈ U, 0 < μ → ∀ v ∈ N, a v m μ = c v m μ + ω v * μ.toNNReal := by
    intro μ hμ _ v hvImpl
    have h := tsub_add_cancel_of_le (hac v m μ (hUI hμ)).1
    rw [hω v hvImpl μ hμ] at h
    rw [← h, add_comm]
  have hMatrixBound : ∀ μ ∈ U, 0 < μ →
      ((toNNRealMin N (a - c) m μ : ℝ≥0) : ℝ) = μ * (2 * (Θ : ℝ) - Ω - 2) ∧ 0 < 2 * (Θ : ℝ) - Ω - 2 := by
    intro μ hμ hpos
    have hX : (∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0))) - 2 * μ =
        μ * (2 * (Θ : ℝ) - Ω - 2) := by
      have hvImpl : ∀ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
          2 * (((min (ω v) 1 : ℝ≥0) : ℝ) * μ) - (ω v : ℝ) * μ := by
        intro v hvImpl
        have e : (((a - c) v m μ : ℝ≥0) : ℝ) = (ω v : ℝ) * μ := by
          simp only [Pi.sub_apply]
          rw [hω v hvImpl μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hpos.le]
        rw [e, NNReal.coe_min, NNReal.coe_one, min_mul_of_nonneg _ _ hpos.le, one_mul]
      rw [Finset.sum_congr rfl hvImpl, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        hΘ, mvPowerSeriesPderiv, NNReal.coe_sum, NNReal.coe_sum]
      ring
    have hg' := hg μ hμ
    unfold toNNRealMin at hg' ⊢
    rw [hX] at hg' ⊢
    have hXPos : 0 < μ * (2 * (Θ : ℝ) - Ω - 2) := Real.toNNReal_pos.1 hg'
    exact ⟨Real.coe_toNNReal _ hXPos.le, pos_of_mul_pos_right hXPos hpos.le⟩
  have hpos := (hMatrixBound μ₀ hCoeSum_3 hμ₀).2
  have hSumLeSumIdentity_2 : Θ ≤ Ω := Finset.sum_le_sum fun v _ => min_le_left _ _
  have hCoeSum_2 : (Θ : ℝ) ≤ Ω := by exact_mod_cast hSumLeSumIdentity_2
  have hOneStrictBound_2 : 1 ≤ Θ := by
    have : (1 : ℝ) ≤ Θ := by linarith [(Ω : ℝ≥0).2]
    exact_mod_cast this
  have hTBound_3 : Θ ≤ Ω + 1 := hSumLeSumIdentity_2.trans le_self_add
  have hS : ∀ μ ∈ U, 0 < μ → ((∑ v ∈ N, (a v m μ + c v m μ) : ℝ≥0) : ℝ) =
      2 * ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) + Ω * μ := by
    intro μ hμ hp
    rw [Finset.sum_congr rfl fun v hvImpl => by rw [sumBound μ hμ hp v hvImpl]]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Real.coe_toNNReal _ hp.le, mvPowerSeriesPderiv,
      NNReal.coe_sum]
    ring
  have hMatrixNonneg : ∀ μ ∈ U, 0 < μ → ZeroFreeHalfPlane.aevalEqRange p (coneInProof_8 N a c m) μ =
      (∑ v ∈ N, ZeroFreeHalfPlane.aevalEqRange p (c v m)) μ + ((Θ - 1) • gam U) μ := by
    intro μ hμ hp
    have hCoeSum := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [ZeroFreeHalfPlane.aevalEqRange, coneInProof_8, Set.indicator_of_mem hCoeSum, gam, Set.indicator_of_mem hμ]
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_add, hS μ hμ hp, (hMatrixBound μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub hOneStrictBound_2, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hCe : ∀ μ ∈ U, 0 < μ → ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N a c m) μ =
      (∑ v ∈ N, ZeroFreeHalfPlane.aevalEqRange p (c v m)) μ + ((Ω + 1 - Θ) • gam U) μ := by
    intro μ hμ hp
    have hCoeSum := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [ZeroFreeHalfPlane.aevalEqRange, coneInProof_7, Set.indicator_of_mem hCoeSum, gam, Set.indicator_of_mem hμ]
    have hgSImpl : toNNRealMin N (a - c) m μ ≤ ∑ v ∈ N, (a v m μ + c v m μ) := by
      rw [← NNReal.coe_le_coe, hS μ hμ hp, (hMatrixBound μ hμ hp).1]
      have : (0 : ℝ) ≤ ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub hgSImpl, hS μ hμ hp, (hMatrixBound μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub hTBound_3, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hae : ∀ v ∈ N, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a v m)) (gam U) = weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c v m)) (gam U) + ω v * weightInner p (gam U) (gam U) := by
    intro v hvImpl
    rw [← measurePrimeIdentity_24 hU (hcp v) (ω v)]
    refine measurePrimeIdentity_28 fun μ hμ hp => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem (hUI hμ), gam, Set.indicator_of_mem hμ]
    exact sumBound μ hμ hp v hvImpl
  have hsum := measurePrimeIdentity_40 (U := U) hU hcp N
  rw [measurePrimeIdentity_28 (f' := (∑ v ∈ N, ZeroFreeHalfPlane.aevalEqRange p (c v m)) + (Θ - 1) • gam U) hMatrixNonneg,
    measurePrimeIdentity_28 (f' := (∑ v ∈ N, ZeroFreeHalfPlane.aevalEqRange p (c v m)) + (Ω + 1 - Θ) • gam U) hCe, measurePrimeIdentity_24 hU hsum.1, measurePrimeIdentity_24 hU hsum.1, hsum.2,
    Finset.sum_congr rfl hae, Finset.sum_add_distrib, ← Finset.sum_mul, NNReal.coe_sub hOneStrictBound_2,
    NNReal.coe_sub hTBound_3, NNReal.coe_add, hΘ, mvPowerSeriesPderiv, NNReal.coe_sum, NNReal.coe_sum]
  push_cast
  ring

end ZeroFreeHalfPlane.IndicatorOfNotMemIntegralConstMulTheory
