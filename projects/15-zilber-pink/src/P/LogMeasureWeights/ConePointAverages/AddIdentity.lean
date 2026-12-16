module
public import P.LogMeasureWeights.ConePointAverages.MatrixLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.SubmonoidEndBound2
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.LogMeasureWeights.ConePointAverages.MatrixEqRange

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.MeasurableRealToNNRealToNNRealLeToTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem measurableGam_3 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (gam U) :=
  measurable_real_toNNReal.indicator hU

theorem gamLeToNNReal_2 {U : Set ℝ} {lo hi : ℝ} (hUSubsetIcc : U ⊆ Set.Icc lo hi) (μ : ℝ) : gam U μ ≤ hi.toNNReal := by
  unfold gam
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal (hUSubsetIcc h).2
  · rw [Set.indicator_of_notMem h]
    positivity

theorem measurableConditionGtGam {U : Set ℝ} (hU : MeasurableSet U) {lo hi : ℝ} (hUSubsetIcc : U ⊆ Set.Icc lo hi)
    {f : ℕ → ℝ≥0} (hf1 : ∀ i, f i ≤ 1) (hfaImpl : ∀ i, f (i + 1) ≤ f i) (rEqZero : ∀ i, n ≤ i → f i = 0) :
    MeasurableCondition n fun i => f i • gam U := by
  refine ⟨fun i => (measurableGam_3 hU).const_smul _, ⟨hi.toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc f i * gam U μ ≤ 1 * gam U μ := mul_le_mul_of_nonneg_right (hf1 i) (by positivity)
      _ ≤ hi.toNNReal := by rw [one_mul]; exact gamLeToNNReal_2 hUSubsetIcc μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hfaImpl i) (by positivity)
  · funext μ
    simp [rEqZero i hi']

theorem rangeEqAdd_2 {m n : ℕ} (hm : m < n) (F : ℕ → ℝ) (A B : ℝ)
    (hF : ∀ i, F i = if i < m then A else if i = m then B else 0) :
    ∑ i ∈ Finset.range n, F i = m * A + B := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge m n with h | h
    · rw [ih h, hF n]
      simp [show ¬n < m by omega, show n ≠ m by omega]
    · obtain rfl : m = n := by omega
      have hs : ∑ i ∈ Finset.range m, F i = m * A := by
        rw [Finset.sum_congr rfl (g := fun _ => A) fun i hi => by simp [hF i, Finset.mem_range.1 hi]]
        simp
      rw [hs, hF m]
      simp

omit [Fact p.Prime] in
theorem measurePrimeIdentity_2 [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : weightInner p γ γ' = weightInner p γ' γ := by
  unfold weightInner
  simp only [mul_comm]

theorem indicatorMeasurableSetIoo {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (i : ℕ) : IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨(ha.1 i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold ZeroFreeHalfPlane.aevalEqRange
  by_cases h : μ ∈ windowRange p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; positivity

theorem addIdentity_147 {x y z : ℕ → ℝ → ℝ≥0} (hx : MeasurableCondition n x) (hy : MeasurableCondition n y) (hz : MeasurableCondition n z)
    (θ : ℝ≥0) : cardEqT p n (θ • x + y) z = θ * cardEqT p n x z + cardEqT p n y z := by
  unfold cardEqT
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : ZeroFreeHalfPlane.aevalEqRange p ((θ • x + y) i) = θ • ZeroFreeHalfPlane.aevalEqRange p (x i) + ZeroFreeHalfPlane.aevalEqRange p (y i) := by
    unfold ZeroFreeHalfPlane.aevalEqRange
    funext μ
    by_cases h : μ ∈ windowRange p <;> simp [h]
  have hAevalIdentity_30 : IsBoundedWeight p (θ • ZeroFreeHalfPlane.aevalEqRange p (x i)) := by
    obtain ⟨h1, B, hB⟩ := indicatorMeasurableSetIoo (p := p) hx i
    refine ⟨h1.const_smul θ, θ * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) (by positivity)
  rw [hc, measurePrimeIdentity_2, measurePrimeIdentity hAevalIdentity_30 (indicatorMeasurableSetIoo hy i) (indicatorMeasurableSetIoo hz i), measurePrimeIdentity_2,
    measurePrimeIdentity_2 (ZeroFreeHalfPlane.aevalEqRange p (z i)) (ZeroFreeHalfPlane.aevalEqRange p (y i))]
  congr 1
  unfold weightInner
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

end ZeroFreeHalfPlane.MeasurableRealToNNRealToNNRealLeToTheory
