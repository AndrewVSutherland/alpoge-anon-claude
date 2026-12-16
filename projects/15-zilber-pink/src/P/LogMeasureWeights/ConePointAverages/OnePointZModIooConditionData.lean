module
public import P.LogMeasureWeights.ConePointAverages.RangeFilter
public import P.LogMeasureWeights.ConePointAverages.SumBound
public import P.LogMeasureWeights.ConePointAverages.RangeFilter2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.ConeOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (N : Finset (OnePoint (ZMod p)))

def toNNRealMin_2 (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) (m : ℕ) (i : ι) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2)

def cardInProof_28 (n : ℕ) (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : ℕ → ι → ℝ≥0 :=
  fun m i => if m < n then toNNRealMin_2 N ω m i / (1 - 2 * (N.card : ℝ≥0)⁻¹) else 0

def cardGam_2 (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) :
    ℕ → ℝ → ℝ≥0 :=
  fun j μ => coneInProof_7 N a c j μ - ((N.card : ℝ≥0)⁻¹ * gam_6 U γ j μ +
    ∑ m ∈ (Finset.range n).filter (j < ·), gam_6 U γ m μ)

theorem oneStrictBound_4 (hW : IooCondition) {μ : ℝ} (hμ : μ ∈ windowRange p) : 1 < μ := by
  rw [hW.1 p] at hμ
  exact hμ.1

theorem measurableSetInProof (hW : IooCondition) : MeasurableSet (windowRange p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem subEqToNNReal {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal)
    (m : ℕ) (i : ι) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ∈ U i) :
    toNNRealMin N (a - c) m μ = toNNRealMin_2 N ω m i * μ.toNNReal := by
  unfold toNNRealMin toNNRealMin_2
  have hd : ∀ v ∈ N, (((a - c) v m μ : ℝ≥0) : ℝ) = ω v m i * μ := by
    intro v hvImpl
    have : (a - c) v m μ = a v m μ - c v m μ := rfl
    rw [this, hω v hvImpl m i μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have hsum : ∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
      μ * ∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hvImpl => ?_
    rw [hd v hvImpl]
    have : min ((ω v m i : ℝ) * μ) μ = min (ω v m i : ℝ) 1 * μ := by
      rw [min_mul_of_nonneg _ _ hμ0.le, one_mul]
    rw [this]
    ring
  rw [hsum, show μ * (∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2 * μ =
      μ * ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2) by ring, Real.toNNReal_mul hμ0.le, mul_comm]

theorem gamEqToNNReal_3 {U : ι → Set ℝ} (hUdImpl : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) : gam_6 U γ m μ = γ m i * μ.toNNReal := by
  classical
  unfold gam_6
  rw [Finset.sum_eq_single i]
  · simp only [gam, Set.indicator_of_mem hμ]
  · intro i' _ hi'
    have hd : Disjoint (U i') (U i) := hUdImpl hi'
    have : μ ∉ U i' := fun h => Set.disjoint_left.1 hd h hμ
    simp [gam, Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_univ i) h


structure OnePointZModIooConditionData (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ)
    (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : Prop where
  hW : IooCondition
  ha : ∀ v, MeasurableCondition n (a v)
  hc : ∀ v, MeasurableCondition n (c v)
  hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ
  hk : 3 ≤ N.card
  hUdImpl : Pairwise (Function.onFun Disjoint U)
  hUc : ⋃ i, U i = windowRange p
  hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal

theorem cardLtOne (hk : 3 ≤ N.card) : (2 : ℝ≥0) * (N.card : ℝ≥0)⁻¹ < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  rw [← div_eq_mul_inv, div_lt_one (by linarith)]
  linarith

theorem cardIdentity_19 (hk : 3 ≤ N.card) :
    ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * (N.card : ℝ)⁻¹ := by
  rw [NNReal.coe_sub (cardLtOne N hk).le]
  push_cast
  ring

variable {N} {n : ℕ} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
  {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem cardEqSub (H : OnePointZModIooConditionData N n a c U ω) (m : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    (1 - 2 * (N.card : ℝ≥0)⁻¹) * gam_6 U (cardInProof_28 N n ω) m μ = toNNRealMin N (a - c) m μ := by
  have hμ1 := oneStrictBound_4 H.hW hμ
  obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := by
    rw [← H.hUc] at hμ
    exact Set.mem_iUnion.1 hμ
  rw [gamEqToNNReal_3 H.hUdImpl _ m hi]
  by_cases hm : m < n
  · rw [subEqToNNReal N H.hω m i (by linarith) hi]
    simp only [cardInProof_28, if_pos hm]
    have hNeInProof : (1 - 2 * (N.card : ℝ≥0)⁻¹) ≠ 0 := (tsub_pos_of_lt (cardLtOne N H.hk)).ne'
    rw [← mul_assoc]
    congr 1
    rw [mul_div_assoc', mul_comm (1 - 2 * (N.card : ℝ≥0)⁻¹) (toNNRealMin_2 N ω m i), mul_div_assoc, div_self hNeInProof, mul_one]
  · have h0 : ∀ v, (((a - c) v m μ : ℝ≥0) : ℝ) = 0 := by
      intro v
      have ha0 : a v m = 0 := (H.ha v).2.2.2 m (not_lt.1 hm)
      have hc0 : c v m = 0 := (H.hc v).2.2.2 m (not_lt.1 hm)
      show ((a v m μ - c v m μ : ℝ≥0) : ℝ) = 0
      rw [ha0, hc0]
      simp
    simp only [cardInProof_28, if_neg hm, zero_mul, mul_zero]
    symm
    unfold toNNRealMin
    apply Real.toNNReal_of_nonpos
    simp only [h0, min_eq_left (by linarith : (0 : ℝ) ≤ μ), mul_zero, sub_zero, Finset.sum_const_zero]
    linarith

theorem subLeSum_6 (H : OnePointZModIooConditionData N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    (toNNRealMin N (a - c) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ) := by
  have hμ1 := oneStrictBound_4 H.hW hμ
  refine (sumBound_16 N (a - c) j (by linarith) H.hk).trans (Finset.sum_le_sum fun v _ => ?_)
  have : (((a - c) v j μ : ℝ≥0) : ℝ) ≤ a v j μ := NNReal.coe_le_coe.2 tsub_le_self
  have h2 : (0 : ℝ) ≤ c v j μ := NNReal.coe_nonneg _
  linarith

theorem sumIdentity_48 (H : OnePointZModIooConditionData N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    (coneInProof_7 N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - toNNRealMin N (a - c) j μ) / 2 := by
  have hle : toNNRealMin N (a - c) j μ ≤ ∑ v ∈ N, (a v j μ + c v j μ) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact subLeSum_6 H j hμ
  unfold coneInProof_7 ZeroFreeHalfPlane.aevalEqRange
  rw [Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub hle]
  push_cast
  ring

theorem sumIdentity_64 (H : OnePointZModIooConditionData N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    (coneInProof_8 N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) + toNNRealMin N (a - c) j μ) / 2 := by
  unfold coneInProof_8 ZeroFreeHalfPlane.aevalEqRange
  rw [Set.indicator_of_mem hμ, NNReal.coe_div]
  push_cast
  ring

end ZeroFreeHalfPlane.Cone.ConeOnePointTheory
