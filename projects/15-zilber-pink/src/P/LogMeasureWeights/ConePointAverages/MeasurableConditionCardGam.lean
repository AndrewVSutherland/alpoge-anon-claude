module
public import P.LogMeasureWeights.ConePointAverages.OnePointZModIooConditionData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.ConeOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {N : Finset (OnePoint (ZMod p))} {n : ℕ}
  {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ} {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem rangeFilterBound_4 (H : OnePointZModIooConditionData N n a c U ω) {μ : ℝ} (hμ : μ ∈ windowRange p) (j : ℕ) :
    rangeFilter_15 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (toNNRealMin N (a - c) j μ : ℝ)) (fun j => (gam_6 U (cardInProof_28 N n ω) j μ : ℝ)) (j + 1) ≤ rangeFilter_15 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (toNNRealMin N (a - c) j μ : ℝ)) (fun j => (gam_6 U (cardInProof_28 N n ω) j μ : ℝ)) j ∧
      0 ≤ rangeFilter_15 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (toNNRealMin N (a - c) j μ : ℝ)) (fun j => (gam_6 U (cardInProof_28 N n ω) j μ : ℝ)) j := by
  have hμ1 := oneStrictBound_4 H.hW hμ
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast H.hk
  have ltAddIffPosRight : ∀ j, (1 - 2 * (N.card : ℝ)⁻¹) * (gam_6 U (cardInProof_28 N n ω) j μ : ℝ) = toNNRealMin N (a - c) j μ := by
    intro j
    rw [← cardIdentity_19 N H.hk, ← NNReal.coe_mul, cardEqSub H j hμ]
  have hLe_98 : ∀ j, (gam_6 U (cardInProof_28 N n ω) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
    intro j
    have hb := cardBound_82 N (a - c) j (by linarith : (0 : ℝ) < μ) H.hk
    have hs : ∑ v ∈ N, (((a - c) v j μ : ℝ≥0) : ℝ) = ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      show ((a v j μ - c v j μ : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_sub ((H.hac v j μ hμ).1)]
    rw [hs] at hb
    have e := ltAddIffPosRight j
    have hkInProof : (0 : ℝ) < N.card := by linarith
    have e2 : (N.card : ℝ) * (toNNRealMin N (a - c) j μ : ℝ) = (N.card - 2) * (gam_6 U (cardInProof_28 N n ω) j μ : ℝ) := by
      rw [← e]
      field_simp
    rw [e2] at hb
    exact le_of_mul_le_mul_left hb (by linarith)
  have hz : ∀ j, n ≤ j → (∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) = 0 ∧ (toNNRealMin N (a - c) j μ : ℝ) = 0 ∧
      (gam_6 U (cardInProof_28 N n ω) j μ : ℝ) = 0 := by
    intro j hj
    have ht : gam_6 U (cardInProof_28 N n ω) j μ = 0 := by
      simp [gam_6, cardInProof_28, not_lt.2 hj]
    refine ⟨?_, ?_, by rw [ht]; rfl⟩
    · refine Finset.sum_eq_zero fun v _ => ?_
      rw [(H.ha v).2.2.2 j hj, (H.hc v).2.2.2 j hj]
      simp
    · rw [← ltAddIffPosRight j, ht]
      simp
  exact rangeFilterBound n (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) (fun j => (toNNRealMin N (a - c) j μ : ℝ)) (fun j => (gam_6 U (cardInProof_28 N n ω) j μ : ℝ)) ltAddIffPosRight (fun j => NNReal.coe_nonneg _) hLe_98
    (sumBound_62 N (fun v j => H.hac v j μ hμ)) hz j


theorem cardEqRangeFilter (H : OnePointZModIooConditionData N n a c U ω) {μ : ℝ} (hμ : μ ∈ windowRange p) (j : ℕ) :
    ((N.card : ℝ≥0)⁻¹ * gam_6 U (cardInProof_28 N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), gam_6 U (cardInProof_28 N n ω) m μ) ≤ coneInProof_7 N a c j μ ∧
      ((cardGam_2 N n a c U (cardInProof_28 N n ω)) j μ : ℝ) = rangeFilter_15 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (toNNRealMin N (a - c) j μ : ℝ)) (fun j => (gam_6 U (cardInProof_28 N n ω) j μ : ℝ)) j := by
  have hr := (rangeFilterBound_4 H hμ j).2
  unfold rangeFilter_15 at hr
  have hle : ((N.card : ℝ≥0)⁻¹ * gam_6 U (cardInProof_28 N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), gam_6 U (cardInProof_28 N n ω) m μ) ≤ coneInProof_7 N a c j μ := by
    rw [← NNReal.coe_le_coe, sumIdentity_48 H j hμ]
    push_cast
    linarith
  refine ⟨hle, ?_⟩
  unfold cardGam_2 rangeFilter_15
  rw [NNReal.coe_sub hle, sumIdentity_48 H j hμ]
  push_cast
  ring

theorem rangeFilterIdentity_2 (H : OnePointZModIooConditionData N n a c U ω) {μ : ℝ} (hμ : μ ∈ windowRange p) (j : ℕ) :
    rangeFilter_2 n U (cardInProof_28 N n ω) (cardGam_2 N n a c U (cardInProof_28 N n ω)) j μ + (N.card : ℝ≥0)⁻¹ * gam_6 U (cardInProof_28 N n ω) j μ =
      coneInProof_7 N a c j μ := by
  have hle := (cardEqRangeFilter H hμ j).1
  unfold rangeFilter_2 cardGam_2
  rw [add_assoc, add_comm (∑ m ∈ (Finset.range n).filter (j < ·), gam_6 U (cardInProof_28 N n ω) m μ),
    tsub_add_cancel_of_le hle]

theorem valueEqZero_580 (H : OnePointZModIooConditionData N n a c U ω) {j : ℕ} (hj : n ≤ j) : coneInProof_7 N a c j = 0 := by
  funext μ
  have ha0 : ∀ v, a v j = 0 := fun v => (H.ha v).2.2.2 j hj
  have hc0 : ∀ v, c v j = 0 := fun v => (H.hc v).2.2.2 j hj
  simp [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_apply, ha0, hc0]

theorem measurableInProof_28 (H : OnePointZModIooConditionData N n a c U ω) (j : ℕ) : Measurable (coneInProof_7 N a c j) := by
  have hmAImpl : ∀ v, Measurable (a v j) := fun v => (H.ha v).1 j
  have hmC : ∀ v, Measurable (c v j) := fun v => (H.hc v).1 j
  have hMLeD : ∀ v, Measurable fun μ => (((a - c) v j μ : ℝ≥0) : ℝ) :=
    fun v => ((hmAImpl v).sub (hmC v)).coe_nnreal_real
  have hg : Measurable (toNNRealMin N (a - c) j) := by
    unfold toNNRealMin
    refine Measurable.real_toNNReal (Measurable.sub (Finset.measurable_sum _ fun v _ => ?_)
      (measurable_const.mul measurable_id))
    exact (measurable_const.mul ((hMLeD v).min measurable_id)).sub (hMLeD v)
  unfold coneInProof_7 ZeroFreeHalfPlane.aevalEqRange
  refine Measurable.indicator ?_ (measurableSetInProof H.hW)
  exact ((Finset.measurable_sum _ fun v _ => (hmAImpl v).add (hmC v)).sub hg).div_const _

theorem measurableGam_5 {U : ι → Set ℝ} (measurableSetInProof_34 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (gam_6 U γ m) := by
  unfold gam_6
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_real_toNNReal.indicator (measurableSetInProof_34 i))

theorem measurableConditionCardGam (H : OnePointZModIooConditionData N n a c U ω) (measurableSetInProof_34 : ∀ i, MeasurableSet (U i)) :
    MeasurableCondition n (cardGam_2 N n a c U (cardInProof_28 N n ω)) := by
  classical
  choose MatrixFrameConeData hOneLePow using fun v => (H.ha v).2.1
  choose Bc hBc using fun v => (H.hc v).2.1
  refine ⟨fun j => ?_, ⟨∑ v ∈ N, (MatrixFrameConeData v + Bc v), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold cardGam_2
    exact (measurableInProof_28 H j).sub ((measurable_const.mul (measurableGam_5 measurableSetInProof_34 _ j)).add
      (Finset.measurable_sum _ fun m _ => measurableGam_5 measurableSetInProof_34 _ m))
  · unfold cardGam_2 coneInProof_7 ZeroFreeHalfPlane.aevalEqRange
    refine tsub_le_self.trans ?_
    rw [Set.indicator_apply]
    split_ifs
    · refine (NNReal.half_le_self _).trans (tsub_le_self.trans (Finset.sum_le_sum fun v _ => ?_))
      exact add_le_add (hOneLePow v j μ) (hBc v j μ)
    · exact bot_le
  · by_cases hμ : μ ∈ windowRange p
    · rw [← NNReal.coe_le_coe, (cardEqRangeFilter H hμ (j + 1)).2, (cardEqRangeFilter H hμ j).2]
      exact (rangeFilterBound_4 H hμ j).1
    · have : coneInProof_7 N a c (j + 1) μ = 0 := by
        simp [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
      simp [cardGam_2, this]
  · funext μ
    simp [cardGam_2, valueEqZero_580 H hj]

end ZeroFreeHalfPlane.Cone.ConeOnePointTheory
