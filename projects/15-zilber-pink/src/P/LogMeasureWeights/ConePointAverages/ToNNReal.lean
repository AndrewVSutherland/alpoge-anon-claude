module
public import P.LogMeasureWeights.ConePointAverages.CardGam
public import P.PrimeDigitModels.FibRadiusFormulas.ExpandLtMemNhds
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.AddEqRange
public import P.LogMeasureWeights.ConePointAverages.SubLeSum

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms AbsMaxSubMaxLeAbsToNNRealEqZeroTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

def toNNRealInProof_6 (k : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => if a m μ = c m μ then 0 else μ.toNNReal / k

private theorem inlEqExpBound {a₀ c₀ : ℕ → ℝ → ℝ≥0} (hk : 3 ≤ N.card) (m : ℕ) {μ : ℝ} (h0 : 0 < μ)
    (hcle : c₀ m μ ≤ a₀ m μ)
    (hd : a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    c₀ m μ + toNNRealInProof_6 N.card a₀ c₀ m μ + toNNRealInProof_6 N.card a₀ c₀ m μ ≤ a₀ m μ ∧
      (toNNRealInProof_6 N.card a₀ c₀ m μ : ℝ) ≤ μ := by
  have hk0Impl : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hk1Impl : (1 : ℝ) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  unfold toNNRealInProof_6
  split_ifs with he
  · simp only [add_zero, NNReal.coe_zero]; exact ⟨hcle, h0.le⟩
  · obtain ⟨hd1Impl, -⟩ := hd.resolve_left he
    have hsh : ((μ.toNNReal / N.card : ℝ≥0) : ℝ) = μ / N.card := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_natCast]
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal _ h0.le]
      have : μ / N.card + μ / N.card = 2 * μ / N.card := by ring
      linarith
    · rw [hsh]; exact div_le_self h0.le hk1Impl

theorem measurableCondition_6 (hW : IooCondition) (ha : ∀ v, MeasurableCondition n (a v)) (hc : ∀ v, MeasurableCondition n (c v))
    (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : MeasurableCondition n (coneInProof_8 N a c) := by
  have hIooIdentity : MeasurableSet (windowRange p) := by rw [hW.1 p]; exact measurableSet_Ioo
  choose MatrixFrameConeData hOneLePow using fun v => (ha v).2.1
  choose Bc hBc using fun v => (hc v).2.1
  refine ⟨fun m => ?_, ⟨∑ v ∈ N, (2 * MatrixFrameConeData v + Bc v), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Measurable.indicator (((Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)).add
      (measurableGtCone ha hc m)).div_const 2) hIooIdentity
  · by_cases hμ : μ ∈ windowRange p
    · simp only [coneInProof_8, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
      have hg := sumBound_16 (N := N) (a - c) m (valuePos_33 hμ).le
      have hd : ∀ v ∈ N, ((a - c) v m μ : ℝ) ≤ MatrixFrameConeData v := fun v _ =>
        (NNReal.coe_le_coe.mpr (tsub_le_self.trans (hOneLePow v m μ)))
      have hs1 := Finset.sum_le_sum hd
      have hs2Impl : ∀ v ∈ N, (a v m μ : ℝ) + c v m μ ≤ MatrixFrameConeData v + Bc v := fun v _ =>
        add_le_add (NNReal.coe_le_coe.mpr (hOneLePow v m μ)) (NNReal.coe_le_coe.mpr (hBc v m μ))
      have hEquivIdentity := Finset.sum_le_sum hs2Impl
      have hB : ∀ v ∈ N, (0 : ℝ) ≤ MatrixFrameConeData v := fun v _ => NNReal.coe_nonneg _
      have hSBound_4 := Finset.sum_nonneg hB
      rw [← NNReal.coe_le_coe]
      push_cast
      have e3Impl : ∑ v ∈ N, (2 * (MatrixFrameConeData v : ℝ) + Bc v) = 2 * ∑ v ∈ N, (MatrixFrameConeData v : ℝ) + ∑ v ∈ N, (Bc v : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have e4 : ∑ v ∈ N, ((MatrixFrameConeData v : ℝ) + Bc v) = ∑ v ∈ N, (MatrixFrameConeData v : ℝ) + ∑ v ∈ N, (Bc v : ℝ) :=
        Finset.sum_add_distrib
      have absDiv := Finset.sum_nonneg fun v (_ : v ∈ N) => NNReal.coe_nonneg (Bc v)
      linarith
    · simp [coneInProof_8, ZeroFreeHalfPlane.aevalEqRange, hμ]
  · by_cases hμ : μ ∈ windowRange p
    · simp only [coneInProof_8, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have hdrop := sumMemAdd (N := N) ha hc m μ
      have h1 := le_abs_self ((toNNRealMin N (a - c) (m + 1) μ : ℝ) - toNNRealMin N (a - c) m μ)
      have h2 := neg_abs_le ((toNNRealMin N (a - c) (m + 1) μ : ℝ) - toNNRealMin N (a - c) m μ)
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    · simp [coneInProof_8, ZeroFreeHalfPlane.aevalEqRange, hμ]
  · funext μ
    by_cases hμ : μ ∈ windowRange p
    · obtain ⟨hg, hz⟩ := subIdentity_66 (N := N) ha hc hm hμ
      simp [coneInProof_8, ZeroFreeHalfPlane.aevalEqRange, hμ, hg, hz]
    · simp [coneInProof_8, ZeroFreeHalfPlane.aevalEqRange, hμ]

theorem measurableCondition_5 (hW : IooCondition) (ha : ∀ v, MeasurableCondition n (a v)) (hc : ∀ v, MeasurableCondition n (c v))
    (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : MeasurableCondition n (coneInProof_7 N a c) := by
  have hIooIdentity : MeasurableSet (windowRange p) := by rw [hW.1 p]; exact measurableSet_Ioo
  choose MatrixFrameConeData hOneLePow using fun v => (ha v).2.1
  choose Bc hBc using fun v => (hc v).2.1
  refine ⟨fun m => ?_, ⟨∑ v ∈ N, (2 * MatrixFrameConeData v + Bc v), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Measurable.indicator (((Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)).sub
      (measurableGtCone ha hc m)).div_const 2) hIooIdentity
  · by_cases hμ : μ ∈ windowRange p
    · simp only [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
      have hg := sumBound_16 (N := N) (a - c) m (valuePos_33 hμ).le
      have hd : ∀ v ∈ N, ((a - c) v m μ : ℝ) ≤ MatrixFrameConeData v := fun v _ =>
        (NNReal.coe_le_coe.mpr (tsub_le_self.trans (hOneLePow v m μ)))
      have hs1 := Finset.sum_le_sum hd
      have hs2Impl : ∀ v ∈ N, (a v m μ : ℝ) + c v m μ ≤ MatrixFrameConeData v + Bc v := fun v _ =>
        add_le_add (NNReal.coe_le_coe.mpr (hOneLePow v m μ)) (NNReal.coe_le_coe.mpr (hBc v m μ))
      have hEquivIdentity := Finset.sum_le_sum hs2Impl
      have hB : ∀ v ∈ N, (0 : ℝ) ≤ MatrixFrameConeData v := fun v _ => NNReal.coe_nonneg _
      have hSBound_4 := Finset.sum_nonneg hB
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [NNReal.coe_sub_def]
      push_cast
      have e3Impl : ∑ v ∈ N, (2 * (MatrixFrameConeData v : ℝ) + Bc v) = 2 * ∑ v ∈ N, (MatrixFrameConeData v : ℝ) + ∑ v ∈ N, (Bc v : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have e4 : ∑ v ∈ N, ((MatrixFrameConeData v : ℝ) + Bc v) = ∑ v ∈ N, (MatrixFrameConeData v : ℝ) + ∑ v ∈ N, (Bc v : ℝ) :=
        Finset.sum_add_distrib
      have absDiv := Finset.sum_nonneg fun v (_ : v ∈ N) => NNReal.coe_nonneg (Bc v)
      have hS := Finset.sum_nonneg fun v (_ : v ∈ N) => add_nonneg (NNReal.coe_nonneg (a v m μ)) (NNReal.coe_nonneg (c v m μ))
      have hmax : max (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) - toNNRealMin N (a - c) m μ) 0 ≤
          ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) :=
        max_le (by linarith [NNReal.coe_nonneg (toNNRealMin N (a - c) m μ)]) hS
      linarith
    · simp [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, hμ]
  · by_cases hμ : μ ∈ windowRange p
    · simp only [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have hdrop := sumMemAdd (N := N) ha hc m μ
      have h1 := le_abs_self ((toNNRealMin N (a - c) (m + 1) μ : ℝ) - toNNRealMin N (a - c) m μ)
      have h2 := neg_abs_le ((toNNRealMin N (a - c) (m + 1) μ : ℝ) - toNNRealMin N (a - c) m μ)
      rw [← NNReal.coe_le_coe]
      rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
      push_cast
      exact max_le_max (by linarith) le_rfl
    · simp [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, hμ]
  · funext μ
    by_cases hμ : μ ∈ windowRange p
    · obtain ⟨hg, hz⟩ := subIdentity_66 (N := N) ha hc hm hμ
      simp [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, hμ, hg, hz]
    · simp [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, hμ]

theorem addBound_50 (hW : IooCondition) (ha : ∀ v, MeasurableCondition n (a v)) (hc : ∀ v, MeasurableCondition n (c v))
    (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ windowRange p, coneInProof_7 N a c m μ ≤ coneInProof_8 N a c m μ ∧ coneInProof_8 N a c (m + 1) μ ≤ coneInProof_7 N a c m μ := by
  intro m μ hμ
  have hμ0 := (valuePos_33 hμ).le
  have key : ∀ v ∈ N, ((a v (m + 1) μ : ℝ) + c v (m + 1) μ) + ((a - c) v (m + 1) μ : ℝ) +
      ((a - c) v m μ : ℝ) ≤ (a v m μ : ℝ) + c v m μ := by
    intro v _
    obtain ⟨h1, h2⟩ := hac v m μ hμ
    obtain ⟨h3, -⟩ := hac v (m + 1) μ hμ
    simp only [Pi.sub_apply, NNReal.coe_sub h1, NNReal.coe_sub h3]
    have : (a v (m + 1) μ : ℝ) ≤ c v m μ := by exact_mod_cast h2
    linarith
  have g1 := sumBound_16 (N := N) (a - c) m hμ0
  have g2 := sumBound_16 (N := N) (a - c) (m + 1) hμ0
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  simp only [coneInProof_8, coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
  constructor
  · exact div_le_div_of_nonneg_right (tsub_le_self.trans le_self_add) (by norm_num)
  · refine div_le_div_of_nonneg_right ?_ (by norm_num)
    apply le_tsub_of_add_le_right
    rw [← NNReal.coe_le_coe]
    push_cast
    simp only [Finset.sum_add_distrib]
    linarith

theorem addEqSum_3 (ha : ∀ v, MeasurableCondition n (a v)) (hc : ∀ v, MeasurableCondition n (c v))
    (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ windowRange p, coneInProof_8 N a c m μ + coneInProof_7 N a c m μ = ∑ v ∈ N, (a v m μ + c v m μ) := by
  intro m μ hμ
  have hg := subLeSum_4 (N := N) (a := a) (c := c) m (valuePos_33 hμ).le
  simp only [coneInProof_8, coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
  rw [← add_div, add_assoc, add_tsub_cancel_of_le hg, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

theorem subIdentity_69 (ha : ∀ v, MeasurableCondition n (a v)) (hc : ∀ v, MeasurableCondition n (c v))
    (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ windowRange p, coneInProof_8 N a c m μ - coneInProof_7 N a c m μ = toNNRealMin N (a - c) m μ := by
  intro m μ hμ
  have hg := subLeSum_4 (N := N) (a := a) (c := c) m (valuePos_33 hμ).le
  simp only [coneInProof_8, coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
  have hle : (∑ v ∈ N, (a v m μ + c v m μ) - toNNRealMin N (a - c) m μ) / 2 ≤
      (∑ v ∈ N, (a v m μ + c v m μ) + toNNRealMin N (a - c) m μ) / 2 :=
    div_le_div_of_nonneg_right (tsub_le_self.trans le_self_add) (by norm_num)
  rw [← NNReal.coe_inj, NNReal.coe_sub hle, NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub hg]
  push_cast; ring

theorem toNNRealBound_4 (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    toNNRealMin N d m μ ≤ toNNRealInProof_5 N d m μ := by
  have h0 := valuePos_33 hμ
  rw [← NNReal.coe_le_coe, maxIdentity_17 d m h0, toNNRealInProof_5, NNReal.coe_mul, Real.coe_toNNReal _ h0.le]
  exact mul_le_mul_of_nonneg_left (ZeroFreeHalfPlane.ComplexCarrier.maxBound_15 N _) h0.le

theorem coeToNNRealAbsMaxSubMaxLeAbs (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(toNNRealMin N d m μ : ℝ) - toNNRealMin N d' m μ| ≤ ∑ v ∈ N, |(d v m μ : ℝ) - d' v m μ| := by
  rw [toNNRealMin, toNNRealMin, Real.coe_toNNReal', Real.coe_toNNReal']
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) - 2 * μ) -
      (∑ v ∈ N, (2 * min (d' v m μ : ℝ) μ - d' v m μ) - 2 * μ) =
      ∑ v ∈ N, ((2 * min (d v m μ : ℝ) μ - d v m μ) - (2 * min (d' v m μ : ℝ) μ - d' v m μ)) by
    simp only [Finset.sum_sub_distrib]; ring]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => minLeSub _ _ _)

theorem addBound_96 (hW : IooCondition) (ha : ∀ v, MeasurableCondition n (a v)) (hc : ∀ v, MeasurableCondition n (c v))
    (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, MeasurableCondition n (a' v)) →
      (∀ v, MeasurableCondition n (c' v)) → (∀ v i, ∀ μ ∈ windowRange p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ windowRange p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |rangeToNNReal p n N a' c' - rangeToNNReal p n N a c| ≤ K * δ ∧
        finrankZMod p n (coneInProof_8 N a' c') (coneInProof_8 N a c) ≤ K * δ ∧ finrankZMod p n (coneInProof_7 N a' c') (coneInProof_7 N a c) ≤ K * δ := by
  exact MeasurablePiIffDistLePiDistTheory.addBound_96 hW ha hc hac

theorem addEqRange_2 (hW : IooCondition) (ha : ∀ v, MeasurableCondition n (a v)) (hc : ∀ v, MeasurableCondition n (c v))
    (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    cardEqT p n (coneInProof_8 N a c) (coneInProof_8 N a c) + cardEqT p n (coneInProof_7 N a c) (coneInProof_7 N a c) + rangeToNNReal p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (toNNRealInProof_5 N (a - c) m μ : ℝ) ^ 2) ∂logMeasure p := by
  exact MeasurablePiIffDistLePiDistTheory.addEqRange_2 hW ha hc hac

theorem cardIdentity_15 (hW : IooCondition) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a₀) (hc : MeasurableCondition n c₀)
    (hac : ∀ i, ∀ μ ∈ windowRange p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ windowRange p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    rangeToNNReal p n N (fun _ => a₀) (fun _ => c₀) = 0 ∧
      ∀ m, ∀ μ ∈ windowRange p, coneInProof_8 N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (a₀ m μ - toNNRealInProof_6 N.card a₀ c₀ m μ) ∧
        coneInProof_7 N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (c₀ m μ + toNNRealInProof_6 N.card a₀ c₀ m μ) := by
  have hk0Impl : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  refine ⟨?_, fun m μ hμ => ?_⟩
  · rw [rangeToNNReal]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => setIntegral_eq_zero_of_forall_eq_zero fun μ hμ => ?_)
    obtain ⟨h1, h2⟩ := subEqCard_4 (N := N) hk m (valuePos_33 hμ) (hac m μ hμ).1 (hd m μ hμ)
    rw [h1, h2, sub_self]
  · have h0 := valuePos_33 hμ
    obtain ⟨h1, -⟩ := subEqCard_4 (N := N) hk m h0 (hac m μ hμ).1 (hd m μ hμ)
    have hcle : (c₀ m μ : ℝ) ≤ a₀ m μ := by exact_mod_cast (hac m μ hμ).1
    simp only [coneInProof_8, coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, toNNRealInProof_6]
    split_ifs at h1 ⊢ with he
    · have hg : toNNRealMin N ((fun _ => a₀) - fun _ => c₀) m μ = 0 := by exact_mod_cast h1
      rw [hg, he]
      simp only [Finset.sum_const, nsmul_eq_mul, add_zero, tsub_zero]
      constructor <;> (rw [← NNReal.coe_inj]; push_cast; ring)
    · obtain ⟨hd1Impl, hd2Impl⟩ := (hd m μ hμ).resolve_left he
      have factorialInProof_2 : 2 * μ ≤ N.card * ((a₀ m μ : ℝ) - c₀ m μ) := by
        have := (div_le_iff₀ hk0Impl).mp hd1Impl; linarith
      have hsh : ((μ.toNNReal / N.card : ℝ≥0) : ℝ) = μ / N.card := by
        rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_natCast]
      have hle : μ.toNNReal / N.card ≤ a₀ m μ := by
        rw [← NNReal.coe_le_coe, hsh, div_le_iff₀ hk0Impl]
        nlinarith [NNReal.coe_nonneg (c₀ m μ)]
      have hg : toNNRealMin N ((fun _ => a₀) - fun _ => c₀) m μ ≤ ∑ v ∈ N, (a₀ m μ + c₀ m μ) := by
        rw [← NNReal.coe_le_coe, h1]; push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        nlinarith [NNReal.coe_nonneg (c₀ m μ)]
      constructor
      · rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_add, h1, NNReal.coe_mul, NNReal.coe_sub hle, hsh]
        push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring
      · rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_sub hg, h1, NNReal.coe_mul, NNReal.coe_add, hsh]
        push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring

theorem measurableConditionLeToNNReal (hW : IooCondition) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a₀) (hc : MeasurableCondition n c₀)
    (hac : ∀ i, ∀ μ ∈ windowRange p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ windowRange p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    MeasurableCondition n (fun m => ZeroFreeHalfPlane.aevalEqRange p (a₀ m - toNNRealInProof_6 N.card a₀ c₀ m)) ∧
      MeasurableCondition n (fun m => ZeroFreeHalfPlane.aevalEqRange p (c₀ m + toNNRealInProof_6 N.card a₀ c₀ m)) ∧
      ∀ m, ∀ μ ∈ windowRange p, ZeroFreeHalfPlane.aevalEqRange p (c₀ m + toNNRealInProof_6 N.card a₀ c₀ m) μ ≤ ZeroFreeHalfPlane.aevalEqRange p (a₀ m - toNNRealInProof_6 N.card a₀ c₀ m) μ ∧
        ZeroFreeHalfPlane.aevalEqRange p (a₀ (m + 1) - toNNRealInProof_6 N.card a₀ c₀ (m + 1)) μ ≤ ZeroFreeHalfPlane.aevalEqRange p (c₀ m + toNNRealInProof_6 N.card a₀ c₀ m) μ := by
  have hIooIdentity : MeasurableSet (windowRange p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have hsmImpl : ∀ m, Measurable (toNNRealInProof_6 N.card a₀ c₀ m) := by
    intro m
    have hE : MeasurableSet {x | a₀ m x = c₀ m x} := by
      have : {x | a₀ m x = c₀ m x} = {x | a₀ m x ≤ c₀ m x} ∩ {x | c₀ m x ≤ a₀ m x} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; exact le_antisymm_iff
      rw [this]
      exact (measurableSet_le (ha.1 m) (hc.1 m)).inter (measurableSet_le (hc.1 m) (ha.1 m))
    exact Measurable.ite hE measurable_const (measurable_real_toNNReal.div_const _)
  have facts : ∀ m, ∀ μ ∈ windowRange p, c₀ m μ + toNNRealInProof_6 N.card a₀ c₀ m μ + toNNRealInProof_6 N.card a₀ c₀ m μ ≤ a₀ m μ ∧
      (toNNRealInProof_6 N.card a₀ c₀ m μ : ℝ) ≤ μ := fun m μ hμ =>
    inlEqExpBound (N := N) hk m (valuePos_33 hμ) (hac m μ hμ).1 (hd m μ hμ)
  have hsa : ∀ m, ∀ μ ∈ windowRange p, toNNRealInProof_6 N.card a₀ c₀ m μ ≤ a₀ m μ := fun m μ hμ =>
    le_trans (by simp only [add_assoc]; exact le_add_self.trans (add_le_add_right le_add_self _)) (facts m μ hμ).1
  have hValuationIff : ∀ m μ, toNNRealInProof_6 N.card a₀ c₀ (m + 1) μ = 0 ∨
      toNNRealInProof_6 N.card a₀ c₀ (m + 1) μ = μ.toNNReal / N.card := by
    intro m μ; unfold toNNRealInProof_6; split_ifs <;> simp
  have hCardIdentity_52 : ∀ m μ, toNNRealInProof_6 N.card a₀ c₀ m μ = 0 ∨ toNNRealInProof_6 N.card a₀ c₀ m μ = μ.toNNReal / N.card := by
    intro m μ; unfold toNNRealInProof_6; split_ifs <;> simp
  obtain ⟨MatrixFrameConeData, hOneLePow⟩ := ha.2.1
  obtain ⟨Bc, hBc⟩ := hc.2.1
  refine ⟨⟨fun m => ((ha.1 m).sub (hsmImpl m)).indicator hIooIdentity, ⟨MatrixFrameConeData, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => ((hc.1 m).add (hsmImpl m)).indicator hIooIdentity, ⟨Bc + p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun m μ hμ => ?_⟩
  · by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]; exact tsub_le_self.trans (hOneLePow m μ)
    · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]
  · by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have h1 := hsa m μ hμ
      have h2 := hsa (m + 1) μ hμ
      have hf := (facts m μ hμ).1
      have hi := (hac m μ hμ).2
      have hst := ha.2.2.1 m μ
      rw [← NNReal.coe_le_coe, NNReal.coe_sub h1, NNReal.coe_sub h2]
      rw [← NNReal.coe_le_coe] at hf hi hst
      push_cast at hf hi hst
      rcases hValuationIff m μ with hs | hs <;> rcases hCardIdentity_52 m μ with hs' | hs' <;> rw [hs] <;> rw [hs'] at hf ⊢ <;>
        push_cast at hf ⊢ <;> linarith [NNReal.coe_nonneg (μ.toNNReal / N.card), NNReal.coe_nonneg (c₀ m μ)]
    · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]
  · funext μ
    have h1 := congrFun (ha.2.2.2 m hm) μ
    have h2 := congrFun (hc.2.2.2 m hm) μ
    simp [ZeroFreeHalfPlane.aevalEqRange, toNNRealInProof_6, h1, h2]
  · by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have hs := (facts m μ hμ).2
      have hp : μ < p := by have := hμ; rw [hW.1 p] at this; exact this.2
      rw [← NNReal.coe_le_coe]; push_cast
      have := NNReal.coe_le_coe.mpr (hBc m μ)
      linarith
    · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]
  · by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have hf := (facts (m + 1) μ hμ).1
      have hi := (hac m μ hμ).2
      have hst := hc.2.2.1 m μ
      rw [← NNReal.coe_le_coe] at hf hi hst ⊢
      push_cast at hf hi hst ⊢
      rcases hValuationIff m μ with hs | hs <;> rcases hCardIdentity_52 m μ with hs' | hs' <;> rw [hs] at hf ⊢ <;> rw [hs'] <;>
        push_cast at hf ⊢ <;> linarith [NNReal.coe_nonneg (μ.toNNReal / N.card), NNReal.coe_nonneg (c₀ m μ)]
    · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]
  · funext μ
    have h1 := congrFun (ha.2.2.2 m hm) μ
    have h2 := congrFun (hc.2.2.2 m hm) μ
    simp [ZeroFreeHalfPlane.aevalEqRange, toNNRealInProof_6, h1, h2]
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    have h1 := hsa m μ hμ
    have h2 := hsa (m + 1) μ hμ
    have hf := (facts m μ hμ).1
    have hi := (hac m μ hμ).2
    refine ⟨le_tsub_of_add_le_right hf, ?_⟩
    exact tsub_le_self.trans (hi.trans le_self_add)

end ZeroFreeHalfPlane.Cone
