module
public import P.LogMeasureWeights.ConePointAverages.MatrixLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.SubmonoidEndBound2
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.LogMeasureWeights.ConePointAverages.MatrixEqRange
public import P.GaloisReductionEstimates.LiftingModels.Surjective
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem multiplicativeIff (hW : IooCondition) {U : Set ℝ} (hUI : U ⊆ windowRange p) (μ : ℝ) : gam U μ ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [gam, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    simpa using h.2.le
  · simp [gam, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
theorem measurableConditionGam (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {j : ℕ}
    (hj : j ≤ n) : MeasurableCondition n (coneInProof_2 j (gam U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold coneInProof_2; split_ifs
    · exact measurable_real_toNNReal.indicator hU
    · exact measurable_const
  · unfold coneInProof_2; split_ifs
    · exact multiplicativeIff hW hUI μ
    · exact zero_le
  · unfold coneInProof_2; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold coneInProof_2; rw [if_neg (by omega)]

omit [W.IsDense] in
theorem measurableConditionGtGam_3 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (ha : MeasurableCondition n a) (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hToNNRealLeSub : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    MeasurableCondition n (fun i μ => a i μ - θ * coneInProof_2 (m + 1) (gam U) i μ) := by
  have hb := measurableConditionGam (n := n) hW hU hUI (j := m + 1) (by omega)
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [coneInProof_2]
    by_cases hμ : μ ∈ U
    · have hg : gam U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m + 1
      · rw [if_pos h1, if_pos (by omega : i < m + 1)]
        exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · by_cases h2 : i < m + 1
        · have himImpl : i = m := by omega
          subst himImpl
          rw [if_neg h1, if_pos h2,   Pi.zero_apply, mul_zero, tsub_zero, hg]
          exact (hac i μ (hUI hμ)).2.trans
            (le_tsub_of_add_le_left   ((le_tsub_iff_right (hac i μ (hUI hμ)).1).mp (hToNNRealLeSub μ hμ)))
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact ha.2.2.1 i μ
    · have hg : gam U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact ha.2.2.1 i μ
  · funext μ
    simp [ha.2.2.2 i hi]

omit [W.IsDense] in
theorem measurableConditionGtGam_2 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (hc : MeasurableCondition n c) (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hToNNRealLeSub : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    MeasurableCondition n (fun i μ => c i μ - θ * coneInProof_2 m (gam U) i μ) := by
  have hb := measurableConditionGam (n := n) hW hU hUI (j := m) (by omega)
  obtain ⟨B, hB⟩ := hc.2.1
  refine ⟨fun i => (hc.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [coneInProof_2]
    by_cases hμ : μ ∈ U
    · have hg : gam U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m
      · rw [if_pos h1, if_pos (by omega : i < m)]
        exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · by_cases h2 : i < m
        · have himImpl : i + 1 = m := by omega
          rw [if_neg h1, if_pos h2, Pi.zero_apply, mul_zero, tsub_zero, hg]
          have h3 := (hac m μ (hUI hμ)).1
          have h4 := (hac i μ (hUI hμ)).2
          rw [himImpl] at h4
          have h5 : c m μ ≤ a m μ - θ     * μ.toNNReal :=
            le_tsub_of_add_le_left ((le_tsub_iff_right h3).mp (hToNNRealLeSub μ hμ))
          rw [himImpl]
          exact h5.trans (tsub_le_tsub_right h4 _)
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact hc.2.2.1 i μ
    · have hg : gam U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact hc.2.2.1 i μ
  · funext μ
    simp [hc.2.2.2 i hi]

omit [W.IsDense] in
theorem gamIdentity_2 {U : Set ℝ} (hUI : U ⊆ windowRange p) (t : ℝ≥0) : ZeroFreeHalfPlane.aevalEqRange p (t • gam U) = t • gam U := by
  funext μ
  by_cases hμ : μ ∈ windowRange p
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
  · have hμU : μ ∉ U := fun h => hμ (hUI h)
    simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, gam, Set.indicator_of_notMem hμU]

omit [W.IsDense] in
theorem gamEqMeasurePrime_3 {U : Set ℝ} (hUI : U ⊆ windowRange p) (t t' : ℝ≥0) :
    hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (t • gam U)) (ZeroFreeHalfPlane.aevalEqRange p (t' • gam U)) = ((t : ℝ) - t') ^ 2 * weightInner p (gam U) (gam U) := by
  rw [gamIdentity_2 hUI, gamIdentity_2 hUI]
  unfold hasSumGtSum weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem finrankZModEqMeasurePrime {U : Set ℝ} (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) :
    finrankZMod p n (gam_5 U m ε) (coneInProof_2 (m + 1) (gam U)) = (ε : ℝ) ^ 2 * weightInner p (gam U) (gam U) := by
  unfold finrankZMod
  rw [Finset.sum_eq_single m]
  · have h1 : gam_5 U m ε m = (1 - ε) • gam U := by simp [gam_5]
    have h2 : coneInProof_2 (m + 1) (gam U) m = (1 : ℝ≥0) •  gam U := by simp [coneInProof_2]
    rw [h1, h2, gamEqMeasurePrime_3 hUI, NNReal.coe_sub hε]
    push_cast
    ring
  · intro i _ hi
    have h : gam_5 U m ε i = coneInProof_2 (m + 1) (gam U) i := by
      simp only [gam_5, coneInProof_2]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold hasSumGtSum
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem finrankZModEqMeasurePrime_2 {U : Set ℝ} (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n) (ε : ℝ≥0) :
    finrankZMod p n (gam_4 U m ε) (coneInProof_2 m (gam U)) = (ε : ℝ) ^ 2 * weightInner p (gam U) (gam U) := by
  unfold finrankZMod
  rw [Finset.sum_eq_single m]
  · have h1 : gam_4 U m ε m = ε • gam U := by simp [gam_4]
    have h2 : coneInProof_2 m (gam U) m = (0 : ℝ≥0) •  gam U := by simp [coneInProof_2]
    rw [h1, h2, gamEqMeasurePrime_3 hUI]
    push_cast
    ring
  · intro i _ hi
    have h : gam_4 U m ε i = coneInProof_2 m (gam U) i := by
      simp only [gam_4, coneInProof_2]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold hasSumGtSum
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem measurableCondition_20 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ}
    (hm : m < n) (ε : ℝ≥0) : MeasurableCondition n (gam_5 U m ε) := by
  have hg : Measurable (gam U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, (1 - ε) * gam U μ ≤ gam U μ := fun μ =>
    (mul_le_mul_of_nonneg_right tsub_le_self zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold gam_5; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold gam_5; split_ifs
    · exact multiplicativeIff hW hUI μ
    · exact (hle μ).trans (multiplicativeIff hW hUI μ)
    · exact zero_le
  · unfold gam_5
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold gam_5; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem measurableCondition_8 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ}
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) : MeasurableCondition n (gam_4 U m ε) := by
  have hg : Measurable (gam U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, ε * gam U μ ≤ gam U μ := fun μ =>
    (mul_le_mul_of_nonneg_right hε zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold gam_4; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold gam_4; split_ifs
    · exact multiplicativeIff hW hUI μ
    · exact (hle μ).trans (multiplicativeIff hW hUI μ)
    · exact zero_le
  · unfold gam_4
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold gam_4; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem measurableSetMeasurableSetIoo (hW : IooCondition) {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) :
    IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p f) := by
  have hIooIdentity : MeasurableSet (windowRange p) := by rw [hW.1 p]; exact measurableSet_Ioo
  refine ⟨hf.indicator hIooIdentity, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]; exact hB μ
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]; exact zero_le

omit [W.IsDense] in
theorem measurePrimeIdentity_34 (f g : ℝ → ℝ≥0) (t : ℝ≥0) : weightInner p f (t • g) = t * weightInner p f g := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem measurePrimeEqZero (f : ℝ → ℝ≥0) : weightInner p f 0 = 0 := by
  unfold weightInner; simp

omit [W.IsDense] in
theorem valueEqZero_118 : ZeroFreeHalfPlane.aevalEqRange p 0 = 0 := by
  funext μ; simp [ZeroFreeHalfPlane.aevalEqRange]

omit [W.IsDense] in
theorem measurePrimeIdentity_2 (f g : ℝ → ℝ≥0) : weightInner p f g = weightInner p g f := by
  unfold weightInner; congr 1; funext μ; ring

omit [W.IsDense] in
theorem measurePrimeIdentity_20 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hToNNRealLeSub : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) (i : ℕ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((fun μ => a i μ - θ * coneInProof_2 (m + 1) (gam U) i μ) + fun μ => c i μ - θ * coneInProof_2 m (gam U) i μ))
            (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 m (gam U) i)) +
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((fun μ => a i μ - θ * coneInProof_2 (m + 1) (gam U) i μ) ⊓ fun μ => c i μ - θ * coneInProof_2 m (gam U) i μ))
        (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 (m + 1) (gam U) i - coneInProof_2 m (gam U) i)) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a i)) (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 m (gam U) i)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c i)) (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 (m + 1) (gam U) i)) -
        (if i < m then 2 * θ * weightInner p (gam U) (gam U) else 0) := by
  classical
  have hcg : ZeroFreeHalfPlane.aevalEqRange p (gam U) = gam U := by simpa using gamIdentity_2 hUI (1 : ℝ≥0)
  have hg0 : ∀ μ, μ ∉ U → gam U μ = 0 := fun μ h => Set.indicator_of_notMem h _
  have hgU : ∀ μ, μ ∈ U → gam U μ = μ.toNNReal := fun μ h => Set.indicator_of_mem h _
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have hGamEqMeasurableRealToNNReal : IsBoundedWeight p (gam U) := ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact multiplicativeIff hW hUI μ⟩⟩
  obtain ⟨MatrixFrameConeData, hOneLePow⟩ := ha.2.1
  obtain ⟨Bc, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have he : coneInProof_2 m (gam U) i = gam U := by simp [coneInProof_2, h]
    have hb : coneInProof_2 (m + 1) (gam U) i = gam U := by simp [coneInProof_2, show i < m + 1 by omega]
    rw [he, hb, tsub_self, valueEqZero_118, measurePrimeEqZero,             add_zero, if_pos h, hcg]
    rw [measurePrimeIdentity_2 _ (gam U), measurePrimeIdentity_2 _ (gam U),    measurePrimeIdentity_2 _ (gam U)]
    have hsum : ZeroFreeHalfPlane.aevalEqRange p (a i) + ZeroFreeHalfPlane.aevalEqRange p (c i) =
        ZeroFreeHalfPlane.aevalEqRange p ((fun μ => a i μ - θ * gam U μ) + fun μ => c i μ - θ * gam U μ) + (2 * θ) • gam U := by
      funext μ
      by_cases hμ : μ ∈ windowRange p
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
        have h1 : θ * gam U μ ≤ a i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]; exact (hToNNRealLeSub μ hμU).trans  (tsub_le_self.trans (hanti μ (by omega)))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        have h2 : θ * gam U μ ≤ c i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]
            exact (hToNNRealLeSub μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        rw [two_mul, add_mul, add_add_add_comm, tsub_add_cancel_of_le h1, tsub_add_cancel_of_le h2]
      · have hμU : μ ∉ U := fun h' => hμ (hUI h')
        simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, hg0 μ hμU]
    have hca : IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p (a i)) := measurableSetMeasurableSetIoo hW (ha.1 i) (hOneLePow i)
    have hcc : IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p (c i)) := measurableSetMeasurableSetIoo hW (hc.1 i) (hBc i)
    have hX : IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p ((fun μ => a i μ - θ * gam U μ) + fun μ => c i μ - θ * gam U μ)) :=
      measurableSetMeasurableSetIoo hW (((ha.1 i).sub (measurable_const.mul    hGamEqMeasurableRealToNNReal.1)).add ((hc.1 i).sub (measurable_const.mul hGamEqMeasurableRealToNNReal.1)))
        (B := MatrixFrameConeData + Bc) fun μ => add_le_add (tsub_le_self.trans (hOneLePow i μ)) (tsub_le_self.trans (hBc i μ))
    have e1 := measurePrimeIdentity hca hcc hGamEqMeasurableRealToNNReal
    rw [hsum, measurePrimeIdentity hX (hGamEqMeasurableRealToNNReal.smul _) hGamEqMeasurableRealToNNReal, measurePrimeIdentity_34] at e1
    push_cast at e1
    linarith
  · subst h
    have he : coneInProof_2 i (gam U) i = 0 := by simp [coneInProof_2]
    have hb : coneInProof_2 (i + 1) (gam U) i = gam U := by simp [coneInProof_2]
    rw [he, hb, tsub_zero, valueEqZero_118, measurePrimeEqZero, measurePrimeEqZero, zero_add, zero_add, if_neg (lt_irrefl i),
      sub_zero, hcg]
    congr 1
    funext μ
    by_cases hμ : μ ∈ windowRange p
    · simp only [Pi.inf_apply, Pi.zero_apply, mul_zero, tsub_zero, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
      apply min_eq_right
      by_cases hμU : μ ∈ U
      · rw [hgU μ hμU]
        exact le_tsub_of_add_le_left ((le_tsub_iff_right (hac i μ hμ).1).mp (hToNNRealLeSub μ hμU))
      · rw [hg0 μ hμU, mul_zero, tsub_zero]; exact (hac i μ hμ).1
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  · have he : coneInProof_2 m (gam U) i = 0 := by simp [coneInProof_2, show ¬ i < m by omega]
    have hb : coneInProof_2 (m + 1) (gam U) i = 0 := by simp [coneInProof_2, show ¬ i < m + 1 by omega]
    rw [he, hb, if_neg (by omega)]
    simp [valueEqZero_118, measurePrimeEqZero]

end ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory
