module
public import P.PrimeDigitModels.WeightApproximation.MeasurePrimeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory.LeTsubOfAddLeRightZeroTsubTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0
open ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def coneInProof_19 (n : ℕ) (r : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => a i μ - coneInProof_2 n (fun _ : ℝ => r) i μ

theorem measurableConditionGt_2 (n : ℕ) (r : ℝ≥0) : MeasurableCondition n (coneInProof_2 n (fun _ : ℝ => r)) := by
  refine ⟨fun i => ?_, ⟨r, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold coneInProof_2; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold coneInProof_2; split_ifs
    · exact le_rfl
    · exact zero_le
  · unfold coneInProof_2; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold coneInProof_2; rw [if_neg (by omega)]

theorem rIdentity_9 {r : ℝ≥0} {i : ℕ} (hi : i < n) (μ : ℝ) : coneInProof_2 n (fun _ : ℝ => r) i μ = r := by
  simp only [coneInProof_2, if_pos hi]

theorem measurableCondition_31 (ha : MeasurableCondition n a) (r : ℝ≥0) : MeasurableCondition n (coneInProof_19 n r a) := by
  have hβ := measurableConditionGt_2 n r
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (hβ.1 i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, fun i μ => ?_,
    fun i hi => ?_⟩
  · unfold coneInProof_19
    by_cases h : i + 1 < n
    · rw [rIdentity_9 h, rIdentity_9 (by omega)]
      exact tsub_le_tsub_right (ha.2.2.1 i μ) r
    · rw [ha.2.2.2 (i + 1) (by omega), Pi.zero_apply, zero_tsub]
      exact zero_le
  · funext μ
    simp [coneInProof_19, ha.2.2.2 i hi]

theorem addIdentity_225 (ha : MeasurableCondition n a) {r : ℝ≥0} (hra : ∀ μ ∈ windowRange p, r ≤ a (n - 1) μ) (i : ℕ) :
    ∀ μ ∈ windowRange p, a i μ = (coneInProof_2 n (fun _ : ℝ => r) + coneInProof_19 n r a) i μ := by
  intro μ hμ
  have hanti : Antitone fun k => a k μ := antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  show a i μ = coneInProof_2 n (fun _ : ℝ => r) i μ + (a i μ - coneInProof_2 n (fun _ : ℝ => r) i μ)
  rw [add_tsub_cancel_of_le]
  by_cases h : i < n
  · rw [rIdentity_9 h]
    exact (hra μ hμ).trans (hanti (by omega : i ≤ n - 1))
  · simp only [coneInProof_2, if_neg h, Pi.zero_apply]
    exact zero_le

theorem gam_9 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) :
    IsBoundedWeight p (gam U) :=
  ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact multiplicativeIff hW hUI μ⟩⟩

theorem measurePrimeIdentity_5 (hW : IooCondition) {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ, g μ ≤ B') {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f + g)) γ = weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) γ + weightInner p (ZeroFreeHalfPlane.aevalEqRange p g) γ := by
  have h : ZeroFreeHalfPlane.aevalEqRange p (f + g) = ZeroFreeHalfPlane.aevalEqRange p f + ZeroFreeHalfPlane.aevalEqRange p g := by
    funext μ
    by_cases hμ : μ ∈ windowRange p
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  rw [h, measurePrimeIdentity_2 (ZeroFreeHalfPlane.aevalEqRange p f + ZeroFreeHalfPlane.aevalEqRange p g) γ, measurePrimeIdentity (measurableSetMeasurableSetIoo hW hf hfB) (measurableSetMeasurableSetIoo hW hg hgB) hγ,
    measurePrimeIdentity_2 γ (ZeroFreeHalfPlane.aevalEqRange p f), measurePrimeIdentity_2 γ (ZeroFreeHalfPlane.aevalEqRange p g)]

theorem measurePrimeIdentity_36 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) (ha : MeasurableCondition n a)
    (hc : MeasurableCondition n c) (m i : ℕ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((a + c) i)) (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 m (gam U) i)) +
            (if i = m then weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c i)) (gam U) else 0) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a i)) (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 m (gam U) i)) +
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c i)) (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 (m + 1) (gam U) i)) := by
  have hγ := gam_9 hW hU hUI
  have hcg : ZeroFreeHalfPlane.aevalEqRange p (gam U) = gam U := by simpa using gamIdentity_2 hUI (1 : ℝ≥0)
  obtain ⟨MatrixFrameConeData, hOneLePow⟩ := ha.2.1
  obtain ⟨Bc, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · rw [show coneInProof_2 m (gam U) i = gam U by simp [coneInProof_2, h],
      show coneInProof_2 (m + 1) (gam U) i = gam U by simp [coneInProof_2, show i < m + 1 by omega], hcg, if_neg h.ne,
      add_zero, Pi.add_apply]
    exact measurePrimeIdentity_5 hW (ha.1 i) (hc.1 i) (hOneLePow i) (hBc i) hγ
  · subst h
    rw [show coneInProof_2 i (gam U) i = 0 by simp [coneInProof_2], show coneInProof_2 (i + 1) (gam U) i = gam U by simp [coneInProof_2],
      if_pos rfl, hcg, valueEqZero_118]
    simp only [measurePrimeEqZero, zero_add]
  · rw [show coneInProof_2 m (gam U) i = 0 by simp [coneInProof_2, show ¬ i < m by omega],
      show coneInProof_2 (m + 1) (gam U) i = 0 by simp [coneInProof_2, show ¬ i < m + 1 by omega], if_neg h.ne', valueEqZero_118]
    simp only [measurePrimeEqZero, add_zero]

theorem gamIdentity_17 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p)
    (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {m : ℕ} (hm : m < n) :
    cardEqT p n (a + c) (coneInProof_2 m (gam U)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c m)) (gam U) =
      cardEqT p n a (coneInProof_2 m (gam U)) + cardEqT p n c (coneInProof_2 (m + 1) (gam U)) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => measurePrimeIdentity_36 hW hU hUI ha hc m i
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm)] at h
  unfold cardEqT
  exact h

theorem measurePrimeIdentity_30 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) (ha : MeasurableCondition n a)
    (hc : MeasurableCondition n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ windowRange p, r ≤ a (n - 1) μ)
    (hcrImpl : ∀ μ ∈ U, c m μ + r ≤ a m μ) (i : ℕ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((a + c) i)) (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 m (gam U) i)) +
            (if i = m then weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c i)) (gam U) else 0) =
      (if i < m then weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun _ : ℝ => r)) (gam U) else 0) +
        (weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((coneInProof_19 n r a + c) i)) (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 m (gam U) i)) +
          weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_19 n r a i ⊓ c i))
            (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 (m + 1) (gam U) i - coneInProof_2 m (gam U) i))) := by
  have hγ := gam_9 hW hU hUI
  have hcg : ZeroFreeHalfPlane.aevalEqRange p (gam U) = gam U := by simpa using gamIdentity_2 hUI (1 : ℝ≥0)
  have ha' := measurableCondition_31 ha r
  obtain ⟨MatrixFrameConeData, hOneLePow⟩ := ha'.2.1
  obtain ⟨Bc, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have hinImpl : i < n := by omega
    rw [show coneInProof_2 m (gam U) i = gam U by simp [coneInProof_2, h],
      show coneInProof_2 (m + 1) (gam U) i = gam U by simp [coneInProof_2, show i < m + 1 by omega], tsub_self, valueEqZero_118,
      if_neg h.ne, if_pos h]
    simp only [measurePrimeEqZero,         hcg, add_zero]
    have hsum : ZeroFreeHalfPlane.aevalEqRange p ((a + c) i) = ZeroFreeHalfPlane.aevalEqRange p ((fun _ : ℝ => r) + (coneInProof_19 n r a + c) i) := by
      funext μ
      by_cases hμ : μ ∈ windowRange p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.add_apply]
        rw [addIdentity_225             ha hra i μ hμ]
        simp only [Pi.add_apply, rIdentity_9 hinImpl, add_assoc]
      · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
    rw [hsum]
    exact measurePrimeIdentity_5 hW measurable_const ((ha'.1 i).add (hc.1 i)) (fun _ => le_rfl) (B' := MatrixFrameConeData + Bc)
      (fun μ => add_le_add (hOneLePow i μ) (hBc i μ)) hγ
  · subst h
    rw [show coneInProof_2 i (gam U) i = 0 by simp [coneInProof_2], show coneInProof_2 (i + 1) (gam U) i = gam U by simp [coneInProof_2],
      tsub_zero, if_pos rfl, if_neg (lt_irrefl i), hcg, valueEqZero_118]
    simp only [measurePrimeEqZero, zero_add]
    unfold weightInner
    congr 1
    funext μ
    by_cases hμU : μ ∈ U
    · have hμ := hUI hμU
      have hle : c i μ ≤ coneInProof_19 n r a i μ := by
        unfold coneInProof_19
        rw [rIdentity_9 hm]
        exact le_tsub_of_add_le_right (hcrImpl μ hμU)
      simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.inf_apply]
      rw [inf_eq_right.2 hle]
    · simp [gam, Set.indicator_of_notMem hμU]
  · rw [show coneInProof_2 m (gam U) i = 0 by simp [coneInProof_2, show ¬ i < m by omega],
      show coneInProof_2 (m + 1) (gam U) i = 0 by simp [coneInProof_2, show ¬ i < m + 1 by omega], if_neg h.ne',
      if_neg (by omega : ¬ i < m), tsub_self, valueEqZero_118]
    simp only [measurePrimeEqZero, add_zero]

theorem gamEqMeasurePrime_2 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p)
    (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ windowRange p, r ≤ a (n - 1) μ)
    (hcrImpl : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    cardEqT p n (a + c) (coneInProof_2 m (gam U)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c m)) (gam U) =
      m * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun _ : ℝ => r)) (gam U) +
        (cardEqT p n (coneInProof_19 n r a + c) (coneInProof_2 m (gam U)) +
          ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_19 n r a i ⊓ c i))
            (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_2 (m + 1) (gam U) i - coneInProof_2 m (gam U) i))) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => measurePrimeIdentity_30 hW hU hUI ha hc hm hra hcrImpl i
  have hs : ∑ i ∈ Finset.range n, (if i < m then weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun _ : ℝ => r)) (gam U) else 0) =
      m * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun _ : ℝ => r)) (gam U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm), hs] at h
  unfold cardEqT
  exact h

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory.LeTsubOfAddLeRightZeroTsubTheory
