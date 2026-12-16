module
public import P.LogMeasureWeights.ConePointAverages.GamEqSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.ToNNReal
public import P.PrimeDigitModels.WeightApproximation.StarIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition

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

theorem gamIdentity_32 (U : Set ℝ) (t : ℝ≥0) (j i : ℕ) (μ : ℝ) :
    (t • coneInProof_2 j (gam U)) i μ = if i < j then t * gam U μ else 0 := by
  unfold coneInProof_2
  by_cases h : i < j <;> simp [h]

theorem measurableGam_6 {U : Set ℝ} (hU : MeasurableSet U) (t : ℝ≥0) (j i : ℕ) :
    Measurable ((t • coneInProof_2 j (gam U)) i) := by
  have hg : Measurable (gam U) := measurable_real_toNNReal.indicator hU
  unfold coneInProof_2
  by_cases h : i < j
  · simp [h, hg.const_smul]
  · rw [Pi.smul_apply, if_neg h, _root_.smul_zero]
    exact measurable_zero

theorem measurableConditionGtSub {a f : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hf : ∀ i, Measurable (f i))
    (hdec : ∀ i μ, a (i + 1) μ - f (i + 1) μ ≤ a i μ - f i μ) : MeasurableCondition n (a - f) := by
  obtain ⟨hm, ⟨B, hB⟩, -, hz⟩ := ha
  refine ⟨fun i => (hm i).sub (hf i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, hdec, fun i hi => ?_⟩
  funext μ
  simp [hz i hi]

theorem measurableConditionEqMin {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {ω : ℝ≥0}
    (hω : ∀ μ ∈ U, a m μ - c m μ = ω * μ.toNNReal) :
    MeasurableCondition n (a - min ω 1 • coneInProof_2 (m + 1) (gam U)) ∧ MeasurableCondition n (c - min ω 1 • coneInProof_2 m (gam U)) ∧
      (∀ i, ∀ μ ∈ windowRange p, (c - min ω 1 • coneInProof_2 m (gam U)) i μ ≤ (a - min ω 1 • coneInProof_2 (m + 1) (gam U)) i μ) ∧
      min ω 1 • coneInProof_2 (m + 1) (gam U) + (a - min ω 1 • coneInProof_2 (m + 1) (gam U)) = a ∧
      min ω 1 • coneInProof_2 m (gam U) + (c - min ω 1 • coneInProof_2 m (gam U)) = c := by
  set θ := min ω 1 with hθ
  have hLeOfPowLePowLeftIdentity : θ ≤ ω := min_le_left _ _
  have hanti : ∀ μ {i j : ℕ}, i ≤ j → a j μ ≤ a i μ := fun μ i j h =>
    antitone_nat_of_succ_le (f := fun k => a k μ) (fun k => ha.2.2.1 k μ) h
  have hgam : ∀ μ, μ ∉ U → gam U μ = 0 := fun μ hμ => Set.indicator_of_notMem hμ _
  have key : ∀ μ ∈ U, c m μ + θ * gam U μ ≤ a m μ := by
    intro μ hμ
    have hca := (hac m μ (hUI hμ)).1
    have h1 : θ * gam U μ ≤ a m μ - c m μ := by
      rw [hω μ hμ, gam, Set.indicator_of_mem hμ]
      exact mul_le_mul_of_nonneg_right hLeOfPowLePowLeftIdentity zero_le
    calc c m μ + θ * gam U μ ≤ c m μ + (a m μ - c m μ) := add_le_add le_rfl h1
      _ = a m μ := add_tsub_cancel_of_le hca
  have resInProof_20 : ∀ i, ∀ μ ∈ U, i ≤ m → θ * gam U μ ≤ a i μ := fun i μ hμ hi =>
    (le_add_self.trans (key μ hμ)).trans (hanti μ hi)
  have hPolynomialEqZero_3 : ∀ i, ∀ μ ∈ U, i < m → θ * gam U μ ≤ c i μ := fun i μ hμ hi =>
    (resInProof_20 (i + 1) μ hμ hi).trans ((hac i μ (hUI hμ)).2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine measurableConditionGtSub ha (fun i => measurableGam_6 hU _ _ i)
      (fun i μ => ?_)
    rw [gamIdentity_32, gamIdentity_32]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((add_le_add (hac i μ (hUI hμ)).2 le_rfl).trans (key μ hμ))
      · rw [tsub_zero, tsub_zero]
        exact ha.2.2.1 i μ
    · rw [hgam μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact ha.2.2.1 i μ
  · refine measurableConditionGtSub hc (fun i => measurableGam_6 hU _ _ i)
      (fun i μ => ?_)
    rw [gamIdentity_32, gamIdentity_32]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : m = i + 1 := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((key μ hμ).trans (hac i μ (hUI hμ)).2)
      · rw [tsub_zero, tsub_zero]
        exact hc.2.2.1 i μ
    · rw [hgam μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact hc.2.2.1 i μ
  · intro i μ hIooIdentity
    simp only [Pi.sub_apply]
    rw [gamIdentity_32, gamIdentity_32]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hac i μ hIooIdentity).1 _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right (key μ hμ)
      · rw [tsub_zero, tsub_zero]
        exact (hac i μ hIooIdentity).1
    · rw [hgam μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact (hac i μ hIooIdentity).1
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [gamIdentity_32]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact resInProof_20 i μ hμ (by omega)
      · rw [hgam μ hμ, mul_zero]
        exact zero_le
    · exact zero_le
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [gamIdentity_32]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact hPolynomialEqZero_3 i μ hμ hi
      · rw [hgam μ hμ, mul_zero]
        exact zero_le
    · exact zero_le

theorem measurableSetInProof_4 : MeasurableSet (windowRange p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (filterIndicatorPrime (p := p)).1.1

theorem measurePrimeIdentity_2 (f g : ℝ → ℝ≥0) : weightInner p f g = weightInner p g f := by
  unfold weightInner
  congr 1
  funext μ
  ring

theorem measurePrimeIdentity_9 (f g : ℝ → ℝ≥0) (t : ℝ≥0) : weightInner p f (t • g) = t * weightInner p f g := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem indicatorMeasurableSetIoo_2 {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨hf.indicator measurableSetInProof_4, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ windowRange p
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, hB μ]
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

theorem gam_8 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) : IsBoundedWeight p (gam U) := by
  obtain ⟨hm, hb⟩ := MeasurableSetLeTsubOfAddLeRightTheory.measurableBound hU hUI
  exact ⟨hm, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩

theorem sumMembership_35 {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ≥0} (hf : ∀ i, IsBoundedWeight p (f i)) :
    IsBoundedWeight p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IsBoundedWeight.const (p := p) 0
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (hf j).add ih

theorem measurePrimeIdentity_17 {ι : Type} {δ : ℝ → ℝ≥0} (hδ : IsBoundedWeight p δ) (s : Finset ι) {f : ι → ℝ → ℝ≥0}
    (hf : ∀ i, IsBoundedWeight p (f i)) : weightInner p δ (∑ i ∈ s, f i) = ∑ i ∈ s, weightInner p δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightInner]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, measurePrimeIdentity (hf j) (sumMembership_35 s hf) hδ, ih]

theorem measurableConditionGt_3 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {j : ℕ} (hj : j ≤ n)
    {t : ℝ≥0} (ht : t ≤ 1) : MeasurableCondition n (t • coneInProof_2 j (gam U)) := by
  refine MeasurableSetLeTsubOfAddLeRightTheory.measurableConditionGtGam hU hUI (fun i => if i < j then t else 0) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i hi => ?_)
  · rw [Pi.smul_apply]
    unfold coneInProof_2
    split_ifs <;> simp
  · split_ifs <;> simp [ht]
  · split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · rw [if_neg (by omega)]

theorem rangeIdentity_43 {U : Set ℝ} (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n) (f : ℕ → ℝ → ℝ≥0) (x₁ : ℝ≥0)
    {g : ℕ → ℝ → ℝ≥0} (hg : ∀ i, g i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • gam U) :
    cardEqT p n f g = ∑ i ∈ Finset.range m, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f i)) (gam U) + x₁ * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f m)) (gam U) := by
  unfold cardEqT
  have hP : ∀ i, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f i)) (ZeroFreeHalfPlane.aevalEqRange p (g i)) =
      ((if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) : ℝ) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f i)) (gam U) := by
    intro i
    rw [hg i, MeasurableSetLeTsubOfAddLeRightTheory.foldrEq, MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity hUI, measurePrimeIdentity_9]
  have hsplit : ∀ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f i)) (ZeroFreeHalfPlane.aevalEqRange p (g i)) =
      (if i < m then weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f i)) (gam U) else 0) +
        (if i = m then x₁ * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f i)) (gam U) else 0) := by
    intro i _
    rw [hP i]
    rcases lt_trichotomy i m with h | h | h
    · simp [h, h.ne]
    · subst h; simp
    · simp [not_lt.2 h.le, h.ne']
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) m,
    if_pos (Finset.mem_range.2 hm), ← Finset.sum_filter]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem measurePrimeIdentity_10 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {f f' : ℝ → ℝ≥0}
    (hf' : Measurable f') (hb : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (t : ℝ≥0) (h : f = t • gam U + f') :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (gam U) = weightInner p (ZeroFreeHalfPlane.aevalEqRange p f') (gam U) + t * weightInner p (gam U) (gam U) := by
  have hc : ZeroFreeHalfPlane.aevalEqRange p f = t • gam U + ZeroFreeHalfPlane.aevalEqRange p f' := by
    rw [h]
    funext μ
    by_cases hμ : μ ∈ windowRange p
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    · have hμU : μ ∉ U := fun h' => hμ (hUI h')
      simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, gam, hμU]
  have hγ := gam_8 hU hUI
  have hγ' : IsBoundedWeight p (t • gam U) := ⟨hγ.1.const_smul t, by
    obtain ⟨B, hB⟩ := hγ.2
    refine ⟨t * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) zero_le⟩
  rw [hc, measurePrimeIdentity_2, measurePrimeIdentity hγ' (indicatorMeasurableSetIoo_2 hf' hb) hγ, measurePrimeIdentity_9, measurePrimeIdentity_2 (gam U) (ZeroFreeHalfPlane.aevalEqRange p f')]
  ring

theorem submoduleMatrixSpanRange_5 {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    IsFixedByStabilizer E (spanRange S n a E) := by
  have h := (submoduleMatrixEqSpanRange S ha le_rfl hE).1
  have hr : lowDigits p n ∘ E = E := by
    funext ω
    simp [lowDigits]
  rwa [hr] at h

theorem matrixConditionSubmoduleMatrix_5 {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (v : OnePoint (ZMod p)) : IsPolarToInvariants (labSpanRange S n a c E₁ E₂ v) ∧ IsFixedByStabilizer (pairVariables E₁ E₂) (labSpanRange S n a c E₁ E₂ v) := by
  have hl := (zModInfty (p := p) hE v).1
  refine ⟨AddEquivToEquivTheory.topEqv (spanRange_4 S ha) (spanRange_4 S hc) hl,
    ShareDistSmulTheory.submoduleMatrixGt ((submoduleMatrixSpanRange_5 S ha hl.computableGt).mono ?_) ((submoduleMatrixSpanRange_5 S hc hl.snd).mono ?_)⟩
  · intro ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    cases v with
    | infty => simp [onePointZMod, h.2]
    | coe s => simp [onePointZMod, h.1, h.2]
  · intro ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    cases v with
    | infty => simp [onePointZMod_2, h.1]
    | coe s => simp [onePointZMod_2, h.2]

theorem labComputableGtEq_2 {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (t : ℝ≥0)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    labSpanRange S n (t • a) (t • c) E₁ E₂ v = t • labSpanRange S n a c E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := zModInfty (p := p) hE v
  unfold labSpanRange lab
  rw [matrixMatrixMembershipMem S ha t hL.computableGt, matrixMatrixMembershipMem S hc t hL.snd, RadialMetricAction.boxIdentity]

end ZeroFreeHalfPlane.IndicatorOfNotMemIntegralConstMulTheory
