module
public import P.LogMeasureWeights.WeightFamilyBounds.GamLeCard
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime]

def MeasurableCondition_3 (p : ℕ) (γ : ℝ → ℝ≥0) : Prop :=
  Measurable γ ∧ (∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) ∧ ∀ μ ∉ windowRange p, γ μ = 0

theorem MeasurableCondition_3.add {γ γ' : ℝ → ℝ≥0} (h : MeasurableCondition_3 p γ) (h' : MeasurableCondition_3 p γ') : MeasurableCondition_3 p (γ + γ') := by
  obtain ⟨hm, ⟨B, hB⟩, hvImpl⟩ := h
  obtain ⟨hm', ⟨B', hB'⟩, hv'⟩ := h'
  refine ⟨hm.add hm', ⟨B + B', fun μ => add_le_add (hB μ) (hB' μ)⟩, fun μ hμ => ?_⟩
  simp [hvImpl μ hμ, hv' μ hμ]

theorem MeasurableCondition_3.mprInProof {ι : Type} {t : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ t, MeasurableCondition_3 p (γ i)) :
    MeasurableCondition_3 p (∑ i ∈ t, γ i) := by
  classical
  revert h
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · refine ⟨?_, ⟨0, fun μ => ?_⟩, fun μ _ => ?_⟩
    · simp only [Finset.sum_empty]
      exact measurable_const
    · simp
    · simp
  · rw [Finset.sum_insert ha]
    exact MeasurableCondition_3.add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem MeasurableCondition_3.intermediateFieldGt {γ γ' : ℝ → ℝ≥0} (h : MeasurableCondition_3 p γ) (h' : Measurable γ') : MeasurableCondition_3 p (γ - γ') := by
  obtain ⟨hm, ⟨B, hB⟩, hvImpl⟩ := h
  refine ⟨hm.sub h', ⟨B, fun μ => (tsub_le_self).trans (hB μ)⟩, fun μ hμ => ?_⟩
  simp [hvImpl μ hμ]

theorem measurableConditionGam_3 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) :
    MeasurableCondition_3 p (gam U) := by
  exact ⟨measurableGam_2 hU, ⟨p, gamLeP hW hUI⟩, fun μ hμ => gamEqZero_2 fun h => hμ (hUI h)⟩

theorem measurableConditionToNNReal_5 {η l : ℝ} (hIcoInclusion : window η l ⊆ windowRange p) : MeasurableCondition_3 p ((lo η l).toNNReal • windowIndicator η l) := by
  have hA := filterIndicatorBase hIcoInclusion
  have h1 : ∀ μ, windowIndicator η l μ ≤ 1 := fun μ => by
    unfold windowIndicator
    by_cases hμ : μ ∈ window η l
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  refine ⟨hA.1.1.const_smul _, ⟨(lo η l).toNNReal, fun μ => ?_⟩, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_right zero_le (h1 μ)
  · simp [hA.2 μ hμ]

variable {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {m : ℕ}

private def subInProof_40 (m : ℕ) (d : ℝ≥0) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then γ else if i = m then d • γ else 0

private theorem measurableCondition_53 {γ : ℝ → ℝ≥0} (hγ : MeasurableCondition_3 p γ) {n m : ℕ} (hm : m < n) {d : ℝ≥0} (hd : d ≤ 1) :
    MeasurableCondition n (subInProof_40 m d γ) := by
  obtain ⟨hg, ⟨B, hB⟩, -⟩ := hγ
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold subInProof_40; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold subInProof_40; split_ifs
    · exact hB μ
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le hd).trans (hB μ)
    · exact zero_le
  · unfold subInProof_40; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | omega | exact le_rfl | exact zero_le | exact mul_le_of_le_one_left zero_le hd
  · unfold subInProof_40; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

private theorem addIdentity_609 (m : ℕ) (d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    subInProof_40 m d (γ + γ') = subInProof_40 m d γ + subInProof_40 m d γ' := by
  funext i
  simp only [Pi.add_apply]
  unfold subInProof_40
  split_ifs <;> simp [smul_add]

private theorem valueEqZero_481 (m : ℕ) (d : ℝ≥0) : subInProof_40 m d 0 = 0 := by
  funext i
  unfold subInProof_40
  split_ifs <;> simp

private theorem unfoldLeRflLe_5 {m : ℕ} {γ : ℝ → ℝ≥0} {d d' : ℝ≥0} (h : d ≤ d') (i : ℕ) (μ : ℝ) :
    subInProof_40 m d γ i μ ≤ subInProof_40 m d' γ i μ := by
  unfold subInProof_40
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

private theorem addIdentity_519 {m : ℕ} {γ : ℝ → ℝ≥0} {c d : ℝ≥0} (hcd : c + d = 1) :
    c • coneInProof_2 m γ + d • coneInProof_2 (m + 1) γ = subInProof_40 m d γ := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply]
  unfold coneInProof_2 subInProof_40
  split_ifs <;> first | omega | rw [← add_smul, hcd, one_smul] | simp

private theorem addIdentity_480 (m : ℕ) (γ : ℝ → ℝ≥0) : coneInProof_2 (m + 1) γ = subInProof_40 m 1 γ := by
  funext i
  unfold coneInProof_2 subInProof_40
  split_ifs <;> first | omega | simp

private theorem unfoldEqInProof_15 (m : ℕ) (γ : ℝ → ℝ≥0) : coneInProof_2 m γ = subInProof_40 m 0 γ := by
  funext i
  unfold coneInProof_2 subInProof_40
  split_ifs <;> first | omega | simp

private theorem measurePrimeIdentity_35 (c d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    weightInner p (c • γ) (d • γ') = (c : ℝ) * d * weightInner p γ γ' := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem powIdentity_375 (c : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    hasSumGtSum p (c • γ) (c • γ') = (c : ℝ) ^ 2 * hasSumGtSum p γ γ' := by
  unfold hasSumGtSum
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem valueEqZero_471 : hasSumGtSum p 0 0 = 0 := by
  unfold hasSumGtSum
  simp

private theorem measurePrimeNonneg_2 (γ γ' : ℝ → ℝ≥0) : 0 ≤ weightInner p γ γ' :=
  integral_nonneg fun μ => by positivity

private theorem valueEqZero_599 {m : ℕ} {d : ℝ≥0} {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ windowRange p, γ μ = 0) (i : ℕ) :
    ∀ μ ∉ windowRange p, subInProof_40 m d γ i μ = 0 := fun μ hμ => by
  unfold subInProof_40
  split_ifs <;> simp [h μ hμ]

private theorem measurePrimeIdentity_41 {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : MeasurableCondition_3 p γ) (hγ' : MeasurableCondition_3 p γ') (hm : m < n)
    (d d' : ℝ≥0) : cardEqT p n (subInProof_40 m d γ) (subInProof_40 m d' γ') = ((m : ℝ) + (d : ℝ) * d') * weightInner p γ γ' := by
  unfold cardEqT
  have hi : ∀ i, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subInProof_40 m d γ i)) (ZeroFreeHalfPlane.aevalEqRange p (subInProof_40 m d' γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) * d' else 0) * weightInner p γ γ' := fun i => by
    rw [unfoldIndicatorOfMemEq (valueEqZero_599 hγ.2.2 i), unfoldIndicatorOfMemEq (valueEqZero_599 hγ'.2.2 i)]
    unfold subInProof_40
    split_ifs
    · ring
    · rw [measurePrimeIdentity_35]
    · rw [measurePrimeEqZero_3]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, rangeEqAdd_2 hm]
  ring

private theorem finrankZModEqPow {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : MeasurableCondition_3 p γ) (hγ' : MeasurableCondition_3 p γ') (hm : m < n)
    (d : ℝ≥0) : finrankZMod p n (subInProof_40 m d γ) (subInProof_40 m d γ') = ((m : ℝ) + (d : ℝ) ^ 2) * hasSumGtSum p γ γ' := by
  unfold finrankZMod
  have hi : ∀ i, hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (subInProof_40 m d γ i)) (ZeroFreeHalfPlane.aevalEqRange p (subInProof_40 m d γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) ^ 2 else 0) * hasSumGtSum p γ γ' := fun i => by
    rw [unfoldIndicatorOfMemEq (valueEqZero_599 hγ.2.2 i), unfoldIndicatorOfMemEq (valueEqZero_599 hγ'.2.2 i)]
    unfold subInProof_40
    split_ifs
    · ring
    · rw [powIdentity_375]
    · rw [valueEqZero_471]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, rangeEqAdd_2 hm]
  ring

def coneInProof_17 (S : PrimePowerFiltrationSystem D) (n m : ℕ) (γ : ℝ → ℝ≥0) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) : W.M.F :=
  labSpanRange S n (coneInProof_2 (m + 1) γ) (coneInProof_2 m γ) E₁ E₂ v

def coneInProof_18 (S : PrimePowerFiltrationSystem D) (n m : ℕ) (ε : ℝ≥0) (γ : ℝ → ℝ≥0) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  labSpanRange S n (ε • coneInProof_2 m γ + (1 - ε) • coneInProof_2 (m + 1) γ) ((1 - ε) • coneInProof_2 m γ + ε • coneInProof_2 (m + 1) γ) E₁ E₂ v

private theorem unfoldAddIdentityEq (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    coneInProof_17 S n m γ E₁ E₂ v = labSpanRange S n (subInProof_40 m 1 γ) (subInProof_40 m 0 γ) E₁ E₂ v := by
  unfold coneInProof_17
  rw [addIdentity_480, unfoldEqInProof_15]

private theorem subIdentity_141 {ε : ℝ≥0} (hε : ε ≤ 1) (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    coneInProof_18 S n m ε γ E₁ E₂ v = labSpanRange S n (subInProof_40 m (1 - ε) γ) (subInProof_40 m ε γ) E₁ E₂ v := by
  unfold coneInProof_18
  rw [addIdentity_519 (add_tsub_cancel_of_le hε), addIdentity_519 (tsub_add_cancel_of_le hε)]

private theorem valueEqZero_230 (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) : labSpanRange S n 0 0 E₁ E₂ v = 0 := by
  obtain ⟨hL, -, -⟩ := zModInfty (p := p) hE v
  unfold labSpanRange lab
  rw [valueEqZero_37 S hL.computableGt, valueEqZero_37 S hL.snd, boxEqTop]

theorem gamIdentity_15 (U : Set ℝ) {ε : ℝ≥0} (hε : ε ≤ 1) (v : OnePoint (ZMod p)) :
    labSpanRange S n (gam_5 U m ε) (gam_4 U m ε) E₁ E₂ v = coneInProof_18 S n m ε (gam U) E₁ E₂ v := by
  rw [subIdentity_141 S hε]
  rfl

theorem addIdentity_264 {γ γ' : ℝ → ℝ≥0} (hγ : MeasurableCondition_3 p γ) (hγ' : MeasurableCondition_3 p γ') (hm : m < n)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    coneInProof_17 S n m (γ + γ') E₁ E₂ v = coneInProof_17 S n m γ E₁ E₂ v ⊞₂ coneInProof_17 S n m γ' E₁ E₂ v := by
  rw [unfoldAddIdentityEq, unfoldAddIdentityEq, unfoldAddIdentityEq, addIdentity_609, addIdentity_609]
  exact addIdentity_69 S (measurableCondition_53 hγ hm le_rfl) (measurableCondition_53 hγ' hm le_rfl) (measurableCondition_53 hγ hm zero_le)
    (measurableCondition_53 hγ' hm zero_le) hE v

theorem addIdentity_476 {γ γ' : ℝ → ℝ≥0} (hγ : MeasurableCondition_3 p γ) (hγ' : MeasurableCondition_3 p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    coneInProof_18 S n m ε (γ + γ') E₁ E₂ v = coneInProof_18 S n m ε γ E₁ E₂ v ⊞₂ coneInProof_18 S n m ε γ' E₁ E₂ v := by
  rw [subIdentity_141 S hε, subIdentity_141 S hε, subIdentity_141 S hε, addIdentity_609, addIdentity_609]
  exact addIdentity_69 S (measurableCondition_53 hγ hm tsub_le_self) (measurableCondition_53 hγ' hm tsub_le_self) (measurableCondition_53 hγ hm hε)
    (measurableCondition_53 hγ' hm hε) hE v

theorem matrixEqMeasurePrime {γ γ' : ℝ → ℝ≥0} (hγ : MeasurableCondition_3 p γ) (hγ' : MeasurableCondition_3 p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1 - ε) (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    conePairing (coneInProof_18 S n m ε γ E₁ E₂ v) (coneInProof_18 S n m ε γ' E₁ E₂ v) =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * weightInner p γ γ' := by
  have hSubMemPow : ε ≤ 1 := hε.trans tsub_le_self
  rw [subIdentity_141 S hSubMemPow, subIdentity_141 S hSubMemPow,
    matrixEqAdd_2 S (measurableCondition_53 hγ hm tsub_le_self) (measurableCondition_53 hγ' hm tsub_le_self) (measurableCondition_53 hγ hm hSubMemPow)
      (measurableCondition_53 hγ' hm hSubMemPow) (fun i μ _ => unfoldLeRflLe_5 hε i μ) (fun i μ _ => unfoldLeRflLe_5 hε i μ) hE v,
    measurePrimeIdentity_41 hγ hγ' hm, measurePrimeIdentity_41 hγ hγ' hm]
  ring

theorem distEqPow_4 {γ γ' : ℝ → ℝ≥0} (hγ : MeasurableCondition_3 p γ) (hγ' : MeasurableCondition_3 p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (coneInProof_18 S n m ε γ E₁ E₂ v) (coneInProof_18 S n m ε γ' E₁ E₂ v) ^ 2 =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * hasSumGtSum p γ γ' := by
  rw [subIdentity_141 S hε, subIdentity_141 S hε,
    MvPolynomialPolynomialConstBallData.distEqFinrankZMod_2 S (measurableCondition_53 hγ hm tsub_le_self) (measurableCondition_53 hγ hm hε)
      (measurableCondition_53 hγ' hm tsub_le_self) (measurableCondition_53 hγ' hm hε) hE v,
    finrankZModEqPow hγ hγ' hm, finrankZModEqPow hγ hγ' hm]
  ring

theorem distEqAdd_3 {γ γ' : ℝ → ℝ≥0} (hγ : MeasurableCondition_3 p γ) (hγ' : MeasurableCondition_3 p γ') (hm : m < n)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (coneInProof_17 S n m γ E₁ E₂ v) (coneInProof_17 S n m γ' E₁ E₂ v) ^ 2 = (2 * m + 1) * hasSumGtSum p γ γ' := by
  rw [unfoldAddIdentityEq, unfoldAddIdentityEq,
    MvPolynomialPolynomialConstBallData.distEqFinrankZMod_2 S (measurableCondition_53 hγ hm le_rfl) (measurableCondition_53 hγ hm zero_le)
      (measurableCondition_53 hγ' hm le_rfl) (measurableCondition_53 hγ' hm zero_le) hE v,
    finrankZModEqPow hγ hγ' hm, finrankZModEqPow hγ hγ' hm]
  push_cast
  ring

theorem matrixBound_78 {ι : Type} (t : Finset ι) {γ : ι → ℝ → ℝ≥0} (hγ : ∀ i ∈ t, MeasurableCondition_3 p (γ i))
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) (hE : IsUniformLocal (pairVariables E₁ E₂)) (u : W.M.F) (v : OnePoint (ZMod p)) :
    ∑ i ∈ t, conePairing u (coneInProof_18 S n m ε (γ i) E₁ E₂ v) ≤ conePairing u (coneInProof_18 S n m ε (∑ i ∈ t, γ i) E₁ E₂ v) := by
  classical
  revert hγ
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · rw [Finset.sum_empty, Finset.sum_empty, subIdentity_141 S hε, valueEqZero_481, valueEqZero_481, valueEqZero_230 S hE v,
      matrixEqZero]
  · have hs : ∀ i ∈ s, MeasurableCondition_3 p (γ i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      addIdentity_476 S (h a (Finset.mem_insert_self a s)) (MeasurableCondition_3.mprInProof hs) hm hε hE v]
    linarith [ih hs, matrixBound u (coneInProof_18 S n m ε (γ a) E₁ E₂ v) (coneInProof_18 S n m ε (∑ i ∈ s, γ i) E₁ E₂ v)]

theorem matrixNonneg_20 {γ γ' : ℝ → ℝ≥0} (hγ : MeasurableCondition_3 p γ) (hγ' : MeasurableCondition_3 p γ') (hm : m < n)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (w v : OnePoint (ZMod p)) :
    0 ≤ conePairing (coneInProof_17 S n m γ E₁ E₂ w) (coneInProof_17 S n m γ' E₁ E₂ v) := by
  rw [unfoldAddIdentityEq, unfoldAddIdentityEq]
  have h10Impl : ∀ i, ∀ μ ∈ windowRange p, subInProof_40 m 0 γ i μ ≤ subInProof_40 m 1 γ i μ := fun i μ _ => unfoldLeRflLe_5 zero_le i μ
  have hZeroLeIdentity_2 : ∀ i, ∀ μ ∈ windowRange p, subInProof_40 m 0 γ' i μ ≤ subInProof_40 m 1 γ' i μ := fun i μ _ => unfoldLeRflLe_5 zero_le i μ
  by_cases hwv : w = v
  · subst hwv
    rw [matrixEqAdd_2 S (measurableCondition_53 hγ hm le_rfl) (measurableCondition_53 hγ' hm le_rfl) (measurableCondition_53 hγ hm zero_le)
      (measurableCondition_53 hγ' hm zero_le) h10Impl hZeroLeIdentity_2 hE w, measurePrimeIdentity_41 hγ hγ' hm, measurePrimeIdentity_41 hγ hγ' hm]
    have := measurePrimeNonneg_2 (p := p) γ γ'
    positivity
  · rw [matrixEqAdd_4 S (measurableCondition_53 hγ hm le_rfl) (measurableCondition_53 hγ' hm le_rfl) (measurableCondition_53 hγ hm zero_le)
      (measurableCondition_53 hγ' hm zero_le) h10Impl hZeroLeIdentity_2 hE hwv, measurePrimeIdentity_41 hγ hγ' hm, measurePrimeIdentity_41 hγ hγ' hm]
    have := measurePrimeNonneg_2 (p := p) γ γ'
    positivity

end ZeroFreeHalfPlane.Cone
