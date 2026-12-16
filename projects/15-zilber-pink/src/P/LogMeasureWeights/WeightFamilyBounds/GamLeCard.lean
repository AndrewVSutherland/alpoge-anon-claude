module
public import P.ResidueConePoints.ProfileLinks.PowLeRange
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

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

theorem oneStrictBound (hW : IooCondition) {μ : ℝ} (h : μ ∈ windowRange p) : 1 < μ ∧ μ < p := by
  rw [hW.1 p] at h
  exact h

theorem gamLeP (hW : IooCondition) {U : Set ℝ} (hUI : U ⊆ windowRange p) (μ : ℝ) : gam U μ ≤ (p : ℝ≥0) := by
  unfold gam
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    have := (oneStrictBound hW (hUI hμ)).2
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [(oneStrictBound hW (hUI hμ)).1])]
    exact_mod_cast this.le
  · rw [Set.indicator_of_notMem hμ]
    exact zero_le

theorem measurableGam_2 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (gam U) :=
  measurable_real_toNNReal.indicator hU

private theorem measurableCondition_45 {n j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    MeasurableCondition n (coneInProof_2 j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold coneInProof_2; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold coneInProof_2; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold coneInProof_2; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold coneInProof_2; funext μ; simp [show ¬ m < j by omega]

theorem measurableConditionGam_4 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {n m : ℕ}
    (hm : m < n) (ε : ℝ≥0) (hε : ε ≤ 1) : MeasurableCondition n (gam_5 U m ε) ∧ MeasurableCondition n (gam_4 U m ε) := by
  have hg := measurableGam_2 hU
  have hb := gamLeP hW hUI
  constructor
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold gam_5; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold gam_5; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le tsub_le_self).trans (hb μ)
      · exact zero_le
    · unfold gam_5; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
        exact mul_le_of_le_one_left zero_le tsub_le_self
    · unfold gam_5; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold gam_4; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold gam_4; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le hε).trans (hb μ)
      · exact zero_le
    · unfold gam_4; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
        exact mul_le_of_le_one_left zero_le hε
    · unfold gam_4; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

theorem unfoldIndicatorOfMemEq {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ windowRange p, γ μ = 0) : ZeroFreeHalfPlane.aevalEqRange p γ = γ := by
  funext μ
  unfold ZeroFreeHalfPlane.aevalEqRange
  by_cases hμ : μ ∈ windowRange p
  · rw [Set.indicator_of_mem hμ]
  · rw [Set.indicator_of_notMem hμ, h μ hμ]

theorem gamEqZero_2 {U : Set ℝ} {μ : ℝ} (h : μ ∉ U) : gam U μ = 0 := by
  unfold gam
  exact Set.indicator_of_notMem h _

theorem measurePrimeIdentity_26 (γ : ℝ → ℝ≥0) (c : ℝ≥0) : weightInner p (c • γ) (c • γ) = (c : ℝ) ^ 2 * weightInner p γ γ := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem measurePrimeEqZero_3 : weightInner p 0 0 = 0 := by
  unfold weightInner
  simp

theorem rangeEqAdd_2 {n m : ℕ} (hm : m < n) (A B : ℝ) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have h1 : ∑ x ∈ Finset.range m, (if x < m then A else if x = m then B else 0) = m * A := by
    rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx)]
    simp
  have h2 : ∑ x ∈ Finset.range r, (if m + 1 + x < m then A else if m + 1 + x = m then B else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, if_neg (lt_irrefl m), if_pos rfl]
  ring

variable {U : Set ℝ} {m : ℕ} {ε : ℝ≥0}

theorem measurePrimeIdentity_43 (hUI : U ⊆ windowRange p) (i : ℕ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (gam_5 U m ε i)) (ZeroFreeHalfPlane.aevalEqRange p (gam_5 U m ε i)) =
      (if i < m then 1 else if i = m then ((1 - ε : ℝ≥0) : ℝ) ^ 2 else 0) * weightInner p (gam U) (gam U) := by
  have hvImpl : ∀ μ ∉ windowRange p, gam_5 U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold gam_5; split_ifs <;> simp [gamEqZero_2 this]
  rw [unfoldIndicatorOfMemEq hvImpl]
  unfold gam_5
  split_ifs
  · ring
  · rw [measurePrimeIdentity_26]
  · rw [measurePrimeEqZero_3]; ring

theorem measurePrimeIdentity_22 (hUI : U ⊆ windowRange p) (i : ℕ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (gam_4 U m ε i)) (ZeroFreeHalfPlane.aevalEqRange p (gam_4 U m ε i)) =
      (if i < m then 1 else if i = m then (ε : ℝ) ^ 2 else 0) * weightInner p (gam U) (gam U) := by
  have hvImpl : ∀ μ ∉ windowRange p, gam_4 U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold gam_4; split_ifs <;> simp [gamEqZero_2 this]
  rw [unfoldIndicatorOfMemEq hvImpl]
  unfold gam_4
  split_ifs
  · ring
  · rw [measurePrimeIdentity_26]
  · rw [measurePrimeEqZero_3]; ring

theorem unfoldLeRflLe (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) : gam_4 U m ε i μ ≤ gam_5 U m ε i μ := by
  unfold gam_4 gam_5
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_left hε _
  · exact le_rfl

variable {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem gamEqMeasurePrime (hW : IooCondition) (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) (hm : m < n)
    (hε : ε ≤ 1 - ε) (hE : IsUniformLocal (pairVariables E₁ E₂)) (k : ℝ≥0) (s : OnePoint (ZMod p)) :
    radius (k • labSpanRange S n (gam_5 U m ε) (gam_4 U m ε) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * ((2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * weightInner p (gam U) (gam U)) := by
  have hSubMemPow : ε ≤ 1 := hε.trans tsub_le_self
  obtain ⟨hb, he⟩ := measurableConditionGam_4 hW hU hUI hm ε hSubMemPow
  have hle : ∀ i, ∀ μ ∈ windowRange p, gam_4 U m ε i μ ≤ gam_5 U m ε i μ := fun i μ _ => unfoldLeRflLe hε i μ
  rw [valuationIdentity_3, mul_pow, ← matrixEqPow, matrixEqAdd_2 S hb hb he he hle hle hE s]
  unfold cardEqT
  simp_rw [measurePrimeIdentity_43 hUI, measurePrimeIdentity_22 hUI]
  rw [← Finset.sum_mul, ← Finset.sum_mul, rangeEqAdd_2 hm, rangeEqAdd_2 hm]
  ring

theorem valueEqZero_172 (N : Finset (OnePoint (ZMod p))) : onePointZMod_7 N (fun _ => 0) = 0 :=
  le_antisymm ((sumBound_6 N _).trans (by simp)) zero_le

theorem gamEqCard_4 (hW : IooCondition) (hUI : U ⊆ windowRange p) (hk : 3 ≤ N.card) (i : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    (1 / 2) * (∑ _v ∈ N, ((coneInProof_2 (m + 1) (gam U) i μ : ℝ) + (coneInProof_2 m (gam U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (toNNRealInProof_5 N ((fun _ => coneInProof_2 (m + 1) (gam U)) - fun _ => coneInProof_2 m (gam U)) i μ : ℝ) ^ 2 =
    (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
      (gam U μ : ℝ) ^ 2 := by
  have hμ1 := (oneStrictBound hW hμ).1
  simp only [Finset.sum_const, nsmul_eq_mul]
  unfold toNNRealInProof_5 coneInProof_2
  simp only [Pi.sub_apply]
  by_cases hU : μ ∈ U
  · have hg : gam U μ = μ.toNNReal := by unfold gam; exact Set.indicator_of_mem hU _
    have hpos : 0 < μ.toNNReal := Real.toNNReal_pos.mpr (by linarith)
    rcases lt_trichotomy i m with h | h |     h
    · rw [if_pos (by omega), if_pos h, if_pos h, tsub_self]
      simp only [zero_div, valueEqZero_172, mul_zero, NNReal.coe_zero]
      push_cast; ring
    · subst h
      rw [if_pos (by omega), if_neg (lt_irrefl i), if_neg (lt_irrefl i), if_pos rfl]
      simp only [Pi.zero_apply, tsub_zero,    NNReal.coe_zero, add_zero]
      rw [hg, div_self hpos.ne']
      have hds := (cardInProof_21 (N :=              N) (ω := 1) (by push_cast; linarith [show (3 : ℝ) ≤ N.card by exact_mod_cast hk]) le_rfl).1
      simp only [onePointZMod_10] at hds
      push_cast at hds ⊢
      rw [hds]
      have : ((μ.toNNReal : ℝ)) = μ := Real.coe_toNNReal _ (by linarith)
      rw [this]
      ring
    · simp only [show ¬ i < m + 1 by omega,   show ¬ i < m by omega, show i ≠ m by omega, if_false]
      simp [valueEqZero_172]
  · have hg : gam U μ = 0 := gamEqZero_2 hU
    split_ifs <;> simp [hg, valueEqZero_172]

private theorem measurableSetInProof_23 (hW : IooCondition) : MeasurableSet (windowRange p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem gamLeCard (hW : IooCondition) (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) s) ^ 2 ≤
      (m * (2 * (N.card : ℝ) ^ 2) + ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2) * weightInner p (gam U) (gam U) := by
  have hb : MeasurableCondition n (coneInProof_2 (m + 1) (gam U)) := measurableCondition_45 hm (measurableGam_2 hU) (gamLeP hW hUI)
  have he : MeasurableCondition n (coneInProof_2 m (gam U)) := measurableCondition_45 hm.le (measurableGam_2 hU) (gamLeP hW hUI)
  have hca : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ windowRange p, coneInProof_2 m (gam U) i μ ≤ coneInProof_2 (m + 1) (gam U) i μ := by
    intro _ i μ _
    unfold coneInProof_2
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have key := powLeRange S (N := N) (a := fun _ => coneInProof_2 (m + 1) (gam U)) (c := fun _ => coneInProof_2 m (gam U))
    (fun _ => hb) (fun _ => he) hca hE (Z := fun _ : MixedSampleSpace => ()) (AbsSubLeExpectEqSumDivCardTheory.indepGt hE.1) (y := fun _ => 0)
    (fun _ _ => fun g _ => valueEqZero_4 g) s
  have hIooIdentity := measurableSetInProof_23 (p := p) hW
  have hint : ∀ i, ∫ μ in windowRange p, ((1 / 2) * (∑ _v ∈ N, ((coneInProof_2 (m + 1) (gam U) i μ : ℝ) + (coneInProof_2 m (gam U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (toNNRealInProof_5 N ((fun _ => coneInProof_2 (m + 1) (gam U)) - fun _ => coneInProof_2 m (gam U)) i μ : ℝ) ^ 2) ∂logMeasure p =
      (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
        weightInner p (gam U) (gam U) := by
    intro i
    rw [setIntegral_congr_fun hIooIdentity fun μ hμ => gamEqCard_4 hW hUI hk i hμ, integral_const_mul]
    congr 1
    unfold weightInner
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun μ hμ => by
      rw [gamEqZero_2 fun h => hμ (hUI h)]; simp]
    congr 1
    funext μ
    ring
  calc radius (fibZMod p N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v) s) ^ 2
      = radius (fibZMod p N (fun v => labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ v ⊞₂
          (fun _ => (0 : W.M.F)) v) s) ^ 2 := by simp only [boxEqTop]
    _ ≤ _ := key
    _ = _ := by
      simp only [OnePointMeasurableRealToNNRealTheory.valueEqZero_38]
      rw [Finset.sum_congr rfl fun i _ => hint i, ← Finset.sum_mul, rangeEqAdd_2 hm]
      unfold radius
      simp

end ZeroFreeHalfPlane.Cone
