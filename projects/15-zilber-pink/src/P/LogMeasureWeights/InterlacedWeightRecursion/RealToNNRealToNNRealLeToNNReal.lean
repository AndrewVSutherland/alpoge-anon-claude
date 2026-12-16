module
public import P.LogMeasureWeights.InterlacedWeightRecursion.LamKPos
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.LogMeasureWeights.InterlacedWeightRecursion.AbsAddLeMeasurableCoeNnrealReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.KPosRealToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules ToNNRealZeroKPosTheory Cone AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
theorem lPos_2 (hw : IooCondition) {μ : ℝ} (hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p) : 0 < μ := by
  rw [hw.1 p] at hμ
  exact one_pos.trans hμ.1

omit [Fact p.Prime] in
theorem natDegreeLtN (hw : IooCondition) {μ : ℝ} (hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p) : μ < p := by
  rw [hw.1 p] at hμ
  exact hμ.2


def MBImpl (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B

omit [Fact p.Prime] in
theorem MBImpl.boundedDegreeRename_2 {γ : ℝ → ℝ≥0} (h : MBImpl γ) : MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p γ μ : ℝ)) :=
  measurableConditionGt_4 h.1 fun μ _ => h.2.choose_spec μ

theorem MBImpl.add {f g : ℝ → ℝ≥0} (hf : MBImpl f) (hg : MBImpl g) : MBImpl (fun μ => f μ + g μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  obtain ⟨hg, C, hC⟩ := hg
  exact ⟨hf.add hg, B + C, fun μ => add_le_add (hB μ) (hC μ)⟩

theorem MBImpl.intermediateFieldGt {f g : ℝ → ℝ≥0} (hf : MBImpl f) (hg : MBImpl g) : MBImpl (fun μ => f μ - g μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨hf.sub hg.1, B, fun μ => tsub_le_self.trans (hB μ)⟩

theorem MBImpl.algebraMapInProof_6 {f : ℝ → ℝ≥0} (hf : MBImpl f) (c : ℝ≥0) : MBImpl (fun μ => c * f μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨measurable_const.mul hf, c * B, fun μ => by have := hB μ; dsimp only; gcongr⟩

theorem MBImpl.of_applyInProof {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : MeasurableCondition m a) (i : ℕ) : MBImpl (a i) :=
  ⟨h.1 i, h.2.1.choose, fun μ => h.2.1.choose_spec i μ⟩

theorem MBImpl.matrixZMod (t : ℝ) : MBImpl (fun μ => (min μ t).toNNReal) :=
  ⟨(measurable_id.min measurable_const).real_toNNReal, t.toNNReal, fun _ =>
    Real.toNNReal_le_toNNReal (min_le_right _ _)⟩

omit [Fact p.Prime] in
theorem measurableConditionGtToNNReal_2 (hw : IooCondition) : MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (fun μ => μ.toNNReal) μ : ℝ)) :=
  measurableConditionGt_4 measurable_id.real_toNNReal (B := (p : ℝ).toNNReal) fun _ hμ =>
    Real.toNNReal_le_toNNReal (natDegreeLtN hw hμ).le

theorem rangeIdentity_57 {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (f i) μ : ℝ)))
    (hg : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (g i) μ : ℝ))) :
    ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f i)) (ZeroFreeHalfPlane.aevalEqRange p (g i)) =
      ∫ μ, ∑ i ∈ Finset.range n, (ZeroFreeHalfPlane.aevalEqRange p (f i) μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (g i) μ ∂ArithmeticProofFramework.ResidueGeometry.logMeasure p :=
  measureIdentity_25 _ fun i _ => (hf i).mul (hg i)

theorem matrixEqRange {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (f i) μ : ℝ))) :
    eNNRealLeMetric p n f = ∫ μ, ∑ i ∈ Finset.range n, (ZeroFreeHalfPlane.aevalEqRange p (f i) μ : ℝ) ∂ArithmeticProofFramework.ResidueGeometry.logMeasure p :=
  measureIdentity_25 _ fun i _ => hf i

theorem finrankZModEqRange {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (f i) μ : ℝ)))
    (hg : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (g i) μ : ℝ))) :
    finrankZMod p n f g = ∫ μ, ∑ i ∈ Finset.range n, ((ZeroFreeHalfPlane.aevalEqRange p (f i) μ : ℝ) - ZeroFreeHalfPlane.aevalEqRange p (g i) μ) ^ 2
      ∂ArithmeticProofFramework.ResidueGeometry.logMeasure p :=
  measureIdentity_25 _ fun i _ => by have := (hf i).intermediateFieldGt (hg i); simpa only [sq] using this.mul this

theorem addLeN_2 (h : LamValuePosKPosLamData t lam e S k i₀ n om) : i₀ ≤ n := by
  have h1 := h.hNBound
  have h2 : 0 < 1 / (2 * e) := by have := h.valuePos; positivity
  exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)


theorem lamStrictBound (h : LamValuePosKPosLamData t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.valuePos_5
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.univIdentity]
  positivity

theorem coeffGtEqMin (h : LamValuePosKPosLamData t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    t * ToNNRealZeroKPosTheory.coeffGt t μ = min μ t := by
  have ht := h.valuePos_5
  unfold ToNNRealZeroKPosTheory.coeffGt minMax
  rw [max_eq_left hμ.le]
  rcases le_total μ t with hle | hle
  · rw [min_eq_right ((div_le_one ht).2 hle), min_eq_left hle, mul_div_cancel₀ _ ht.ne']
  · rw [min_eq_left ((one_le_div ht).2 hle), min_eq_right hle, mul_one]

theorem lamIdentity_23 (h : LamValuePosKPosLamData t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    lam * ToNNRealZeroKPosTheory.primrecGtUnpair_2 lam μ = μ := by
  unfold ToNNRealZeroKPosTheory.primrecGtUnpair_2 maxLam
  rw [max_eq_left hμ.le, mul_div_cancel₀ _ (lamStrictBound h).ne']


omit [Fact p.Prime] in
theorem measurableConditionGtRange {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (f i) μ : ℝ)))
    (hg : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (g i) μ : ℝ))) :
    MeasurableCondition_2 (fun μ => ∑ i ∈ Finset.range n, (ZeroFreeHalfPlane.aevalEqRange p (f i) μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (g i) μ) :=
  MeasurableCondition_2.mprInProof _ fun i _ => (hf i).mul (hg i)

omit [Fact p.Prime] in
theorem measurableConditionGtRange_2 {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, MeasurableCondition_2 (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (f i) μ : ℝ))) :
    MeasurableCondition_2 (fun μ => ∑ i ∈ Finset.range n, (ZeroFreeHalfPlane.aevalEqRange p (f i) μ : ℝ)) :=
  MeasurableCondition_2.mprInProof _ fun i _ => hf i

end ZeroFreeHalfPlane.KPosRealToNNRealTheory
