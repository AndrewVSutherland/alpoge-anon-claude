module
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DiracOneAddOneEqTwo

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory

def UnivFilterCondition (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem UnivFilterCondition.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : UnivFilterCondition ν g m) (le : g' ≤ g) : UnivFilterCondition ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith : a + g' ≤ a + g))).trans (h a)

theorem icoIdentity_7 (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν ?_
  ext y
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem UnivFilterCondition.icoIdentityLintegralMono {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : UnivFilterCondition ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : UnivFilterCondition (μ ∗ ν) g m := fun a => by
  rw [icoIdentity_7]
  exact (lintegral_mono fun x => h _).trans (by simp)

theorem UnivFilterCondition.measureInProof_19 {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : UnivFilterCondition ν (2 * c) m) :
    UnivFilterCondition (ν ∗ measureInProof_8 (c * (1 / 2))) c (m / 2) := fun a => by
  rw [Measure.conv_comm, icoIdentity_7, measureInProof_8, lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac, lintegral_dirac]
  have e1 : a - -(c * (1 / 2)) = a - c * (1 / 2) + c := by ring
  have e2 : a - c * (1 / 2) + c + c = a - c * (1 / 2) + 2 * c := by ring
  have hb := h (a - c * (1 / 2))
  rw [← e2, ← Ico_union_Ico_eq_Ico (show a - c * (1 / 2) ≤ a - c * (1 / 2) + c by linarith)
      (show a - c * (1 / 2) + c ≤ a - c * (1 / 2) + c + c by linarith),
    measure_union Ico_disjoint_Ico_same measurableSet_Ico] at hb
  rw [e1]
  refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right hb 2)
  simp only [smul_eq_mul, one_div, ENNReal.div_eq_inv_mul]

def measureInProof_15 (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => measureInProof_15 c n ∗ measureInProof_8 (c n * (1 / 2))

instance instIsProbabilityMeasureMeasure (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (measureInProof_15 c n)
  | 0 => by rw [measureInProof_15]; infer_instance
  | n + 1 => by have := instIsProbabilityMeasureMeasure c n; rw [measureInProof_15]; infer_instance

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (sFiniteInProof : ∀ n, 2 * c (n + 1) ≤ c n)
include pos sFiniteInProof

theorem measureInProof_21 (n : ℕ) : UnivFilterCondition (measureInProof_15 c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => intro a; rw [pow_zero]; exact prob_le_one
  | succ n ih =>
    rw [pow_succ, ← div_eq_mul_inv]
    exact (ih.measureInProof_19 (pos n)).mono (sFiniteInProof n)

theorem measureInProof_13 {n m : ℕ} (h : n ≤ m) : UnivFilterCondition (measureInProof_15 c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact measureInProof_21 pos sFiniteInProof n
  | succ m _ ih =>
    show UnivFilterCondition (measureInProof_15 c m ∗ measureInProof_8 (c m * (1 / 2))) _ _
    rw [Measure.conv_comm]
    exact ih.icoIdentityLintegralMono _
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
