module
public import P.PrimeDigitModels.GoodRuleTowers.SpanHj
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.Count
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExpAddCircle

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixIdentity_3)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3
open _root_.ArithmeticProofFramework
open _root_.ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry hiding matrixIdentity_3
open _root_.ArithmeticProofFramework.ResidueGeometry hiding matrixIdentity_3
open Ultralimits.BoundedDegreeCondition

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance instIsFiniteMeasureMeasure : IsFiniteMeasure (logMeasure p) := by
  refine isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  exact setLIntegral_mono' measurableSet_Ico fun μ hμ =>
    ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)

theorem measureEqZero : logMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ico)

theorem sNotMem {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂logMeasure p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (hs.ae_notMem _))

theorem iooIooSubsetIooIffLt (hη : 0 < η) (hl : 0 < l) : lo η l < hiEnd η l := by
  unfold lo hiEnd; nlinarith

theorem iooSubsetIooIffLe (hη : 0 < η) (hl : 0 < l) (h : window η l ⊆ Set.Ioo 1 (p : ℝ)) :
    1 ≤ lo η l ∧ hiEnd η l ≤ p :=
  (Set.Ioo_subset_Ioo_iff (iooIooSubsetIooIffLt hη hl)).1 h

theorem existsCongr_2 (hp : 7 ≤ p) (hη : 0 < η) (existsCongr : η < 1 / 4) (_hl : 0 < l)
    (h : 1 ≤ lo η l ∧ hiEnd η l ≤ p) : IsAdmissibleWindow p η l where
  seven_le := hp
  eta_pos := hη
  eta_lt := existsCongr
  one_le_lo := h.1
  hip := h.2

theorem sumIdentity_52 {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l')
    (c : ℝ → ℝ≥0) (hl : l ∈ Λ) (hμ : μ ∈ window η l) : (∑ l ∈ Λ, c l • windowIndicator η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl]
  · simp [windowIndicator, hμ]
  intro l' hl' ne
  have out : μ ∉ window η l' := fun h => by
    rcases ne.lt_or_gt with lt | lt
    · linarith [hd l' hl' l hl lt, hμ.1, h.2]
    · linarith [hd l hl l' hl' lt, hμ.2, h.1]
  simp [windowIndicator, out]

theorem sumEqZero {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ window η l) :
    (∑ l ∈ Λ, c l • windowIndicator η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [windowIndicator, hμ l hl]

def ackBound (p : ℕ) (η : ℝ) : ℕ := ⌈p / (matrixIdentity_3 η - 1)⌉₊
open Classical in
def framePre (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (ackBound p η)).image (valuationLtOne_4 1 η 1)).filter fun l => window η l ⊆ U
def polynomialIdentity_2 (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 :=
  ∑ l ∈ framePre p U η, g (lo η l) • windowIndicator η l

open Classical in
theorem uInclusion (hl : l ∈ framePre p U η) : window η l ⊆ U := (Finset.mem_filter.1 hl).2

open Classical in
theorem aevalEqMvPolynomial (hl : l ∈ framePre p U η) : ∃ k, valuationLtOne_4 1 η 1 k = l := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, hk⟩

theorem polynomialIdentityEqZero_2 (hμ : μ ∉ U) : polynomialIdentity_2 p U η g μ = 0 :=
  sumEqZero (fun l => g (lo η l)) fun _ hl h => hμ (uInclusion hl h)

section StepLogCondition
variable (hη : 0 < η) (existsCongr : η < 1 / 4)
include hη existsCongr

theorem lPos_2 (hl : l ∈ framePre p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := aevalEqMvPolynomial hl
  have := pow_pos (zero_lt_one.trans (oneLtMatrixIdentity hη existsCongr).1) k
  exact div_pos (by linarith) (by linarith)

theorem framePre_3 : ∀ l ∈ framePre p U η, ∀ l' ∈ framePre p U η, l < l' → hiEnd η l ≤ lo η l' := by
  intro l hl l' hl' lt
  obtain ⟨k, rfl⟩ := aevalEqMvPolynomial hl
  obtain ⟨k', rfl⟩ := aevalEqMvPolynomial hl'
  rw [matrixIdentityIdentity_2, matrixIdentityIdentity existsCongr]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (oneLtMatrixIdentity hη existsCongr).1.le ?_) (by norm_num)
  exact (strictMonoInProof (θ := 1) (by norm_num) hη existsCongr one_pos).lt_iff_lt.1 lt

theorem framePre_4 (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 1 (p : ℝ)) :
    IsDenseHjTheory.ParDisjointSpanSpanData p η (framePre p U η) :=
  ⟨fun _ hl => existsCongr_2 hp hη existsCongr (lPos_2 hη existsCongr hl)
    (iooSubsetIooIffLe hη (lPos_2 hη existsCongr hl) ((uInclusion hl).trans hU)), framePre_3 hη existsCongr⟩

theorem matrixIdentityBound_3 : (p : ℝ) ≤ matrixIdentity_3 η ^ ackBound p η := by
  have r := (oneLtMatrixIdentity hη existsCongr).1
  have hn := (div_le_iff₀ (sub_pos.2 r)).1 (Nat.le_ceil ((p : ℝ) / (matrixIdentity_3 η - 1)))
  have hb := one_add_mul_le_pow (a := matrixIdentity_3 η - 1) (by linarith) (ackBound p η)
  rw [add_sub_cancel] at hb
  unfold ackBound at hb ⊢
  linarith

theorem distIdentity_80 (hμ : μ ∈ Set.Ioo 1 (p : ℝ)) (off : ∀ k : ℕ, μ ≠ matrixIdentity_3 η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ polynomialIdentity_2 p U η g μ = g x := by
  obtain ⟨r1, r2, -⟩ := oneLtMatrixIdentity hη existsCongr
  obtain ⟨k, hk1Impl, hk2Impl⟩ := exists_nat_pow_near (x := μ) hμ.1.le r1
  have below : matrixIdentity_3 η ^ k < μ := lt_of_le_of_ne hk1Impl (off k).symm
  have len : 1 * 1 * matrixIdentity_3 η ^ (k + 1) - 1 * 1 * matrixIdentity_3 η ^ k ≤ η * μ := by
    rw [pow_succ]; nlinarith [pow_pos (zero_lt_one.trans r1) k]
  have mem : μ ∈ window η (valuationLtOne_4 1 η 1 k) := by
    rw [window, matrixIdentityIdentity existsCongr, matrixIdentityIdentity_2]; exact ⟨by linarith, by linarith⟩
  have sub : window η (valuationLtOne_4 1 η 1 k) ⊆ U := fun x hx => by
    rw [window, matrixIdentityIdentity existsCongr, matrixIdentityIdentity_2] at hx
    refine ball (Metric.mem_closedBall.2 ?_)
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have topEquivFin : k < ackBound p η := by
    by_contra h
    linarith [pow_le_pow_right₀ r1.le (not_lt.1 h), matrixIdentityBound_3 hη existsCongr (p := p), hμ.2,
      (p.cast_nonneg : (0 : ℝ) ≤ p)]
  refine ⟨lo η (valuationLtOne_4 1 η 1 k), ?_,
    sumIdentity_52 (framePre_3 hη existsCongr) (fun l => g (lo η l)) ?_ mem⟩
  · rw [matrixIdentityIdentity existsCongr, Real.dist_eq, abs_le]; constructor <;> linarith
  · classical exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_range.2 topEquivFin, rfl⟩, sub⟩

theorem coeffLeCard (hU : U ⊆ Set.Ioo 1 (p : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C)
    (μ : ℝ) : polynomialIdentity_2 p U η g μ ≤ C := by
  by_cases h : ∃ l ∈ framePre p U η, μ ∈ window η l
  · obtain ⟨l, hl, hμ⟩ := h
    have e := iooSubsetIooIffLe hη (lPos_2 hη existsCongr hl) ((uInclusion hl).trans hU)
    have varLocalHeight := iooIooSubsetIooIffLt hη (lPos_2 hη existsCongr hl)
    exact (show polynomialIdentity_2 p U η g μ = g (lo η l) from
      sumIdentity_52 (framePre_3 hη existsCongr) _ hl hμ).trans_le (hC _ ⟨by linarith, by linarith⟩)
  · simp only [not_exists, not_and] at h
    exact (show polynomialIdentity_2 p U η g μ = 0 from sumEqZero _ h).trans_le zero_le

end StepLogCondition

def cellInProof (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem valuePos_69 (n : ℕ) : 0 < cellInProof n := by unfold cellInProof; positivity

theorem divLeOneOfLeTendstoLt (n : ℕ) : cellInProof n < 1 / 4 := by
  have : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  unfold cellInProof; linarith

theorem tendstoAtTop_9 : Tendsto cellInProof atTop (𝓝 0) := by
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / 5) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (5 : ℝ)

theorem tendstoGtLog_2 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ matrixIdentity_3 (cellInProof n) ^ k) :
    Tendsto (fun n => polynomialIdentity_2 p U (cellInProof n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμU : μ ∈ U
  swap
  · simp only [Set.indicator_of_notMem hμU, polynomialIdentityEqZero_2 hμU]; exact tendsto_const_nhds
  rw [Set.indicator_of_mem hμU, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU μ hμU
  obtain ⟨δ, hδ, hMulBound_32⟩ := Metric.continuous_iff.1 hg μ ε hε
  have small : Tendsto (fun n => cellInProof n * μ) atTop (𝓝 0) := by
    simpa using tendstoAtTop_9.mul_const μ
  filter_upwards [small.eventually (gt_mem_nhds (lt_min hδ hr))] with n hn
  obtain ⟨x, hx, he⟩ := distIdentity_80 (g := g) (valuePos_69 n) (divLeOneOfLeTendstoLt n) (hU' hμU) (off n)
    ((Metric.closedBall_subset_ball (hn.trans_le (min_le_right _ _))).trans hball)
  rw [he]; exact hMulBound_32 x (hx.trans_lt (hn.trans_le (min_le_left _ _)))

variable [Fact p.Prime]
theorem polynomialIdentity_40 : IsBoundedWeight p (polynomialIdentity_2 p U η g) :=
  Finset.sum_induction _ (IsBoundedWeight p) (fun _ _ h h' => h.add h') (IsBoundedWeight.const 0)
    fun l _ => (indicatorBase_2 η l).smul _

theorem tendstoGtLam_8 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ)) (hg : Continuous g)
    (hg' : IsBoundedWeight p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - polynomialIdentity_2 p U (cellInProof n) g μ : ℝ) ^ 2 ∂logMeasure p)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have ha : ∀ μ, U.indicator g μ ≤ C := fun μ => Set.indicator_apply_le'
    (fun h => hC' μ ⟨by linarith [(hU' h).1], by linarith [(hU' h).1, (hU' h).2]⟩) fun _ => zero_le
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂logMeasure p) by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ) ^ 2) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun μ => ?_) ?_
  · exact (((hg.measurable.indicator hU.measurableSet).coe_nnreal_real.sub
      (polynomialIdentity_40 (p := p)).1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · have a := NNReal.coe_le_coe.2 (ha μ)
    have b := NNReal.coe_le_coe.2 (coeffLeCard (valuePos_69 n) (divLeOneOfLeTendstoLt n) hU' hC' μ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [NNReal.coe_nonneg (U.indicator g μ)])
      (by linarith [NNReal.coe_nonneg (polynomialIdentity_2 p U (cellInProof n) g μ)])
  · filter_upwards [sNotMem (p := p)
      (Set.countable_range fun q : ℕ × ℕ => matrixIdentity_3 (cellInProof q.1) ^ q.2)] with μ hμ
    have t := NNReal.tendsto_coe.2 (tendstoGtLog_2 hU hU' hg fun n k h => hμ ⟨(n, k), h.symm⟩)
    simpa using ((tendsto_const_nhds (x := ((U.indicator g μ : ℝ≥0) : ℝ))).sub t).pow 2

theorem cellIff (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ))
    (hg : Continuous g) (hg' : IsBoundedWeight p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ IsDenseHjTheory.ParDisjointSpanSpanData p η Λ ∧ (∀ l ∈ Λ, window η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) μ : ℝ) ^ 2 ∂logMeasure p < ε := by
  obtain ⟨n, h1, h2⟩ := ((tendstoAtTop_9.eventually (gt_mem_nhds hε)).and
    ((tendstoGtLam_8 hU hU' hg hg').eventually (gt_mem_nhds hε))).exists
  exact ⟨cellInProof n, _, h1, framePre_4 (valuePos_69 n) (divLeOneOfLeTendstoLt n) hp hU', fun _ => uInclusion, h2⟩

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3
