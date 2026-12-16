module
public import P.PrimeDigitModels.GoodRuleTowers.SpanHj
import P.PrimeDigitModels.WeightApproximation.HUIoo
import P.PrimeDigitModels.DigitModelConstruction.SimpleFuncGeTendsto

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
open _root_.ArithmeticProofFramework
open ResidueGeometry SubalgebraEndIdemSupportIdentityData_3

def windowRange (p : ℕ) : Set ℝ := Set.Ioo 1 p
def IsWindowRangeWeight (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := IsBoundedWeight p γ ∧ ∀ μ ∉ windowRange p, γ μ = 0
def gam (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def indicatorPrime (p : ℕ) : ℝ → ℝ≥0 := (windowRange p).indicator 1
def weightInner (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p
def weightMass (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂logMeasure p
def hasSumGtSum (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logMeasure p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}
theorem IsWindowRangeWeight.aevalIff : IsWindowRangeWeight p 0 := ⟨IsDenseHjTheory.constMeasure, fun _ _ => rfl⟩
theorem IsWindowRangeWeight.add (h : IsWindowRangeWeight p γ) (h' : IsWindowRangeWeight p γ') : IsWindowRangeWeight p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by simp [h.2 μ hμ, h'.2 μ hμ]⟩
theorem IsWindowRangeWeight.smul (h : IsWindowRangeWeight p γ) (c : ℝ≥0) : IsWindowRangeWeight p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by simp [h.2 μ hμ]⟩
theorem IsWindowRangeWeight.intermediateFieldGt (h : IsWindowRangeWeight p γ) (h' : Measurable γ') : IsWindowRangeWeight p (γ - γ') :=
  ⟨h.1.intermediateFieldGt h', fun μ hμ => by simp [h.2 μ hμ]⟩
theorem IsWindowRangeWeight.mprInProof {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, IsWindowRangeWeight p (f i)) :
    IsWindowRangeWeight p (∑ i ∈ s, f i) :=
  ⟨IsDenseHjTheory.sumMembership_2 fun i hi => (h i hi).1, fun μ hμ => by
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i hi => (h i hi).2 μ hμ⟩
private theorem filterIndicator_2 (h : IsBoundedWeight p γ) (hU : MeasurableSet U) (hU' : U ⊆ windowRange p) :
    IsWindowRangeWeight p (U.indicator γ) :=
  ⟨h.indicatorInProof hU, fun _ hμ => Set.indicator_of_notMem (fun h'' => hμ (hU' h'')) _⟩
theorem filterIndicatorPrime : IsWindowRangeWeight p (indicatorPrime p) :=
  filterIndicator_2 (U := windowRange p) IsDenseHjTheory.constIndicatorBase measurableSet_Ioo le_rfl
theorem filterIndicatorBase (h : window η l ⊆ windowRange p) : IsWindowRangeWeight p (windowIndicator η l) :=
  filterIndicator_2 (U := window η l) IsDenseHjTheory.constIndicatorBase measurableSet_Ioo h
theorem filterGam (hU : MeasurableSet U) (h : U ⊆ windowRange p) : IsWindowRangeWeight p (gam U) := filterIndicator_2 IsBoundedWeight.idImpl hU h
theorem measurePrimeIdentity_3 (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') :
    hasSumGtSum p γ γ' = weightInner p γ γ + weightInner p γ' γ' - 2 * weightInner p γ γ' :=
  IsBoundedWeight.sSupIdentity SubalgebraEndIdemSupportIdentityData_3.measureEqZero h h'
theorem measurePrimeIdentity (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') {δ : ℝ → ℝ≥0} (hδ : IsBoundedWeight p δ) :
    weightInner p δ (γ + γ') = weightInner p δ γ + weightInner p δ γ' := by
  simp only [weightInner, Pi.add_apply, NNReal.coe_add, mul_add]
  exact integral_add (by simpa using (hδ.mul h).integrableInProof SubalgebraEndIdemSupportIdentityData_3.measureEqZero)
    (by simpa using (hδ.mul h').integrableInProof SubalgebraEndIdemSupportIdentityData_3.measureEqZero)
omit [Fact p.Prime] in
private theorem integrableGtMeasure_7 (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (logMeasure p) :=
  ((h.memLpInProof_2 SubalgebraEndIdemSupportIdentityData_3.measureEqZero).sub (h'.memLpInProof_2 SubalgebraEndIdemSupportIdentityData_3.measureEqZero)).integrable_sq
private theorem addBound_187 (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') {δ : ℝ → ℝ≥0} (hδ : IsBoundedWeight p δ) :
    hasSumGtSum p γ γ' ≤ 2 * hasSumGtSum p γ δ + 2 * hasSumGtSum p δ γ' := by
  have i1Impl := (integrableGtMeasure_7 h hδ).const_mul 2
  have i2Impl := (integrableGtMeasure_7 hδ h').const_mul 2
  rw [hasSumGtSum, hasSumGtSum, hasSumGtSum, ← integral_const_mul, ← integral_const_mul, ← integral_add i1Impl i2Impl]
  refine integral_mono (integrableGtMeasure_7 h h') (i1Impl.add i2Impl) fun μ => ?_
  dsimp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]
theorem existsPosFieldSimp (hp : 7 ≤ p) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ p)
    (short : 5 * b < 6 * a) :
    ∃ η l, ResidueGeometry.IsAdmissibleWindow p η l ∧ lo η l = a ∧ hiEnd η l = b := by
  have hs : 0 < 2 * a + b := by linarith
  have e1 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by rw [lo]; field_simp; ring
  have e2 : hiEnd (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by rw [hiEnd]; field_simp; ring
  exact ⟨_, _, existsCongr_2 hp (div_pos (by linarith) hs) ((div_lt_iff₀ hs).2 (by linarith))
    (by linarith) (by rw [e1, e2]; exact ⟨ha, hb⟩), e1, e2⟩
private theorem continuousGe_2 (h : IsWindowRangeWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ IsBoundedWeight p g ∧ hasSumGtSum p γ ((windowRange p).indicator g) ≤ ε := by
  have hL := h.1.memLpInProof_2 SubalgebraEndIdemSupportIdentityData_3.measureEqZero
  have hL2 : MemLp (fun μ => (γ μ : ℝ)) (ENNReal.ofReal 2) (logMeasure p) := by simpa using hL
  obtain ⟨f, hf, hFLNePolynomial⟩ := hL2.exists_boundedContinuous_integral_rpow_sub_le two_pos hε
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hf
  have hf2 : MemLp f 2 (logMeasure p) := by simpa using hFLNePolynomial
  refine ⟨fun μ => (f μ).toNNReal, continuous_real_toNNReal.comp f.continuous,
    ⟨(continuous_real_toNNReal.comp f.continuous).measurable, ‖f‖.toNNReal, ?_⟩,
    le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hL.sub hf2).integrable_sq
      (ae_of_all _ fun μ => ?_)) hf⟩
  · rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal ((Real.le_norm_self _).trans (f.norm_coe_le_norm μ))
  · have h0 : (0 : ℝ) ≤ γ μ := (γ μ).2
    show ((γ μ : ℝ) - ((windowRange p).indicator (fun μ => (f μ).toNNReal) μ : ℝ≥0)) ^ 2 ≤
      ((γ μ : ℝ) - f μ) ^ 2
    by_cases hμ : μ ∈ windowRange p
    · rw [Set.indicator_of_mem hμ]
      rcases le_total 0 (f μ) with rEqZero | rEqZero
      · rw [Real.coe_toNNReal _ rEqZero]
      · rw [Real.toNNReal_of_nonpos rEqZero, NNReal.coe_zero]; nlinarith
    · rw [Set.indicator_of_notMem hμ, h.2 μ hμ, NNReal.coe_zero]; nlinarith [sq_nonneg (f μ)]
theorem indicatorBaseGe (hp : 7 ≤ p) (h : IsWindowRangeWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0),
      (∀ i, ResidueGeometry.IsAdmissibleWindow p (η i) (l i) ∧ window (η i) (l i) ⊆ windowRange p) ∧
      hasSumGtSum p γ (∑ i, c i • windowIndicator (η i) (l i)) < ε := by
  obtain ⟨g, hgcImpl, hg, hCardLeG_3⟩ := continuousGe_2 h (ε := ε / 4) (by positivity)
  obtain ⟨η, Λ, -, hW, hsub, hclImpl⟩ :=
    cellIff hp isOpen_Ioo subset_rfl hgcImpl hg (ε := ε / 4) (by positivity)
  let e := Λ.equivFin.symm
  refine ⟨Λ.card, fun _ => η, fun i => e i, fun i => g (lo η (e i)),
    fun i => ⟨hW.par _ (e i).2, hsub _ (e i).2⟩, ?_⟩
  have hs : ∑ i, g (lo η (e i)) • windowIndicator η (e i) = ∑ l ∈ Λ, g (lo η l) • windowIndicator η l := by
    rw [← Finset.sum_coe_sort Λ]; exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hcl' : hasSumGtSum p ((windowRange p).indicator g) (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) < ε / 4 := hclImpl
  have hS := IsDenseHjTheory.sumMembership_2 fun l (_ : l ∈ Λ) => (indicatorBase_2 (p := p) η l).smul (g (lo η l))
  rw [hs]
  linarith [addBound_187 (δ := (windowRange p).indicator g) h.1 hS (hg.indicatorInProof measurableSet_Ioo)]
theorem gamStrictBound (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ windowRange p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ IsDenseHjTheory.ParDisjointSpanSpanData p η Λ ∧ (∀ l ∈ Λ, window η l ⊆ U) ∧
      hasSumGtSum p (gam U) (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) < ε :=
  cellIff hp hU h continuous_real_toNNReal IsBoundedWeight.idImpl hε
omit [Fact p.Prime] in
private theorem indicatorBaseIdentity_3 {Λ : Finset ℝ} (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ window η l, f μ = F l μ)
    (off : ∀ μ, (∀ l ∈ Λ, μ ∉ window η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * windowIndicator η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ window η l
  · obtain ⟨l, hl, hEraseLeadNatDegreeLe⟩ := hμ
    rw [Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [windowIndicator, Set.indicator_of_notMem fun h' =>
         e (IsDenseHjTheory.lIdentity_2 h.disjointSpan hl' hl h' hEraseLeadNatDegreeLe)]]
    simp [windowIndicator, hEraseLeadNatDegreeLe, on l hl μ hEraseLeadNatDegreeLe]
  · simp only [not_exists, not_and] at hμ
    rw [off μ hμ]
    exact (Finset.sum_eq_zero fun l hl => by simp [windowIndicator, hμ l hl]).symm
omit [Fact p.Prime] in
private theorem gamIdentity_18 {Λ : Finset ℝ} (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) (hl : l ∈ Λ) {μ : ℝ}
    (hμ : μ ∈ window η l) :
    (gam (⋃ l ∈ Λ, window η l) μ : ℝ) = μ := by
  have hP := h.par l hl
  have : 0 < lo η l := mul_pos (by linarith [hP.expLeY]) (by linarith [hP.eta_lt])
  rw [gam, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩)]
  exact Real.coe_toNNReal _ (by linarith [hμ.1])
private theorem gamEqZero_2 {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ window η l) :
    gam (⋃ l ∈ Λ, window η l) μ = 0 := by
  rw [gam, Set.indicator_of_notMem]; simpa using hμ
omit [Fact p.Prime] in
private theorem integrableGtIndicatorBase (n : ℕ) :
    Integrable (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) (logMeasure p) := by
  have : (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) = (window η l).indicator (fun μ => μ ^ n) := by
    ext μ; by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ]
  rw [this]; exact (integrable_indicator_iff (s := window η l) measurableSet_Ioo).2 <|
    ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
       Set.Ioo_subset_Icc_self
theorem measurePrimeIdentity_4 {Λ : Finset ℝ} (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) :
    weightInner p (gam (⋃ l ∈ Λ, window η l)) (gam (⋃ l ∈ Λ, window η l)) =
      ∑ l ∈ Λ, (hiEnd η l ^ 2 - lo η l ^ 2) / 2 ∧
    weightMass p (gam (⋃ l ∈ Λ, window η l)) = ∑ l ∈ Λ, (hiEnd η l - lo η l) ∧
    hasSumGtSum p (gam (⋃ l ∈ Λ, window η l)) (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) ≤
      (η * lam) ^ 2 * (Λ.card * windowMass η) := by
  have hA (l : ℝ) := (indicatorBase_2 (p := p) η l).integrableInProof SubalgebraEndIdemSupportIdentityData_3.measureEqZero
  have key (n : ℕ) (hn : n ≠ 0) (μ : ℝ) := indicatorBaseIdentity_3 (F := fun _ μ => μ ^ n) h
    (f := fun μ => (gam (⋃ l ∈ Λ, window η l) μ : ℝ) ^ n) (fun l hl μ hμ => by rw [gamIdentity_18 h hl hμ])
    (fun μ hμ => by simp [gamEqZero_2 hμ, hn]) μ
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun l hl => (IsAdmissibleWindow.indicatorBaseIdentity (h.par l hl)).2.2.symm,
      ← integral_finsetSum _ fun l _ => integrableGtIndicatorBase 2]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa [sq] using key 2 two_ne_zero μ)
  · rw [Finset.sum_congr rfl fun l hl => (IsAdmissibleWindow.indicatorBaseIdentity (h.par l hl)).2.1.symm,
      ← integral_finsetSum _ fun l _ => by simpa using integrableGtIndicatorBase (p := p) (η := η) 1]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa using key 1 one_ne_zero μ)
  rw [hasSumGtSum]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_finsetSum Λ fun l _ => (hA l).const_mul ((η * lam) ^ 2))
      (ae_of_all _ fun μ => ?_)).trans_eq ?_
  · beta_reduce
    by_cases hμ : ∃ l ∈ Λ, μ ∈ window η l
    · obtain ⟨l, hl', hμ⟩ := hμ
      have hP := h.par l hl'
      obtain ⟨h1, h2⟩ := id hμ
      have hlam := hl l hl'
      simp only [lo, hiEnd] at h1 h2 hlam
      have hLamEqLeMaxOfLeRight := mul_pos hP.eta_pos (by linarith [hP.expLeY] : (0 : ℝ) < l)
      have hle : l ≤ lam := by nlinarith [hP.eta_pos, hP.expLeY]
      have := mul_le_mul_of_nonneg_left hle hP.eta_pos.le
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => by positivity) hl')
      rw [gamIdentity_18 h hl' hμ, sumIdentity_52 h.disjointSpan _ hl' hμ, Real.coe_toNNReal (lo η l)
        (mul_pos (by linarith [hP.expLeY]) (by linarith [hP.eta_lt])).le]
      simp only [windowIndicator, Set.indicator_of_mem hμ, Pi.one_apply, NNReal.coe_one, mul_one]
      exact pow_le_pow_left₀ (by rw [lo]; linarith) (by rw [lo]; nlinarith) 2
    · simp only [not_exists, not_and] at hμ
      rw [gamEqZero_2 hμ, sumEqZero _ hμ, NNReal.coe_zero, sub_zero, sq, mul_zero]
      exact Finset.sum_nonneg fun l _ => by positivity
  rw [integral_finsetSum _ fun l _ => (hA l).const_mul _, Finset.sum_congr rfl fun l hl' => by
    rw [integral_const_mul, (IsAdmissibleWindow.indicatorBaseIdentity (h.par l hl')).1], Finset.sum_const, nsmul_eq_mul]
  ring
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
