import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.Slice
import P.EllipticTranscendence.NonstandardPointCounting.ToFunFinsupp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.B.LtTopOfMulNeTopLeftTsumGeometricTheory

open scoped NNReal ENNReal Topology
open Filter UnlikelyIntersections.B

noncomputable section

section Basic

variable {σ : Type} [Fintype σ]

theorem depInProof_22 (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp only [wt, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem valueNeZero_197 (ρ : σ → ℝ≥0) (hρ : MvPowerSeriesCondition_5 ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem topDistinct_2 (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top)

theorem mvPowerSeriesBound (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β ≤ mvPowerSeriesCoeff_2 ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) β

theorem mapNegNnnormNegEq (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : mvPowerSeriesCoeff_2 ρ (-f) = mvPowerSeriesCoeff_2 ρ f := by
  simp only [mvPowerSeriesCoeff_2, map_neg, nnnorm_neg]

theorem sumBound_173 (h1a : MvPowerSeriesCondition_2) {ι : Type} (s : Finset ι) (ρ : σ → ℝ≥0)
    (F : ι → MvPowerSeries σ ℂ) : mvPowerSeriesCoeff_2 ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, mvPowerSeriesCoeff_2 ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_229]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((h1a σ ρ _ _ 0).1).trans (add_le_add le_rfl ih)

end Basic

section Div

variable {σ J : Type} [Fintype σ] [Fintype J]

open Classical in
def selImpl (α : J → σ →₀ ℕ) (β : σ →₀ ℕ) : Option J :=
  if h : ∃ j, α j ≤ β then some (Classical.choose h) else none

theorem unfoldSelLe (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} {j : J} (h : selImpl α β = some j) : α j ≤ β := by
  unfold selImpl at h
  split_ifs at h with hh
  · rw [← Option.some.inj h]
    exact Classical.choose_spec hh

theorem notUnfoldSel (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} (h : selImpl α β = none) (j : J) : ¬ α j ≤ β := by
  intro hj
  unfold selImpl at h
  rw [dif_pos ⟨j, hj⟩] at h
  exact Option.some_ne_none _ h

open Classical in
def mvPowerSeries_6 (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun γ => if selImpl α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0

open Classical in
def mvPowerSeries (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => if selImpl α β = none then MvPowerSeries.coeff β f else 0

open Classical in
theorem mvPowerSeriesEqSel (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff γ (mvPowerSeries_6 α j f) =
      if selImpl α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0 := rfl

open Classical in
theorem mvPowerSeriesEqSel_2 (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (mvPowerSeries α f) = if selImpl α β = none then MvPowerSeries.coeff β f else 0 := rfl

open Classical in
theorem mvPowerSeriesEqSel_3 (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (mvPowerSeries_6 α j f * MvPowerSeries.monomial (α j) 1) =
      if selImpl α β = some j then MvPowerSeries.coeff β f else 0 := by
  rw [MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases hle : α j ≤ β
  · rw [if_pos hle, mvPowerSeriesEqSel, tsub_add_cancel_of_le hle]
  · rw [if_neg hle]
    by_cases hs : selImpl α β = some j
    · exact absurd (unfoldSelLe α hs) hle
    · rw [if_neg hs]

theorem mvPowerSeriesIdentity (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    f = ∑ j, mvPowerSeries_6 α j f * MvPowerSeries.monomial (α j) 1 + mvPowerSeries α f := by
  ext β
  rw [map_add, map_sum]
  simp only [mvPowerSeriesEqSel_3, mvPowerSeriesEqSel_2]
  cases h : selImpl α β with
  | none => simp
  | some j0Impl =>
    rw [Finset.sum_eq_single j0Impl (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ j0Impl) h), if_pos rfl, if_neg (Option.some_ne_none j0Impl),
      add_zero]

open Classical in
theorem mulEqSel (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) :
    mvPowerSeriesCoeff_2 ρ (mvPowerSeries_6 α j f) * wt ρ (α j) =
      ∑' β, if selImpl α β = some j then (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0 := by
  have hinj : Function.Injective (fun γ : σ →₀ ℕ => γ + α j) := add_left_injective (α j)
  have hsupp : Function.support (fun β => if selImpl α β = some j then
      (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0) ⊆
      Set.range (fun γ : σ →₀ ℕ => γ + α j) := by
    intro β hβ
    rw [Function.mem_support] at hβ
    by_cases hs : selImpl α β = some j
    · exact ⟨β - α j, tsub_add_cancel_of_le (unfoldSelLe α hs)⟩
    · exact absurd (if_neg hs) hβ
  unfold mvPowerSeriesCoeff_2
  rw [← ENNReal.tsum_mul_right, ← hinj.tsum_eq hsupp]
  congr 1
  funext γ
  rw [mvPowerSeriesEqSel]
  by_cases hs : selImpl α (γ + α j) = some j
  · rw [if_pos hs, if_pos hs, depInProof_22, mul_assoc]
  · rw [if_neg hs, if_neg hs]
    simp

theorem sumBound_151 (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    ∑ j, mvPowerSeriesCoeff_2 ρ (mvPowerSeries_6 α j f) * wt ρ (α j) ≤ mvPowerSeriesCoeff_2 ρ f := by
  simp only [mulEqSel]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  unfold mvPowerSeriesCoeff_2
  refine ENNReal.tsum_le_tsum fun β => ?_
  cases h : selImpl α β with
  | none => simp
  | some j0Impl =>
    rw [Finset.sum_eq_single j0Impl (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ j0Impl) h), if_pos rfl]

def mvPowerSeries_3 (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  ∑ j, mvPowerSeries_6 α j f * u j

theorem unfoldSumBoundLe (h1a : MvPowerSeriesCondition_2) (h1b : MvPowerSeriesCondition_3) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, mvPowerSeriesCoeff_2 ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) : mvPowerSeriesCoeff_2 ρ (mvPowerSeries_3 α u f) ≤ mvPowerSeriesCoeff_2 ρ f / 2 := by
  unfold mvPowerSeries_3
  calc mvPowerSeriesCoeff_2 ρ (∑ j, mvPowerSeries_6 α j f * u j) ≤ ∑ j, mvPowerSeriesCoeff_2 ρ (mvPowerSeries_6 α j f * u j) := sumBound_173 h1a _ _ _
    _ ≤ ∑ j, mvPowerSeriesCoeff_2 ρ (mvPowerSeries_6 α j f) * (wt ρ (α j) / 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (h1b σ ρ _ _).trans (by gcongr; exact hu j)
    _ = (∑ j, mvPowerSeriesCoeff_2 ρ (mvPowerSeries_6 α j f) * wt ρ (α j)) / 2 := by
        simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ ≤ mvPowerSeriesCoeff_2 ρ f / 2 := ENNReal.div_le_div_right (sumBound_151 ρ α f) 2

noncomputable def valuationBound_10 (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    ℕ → MvPowerSeries σ ℂ
  | 0 => f
  | n + 1 => -mvPowerSeries_3 α u (valuationBound_10 α u f n)

theorem valuationBoundEqF (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    valuationBound_10 α u f 0 = f := rfl

theorem valuationBoundIdentity_44 (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) (n : ℕ) :
    valuationBound_10 α u f (n + 1) = -mvPowerSeries_3 α u (valuationBound_10 α u f n) := rfl

theorem valuationBoundLePow (h1a : MvPowerSeriesCondition_2) (h1b : MvPowerSeriesCondition_3) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, mvPowerSeriesCoeff_2 ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (n : ℕ) : mvPowerSeriesCoeff_2 ρ (valuationBound_10 α u f n) ≤ 2⁻¹ ^ n * mvPowerSeriesCoeff_2 ρ f := by
  induction n with
  | zero => rw [valuationBoundEqF, pow_zero, one_mul]
  | succ n ih =>
    rw [valuationBoundIdentity_44, mapNegNnnormNegEq]
    calc mvPowerSeriesCoeff_2 ρ (mvPowerSeries_3 α u (valuationBound_10 α u f n)) ≤ mvPowerSeriesCoeff_2 ρ (valuationBound_10 α u f n) / 2 :=
          unfoldSumBoundLe h1a h1b ρ α u hu _
      _ ≤ (2⁻¹ ^ n * mvPowerSeriesCoeff_2 ρ f) / 2 := ENNReal.div_le_div_right ih 2
      _ = 2⁻¹ ^ (n + 1) * mvPowerSeriesCoeff_2 ρ f := by rw [pow_succ, div_eq_mul_inv]; ring

theorem summableGtMvPowerSeries_2 (h1a : MvPowerSeriesCondition_2) (h1b : MvPowerSeriesCondition_3) (ρ : σ → ℝ≥0) (hρ : MvPowerSeriesCondition_5 ρ)
    (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, mvPowerSeriesCoeff_2 ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (hf : mvPowerSeriesCoeff_2 ρ f < ⊤) (β : σ →₀ ℕ) :
    Summable (fun i => MvPowerSeries.coeff β (valuationBound_10 α u f i)) := by
  have hb : ∀ i, (‖MvPowerSeries.coeff β (valuationBound_10 α u f i)‖₊ : ℝ≥0∞) ≤
      2⁻¹ ^ i * (mvPowerSeriesCoeff_2 ρ f * (wt ρ β)⁻¹) := by
    intro i
    rw [← mul_assoc, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (valueNeZero_197 ρ hρ β)) (Or.inl (topDistinct_2 ρ β))]
    exact (mvPowerSeriesBound ρ _ β).trans (valuationBoundLePow h1a h1b ρ α u hu f i)
  have hs : ∑' i, (‖MvPowerSeries.coeff β (valuationBound_10 α u f i)‖₊ : ℝ≥0∞) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top hf.ne (ENNReal.inv_ne_top.mpr (valueNeZero_197 ρ hρ β)))
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.mp hs)

theorem summableGt_5 {ι : Type} (p : Prop) [Decidable p] (c : ι → ℂ) (hc : Summable c) :
    Summable (fun i => if p then c i else 0) := by
  by_cases hp : p
  · simpa [hp] using hc
  · simp [hp]

def mvPowerSeries_4 (G : ℕ → MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => ∑' i, MvPowerSeries.coeff β (G i)

theorem mvPowerSeriesIdentity_39 (G : ℕ → MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (mvPowerSeries_4 G) = ∑' i, MvPowerSeries.coeff β (G i) := rfl

theorem sumBound_138 (ρ : σ → ℝ≥0) (G : ℕ → MvPowerSeries σ ℂ) :
    mvPowerSeriesCoeff_2 ρ (mvPowerSeries_4 G) ≤ ∑' i, mvPowerSeriesCoeff_2 ρ (G i) := by
  unfold mvPowerSeriesCoeff_2
  calc ∑' β, (‖MvPowerSeries.coeff β (mvPowerSeries_4 G)‖₊ : ℝ≥0∞) * wt ρ β
      ≤ ∑' β, ∑' i, (‖MvPowerSeries.coeff β (G i)‖₊ : ℝ≥0∞) * wt ρ β := by
        refine ENNReal.tsum_le_tsum fun β => ?_
        rw [ENNReal.tsum_mul_right, mvPowerSeriesIdentity_39]
        gcongr
        exact enorm_tsum_le_tsum_enorm (f := fun i => MvPowerSeries.coeff β (G i))
    _ = _ := ENNReal.tsum_comm

theorem mvPowerSeriesIdentity_31 (G : ℕ → MvPowerSeries σ ℂ) (v : MvPowerSeries σ ℂ)
    (hG : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (G i))) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (mvPowerSeries_4 G * v) = ∑' i, MvPowerSeries.coeff β (G i * v) := by
  classical
  simp only [MvPowerSeries.coeff_mul, mvPowerSeriesIdentity_39]
  have hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal β, Summable (fun i =>
      MvPowerSeries.coeff p.1 (G i) * MvPowerSeries.coeff p.2 v) :=
    fun p _ => Summable.mul_right _ (hG p.1)
  rw [Summable.tsum_finsetSum hs]
  exact Finset.sum_congr rfl fun p _ => tsum_mul_right.symm

theorem mvPowerSeriesIdentity_46 (G : ℕ → MvPowerSeries σ ℂ) (a : σ →₀ ℕ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (mvPowerSeries_4 G * MvPowerSeries.monomial a 1) =
      ∑' i, MvPowerSeries.coeff β (G i * MvPowerSeries.monomial a 1) := by
  by_cases h : a ≤ β
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_true, mul_one, mvPowerSeriesIdentity_39]
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_false, tsum_zero]

end Div

theorem summableMvPowerSeries_2 (h1a : MvPowerSeriesCondition_2) (h1b : MvPowerSeriesCondition_3) : MvPowerSeriesMonomialCondition := by
  intro σ J _ _ ρ hρ α u hu f hf
  classical
  have sc : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (valuationBound_10 α u f i)) :=
    fun γ => summableGtMvPowerSeries_2 h1a h1b ρ hρ α u hu f hf γ
  have sQ : ∀ j γ, Summable (fun i => MvPowerSeries.coeff γ (mvPowerSeries_6 α j (valuationBound_10 α u f i))) := by
    intro j γ
    simp only [mvPowerSeriesEqSel]
    exact summableGt_5 _ _ (sc _)
  refine ⟨fun j => mvPowerSeries_4 (fun i => mvPowerSeries_6 α j (valuationBound_10 α u f i)), mvPowerSeries_4 (fun i => mvPowerSeries α (valuationBound_10 α u f i)), ?_, ?_, ?_⟩
  · ext β
    obtain ⟨A, hA⟩ : ∃ A : ℕ → J → ℂ, A = fun i j =>
        MvPowerSeries.coeff β (mvPowerSeries_6 α j (valuationBound_10 α u f i) * MvPowerSeries.monomial (α j) 1) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℕ → J → ℂ, B = fun i j =>
        MvPowerSeries.coeff β (mvPowerSeries_6 α j (valuationBound_10 α u f i) * u j) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : ℕ → ℂ, R = fun i => MvPowerSeries.coeff β (mvPowerSeries α (valuationBound_10 α u f i)) :=
      ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun i => MvPowerSeries.coeff β (valuationBound_10 α u f i) := ⟨_, rfl⟩
    have e1 : ∀ i, c i = ∑ j, A i j + R i := by
      intro i
      have := congrArg (MvPowerSeries.coeff β) (mvPowerSeriesIdentity α (valuationBound_10 α u f i))
      rw [map_add, map_sum] at this
      simpa only [hA, hR, hc] using this
    have e2 : ∀ i, c (i + 1) = - ∑ j, B i j := by
      intro i
      rw [hc, hB]
      show MvPowerSeries.coeff β (valuationBound_10 α u f (i + 1)) = _
      rw [valuationBoundIdentity_44, mvPowerSeries_3, map_neg, map_sum]
    have sAImpl : ∀ j, Summable (fun i => A i j) := by
      intro j
      simp only [hA, mvPowerSeriesEqSel_3]
      exact summableGt_5 _ _ (sc β)
    have sBImpl : ∀ j, Summable (fun i => B i j) := by
      intro j
      simp only [hB, MvPowerSeries.coeff_mul]
      exact summable_sum fun p _ => Summable.mul_right _ (sQ j p.1)
    have matrixInProof_54 : Summable R := by
      simp only [hR, mvPowerSeriesEqSel_2]
      exact summableGt_5 _ _ (sc β)
    have intermediateFieldSubmatrix : Summable c := by rw [hc]; exact sc β
    have hJNotMemA : ∀ j, MvPowerSeries.coeff β (mvPowerSeries_4 (fun i => mvPowerSeries_6 α j (valuationBound_10 α u f i)) *
        MvPowerSeries.monomial (α j) 1) = ∑' i, A i j := by
      intro j
      rw [hA]
      exact mvPowerSeriesIdentity_46 _ _ β
    have hBj : ∀ j, MvPowerSeries.coeff β (mvPowerSeries_4 (fun i => mvPowerSeries_6 α j (valuationBound_10 α u f i)) * u j) =
        ∑' i, B i j := by
      intro j
      rw [hB]
      exact mvPowerSeriesIdentity_31 _ (u j) (sQ j) β
    have sqrtCard_3 : MvPowerSeries.coeff β (mvPowerSeries_4 (fun i => mvPowerSeries α (valuationBound_10 α u f i))) = ∑' i, R i := by
      rw [hR, mvPowerSeriesIdentity_39]
    have rEqZero : MvPowerSeries.coeff β f = c 0 := by simp only [hc, valuationBoundEqF]
    rw [map_add, map_sum, rEqZero, sqrtCard_3]
    simp only [mul_add, map_add, hJNotMemA, hBj]
    have hRangeEqInfinitePlace_2 : ∑ j, ∑' i, A i j = ∑' i, ∑ j, A i j :=
      (Summable.tsum_finsetSum fun j _ => sAImpl j).symm
    have hRangeEqInfinitePlace : ∑ j, ∑' i, B i j = ∑' i, ∑ j, B i j :=
      (Summable.tsum_finsetSum fun j _ => sBImpl j).symm
    have hBc : ∑' i, ∑ j, B i j = - ∑' i, c (i + 1) := by
      rw [← tsum_neg]
      congr 1
      funext i
      rw [e2 i, neg_neg]
    have supportCoeff_37 : ∑' i, ∑ j, A i j + ∑' i, R i = ∑' i, c i := by
      rw [← Summable.tsum_add (summable_sum fun j _ => sAImpl j) matrixInProof_54]
      congr 1
      funext i
      rw [e1 i]
    rw [Finset.sum_add_distrib, hRangeEqInfinitePlace_2, hRangeEqInfinitePlace, hBc, add_right_comm, supportCoeff_37, intermediateFieldSubmatrix.tsum_eq_zero_add]
    ring
  · calc ∑ j, mvPowerSeriesCoeff_2 ρ (mvPowerSeries_4 (fun i => mvPowerSeries_6 α j (valuationBound_10 α u f i))) * wt ρ (α j)
        ≤ ∑ j, (∑' i, mvPowerSeriesCoeff_2 ρ (mvPowerSeries_6 α j (valuationBound_10 α u f i))) * wt ρ (α j) :=
          Finset.sum_le_sum fun j _ => by gcongr; exact sumBound_138 ρ _
      _ = ∑' i, ∑ j, mvPowerSeriesCoeff_2 ρ (mvPowerSeries_6 α j (valuationBound_10 α u f i)) * wt ρ (α j) := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          exact Finset.sum_congr rfl fun j _ => ENNReal.tsum_mul_right.symm
      _ ≤ ∑' i, mvPowerSeriesCoeff_2 ρ (valuationBound_10 α u f i) :=
          ENNReal.tsum_le_tsum fun i => sumBound_151 ρ α (valuationBound_10 α u f i)
      _ ≤ ∑' i, 2⁻¹ ^ i * mvPowerSeriesCoeff_2 ρ f :=
          ENNReal.tsum_le_tsum fun i => valuationBoundLePow h1a h1b ρ α u hu f i
      _ = 2 * mvPowerSeriesCoeff_2 ρ f := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  · intro β hβ j hj
    apply hβ
    have hs : selImpl α β ≠ none := fun h => notUnfoldSel α h j hj
    rw [mvPowerSeriesIdentity_39]
    simp only [mvPowerSeriesEqSel_2, hs, if_false, tsum_zero]

section Weights

variable {σ : Type} [Fintype σ]

theorem minBound_7 (ρ : σ → ℝ≥0) (i : σ) : ∏ k, min 1 (ρ k) ≤ ρ i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  calc min 1 (ρ i) * ∏ k ∈ Finset.univ.erase i, min 1 (ρ k) ≤ min 1 (ρ i) * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun _ _ => min_le_left _ _
    _ ≤ ρ i := by rw [mul_one]; exact min_le_right _ _

theorem minPosInProof_2 (ρ : σ → ℝ≥0) (hρ : MvPowerSeriesCondition_5 ρ) : 0 < ∏ k, min 1 (ρ k) :=
  Finset.prod_pos fun k _ => lt_min one_pos (hρ k)

theorem minLeOne (ρ : σ → ℝ≥0) : ∏ k, min 1 (ρ k) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => zero_le) fun k _ => min_le_left _ _

theorem prodBound_46 (ω : σ → ℕ) (hω : ∀ i, 0 < ω i) (c t : ℝ≥0) (hc : c ≤ 1) (ht : t ≤ 1)
    (ρ : σ → ℝ≥0) (hCBound_4 : ∀ i, c ≤ ρ i) (α : σ →₀ ℕ) (n : ℕ) (hn : n ≤ ∑ i, ω i * α i) :
    ∏ i, ((c * t) ^ ω i) ^ α i ≤ t ^ n * ∏ i, ρ i ^ α i := by
  have h1 : ∏ i, ((c * t) ^ ω i) ^ α i = (∏ i, c ^ (ω i * α i)) * t ^ (∑ i, ω i * α i) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_pow]
  rw [h1, mul_comm (t ^ n)]
  refine mul_le_mul' (Finset.prod_le_prod₀ (fun i _ => zero_le) fun i _ => ?_)
    (pow_le_pow_of_le_one (zero_le) ht hn)
  calc c ^ (ω i * α i) ≤ c ^ α i :=
        pow_le_pow_of_le_one (zero_le) hc (Nat.le_mul_of_pos_left _ (hω i))
    _ ≤ ρ i ^ α i := pow_le_pow_left₀ (zero_le) (hCBound_4 i) _

end Weights

theorem minMinPos : MvPowerSeriesCoeffCondition_3 := by
  intro σ _ ω hω g α₀ hg h1 hordImpl
  obtain ⟨ρ, hρ, hM⟩ := hg
  obtain ⟨c, submoduleInProof_696⟩ : ∃ c : ℝ≥0, c = ∏ k, min 1 (ρ k) := ⟨_, rfl⟩
  have hc0 : 0 < c := submoduleInProof_696 ▸ minPosInProof_2 ρ hρ
  have hc1 : c ≤ 1 := submoduleInProof_696 ▸ minLeOne ρ
  have hCBound_4 : ∀ i, c ≤ ρ i := fun i => submoduleInProof_696 ▸ minBound_7 ρ i
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∑ i, ω i * α₀ i := ⟨_, rfl⟩
  obtain ⟨M, hMatrixDistinct⟩ : ∃ M : ℝ≥0, mvPowerSeriesCoeff_2 ρ g = M := ⟨_, (ENNReal.coe_toNNReal hM.ne).symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, m = min 1 (c ^ d / (2 * (M + 1))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min one_pos (div_pos (pow_pos hc0 d) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hc0 hm0)] with θ hθ
  obtain ⟨_, hOneLeExp⟩ := hθ
  obtain ⟨t, adicAbvAddLeMax_2⟩ : ∃ t : ℝ≥0, t = θ / c := ⟨_, rfl⟩
  have hFieldSimpIdentity_5 : θ = c * t := by rw [adicAbvAddLeMax_2]; field_simp
  have ht1Impl : t < m := by
    rw [adicAbvAddLeMax_2, div_lt_iff₀ hc0, mul_comm]
    exact hOneLeExp
  have hMinLeLeftIdentity_13 : t ≤ 1 := ht1Impl.le.trans (hm ▸ min_le_left _ _)
  have htm : t ≤ c ^ d / (2 * (M + 1)) := ht1Impl.le.trans (hm ▸ min_le_right _ _)
  have htMImpl : t * M ≤ c ^ d / 2 := by
    calc t * M ≤ t * (M + 1) := by gcongr; exact le_self_add
      _ ≤ (c ^ d / (2 * (M + 1))) * (M + 1) := by gcongr
      _ = c ^ d / 2 := by field_simp
  have hN : t ^ (d + 1) * M ≤ (c * t) ^ d / 2 := by
    calc t ^ (d + 1) * M = t ^ d * (t * M) := by ring
      _ ≤ t ^ d * (c ^ d / 2) := by gcongr
      _ = (c * t) ^ d / 2 := by rw [mul_pow]; ring
  have hAlgebraMapIdentity_13 : ∀ α : σ →₀ ℕ, wt (fun i => θ ^ ω i) α = ((∏ i, ((c * t) ^ ω i) ^ α i : ℝ≥0) : ℝ≥0∞) := by
    intro α
    unfold wt
    rw [hFieldSimpIdentity_5]
    push_cast
    rfl
  have htermImpl : ∀ α, (‖MvPowerSeries.coeff α (g - MvPowerSeries.monomial α₀ 1)‖₊ : ℝ≥0∞) *
      wt (fun i => θ ^ ω i) α ≤
      ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) := by
    intro α
    classical
    by_cases hα : α = α₀
    · subst hα
      simp [h1]
    · rw [map_sub, MvPowerSeries.coeff_monomial_ne hα, sub_zero]
      by_cases hg0 : MvPowerSeries.coeff α g = 0
      · simp [hg0]
      · have hn : d + 1 ≤ ∑ i, ω i * α i := hd ▸ hordImpl α hα hg0
        have hk := prodBound_46 ω hω c t hc1 hMinLeLeftIdentity_13 ρ hCBound_4 α (d + 1) hn
        rw [mul_left_comm]
        gcongr
        rw [hAlgebraMapIdentity_13]
        unfold wt
        exact_mod_cast hk
  have hw0 : wt (fun i => θ ^ ω i) α₀ = (((c * t) ^ d : ℝ≥0) : ℝ≥0∞) := by
    rw [hAlgebraMapIdentity_13, hd, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm
  calc mvPowerSeriesCoeff_2 (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1)
      ≤ ∑' α, ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) :=
        ENNReal.tsum_le_tsum htermImpl
    _ = ((t ^ (d + 1) * M : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_left]
        change _ * mvPowerSeriesCoeff_2 ρ g = _
        rw [hMatrixDistinct]
        push_cast
        rfl
    _ ≤ (((c * t) ^ d / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hN
    _ = wt (fun i => θ ^ ω i) α₀ / 2 := by
        rw [hw0, ENNReal.coe_div two_ne_zero]
        rfl

theorem mvPowerSeriesCoeff_7 (h1a : MvPowerSeriesCondition_2) (lamInProof_88 : MvPowerSeriesCondition_4) (h4 : MvPowerSeriesMonomialCondition) (lamInProof_94 : MvPowerSeriesCoeffCondition_3) : MvPowerSeriesCoeffCondition_2 := by
  intro Y _ P μ hP hlowImpl hμ f hf
  classical
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = MvPowerSeries.coeff (Finsupp.single none μ) P := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Option Y →₀ ℕ, α₀ = Finsupp.single none μ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : MvPowerSeries (Option Y) ℂ, g = p⁻¹ • P := ⟨_, rfl⟩
  obtain ⟨ω, hElim_3⟩ : ∃ ω : Option Y → ℕ, ω = fun o => Option.elim o 1 (fun _ => μ + 1) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ hμ
  have hω : ∀ i, 0 < ω i := by
    intro i
    cases i <;> simp [hElim_3]
  have hValuationBound_2 : g ∈ mvPowerSeries_15 (Option Y) := by
    obtain ⟨ρ, hρ, h⟩ := hP
    refine ⟨ρ, hρ, ?_⟩
    rw [hg, ((h1a (Option Y) ρ P P p⁻¹).2.1)]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h
  have hg1 : MvPowerSeries.coeff α₀ g = 1 := by
    rw [hg, map_smul, smul_eq_mul, hα₀, ← hp]
    exact inv_mul_cancel₀ hp0
  have hValueNeZero_18 : ω none = 1 := by rw [hElim_3]; rfl
  have hOneDistinct_2 : ∀ y, ω (some y) = μ + 1 := by intro y; rw [hElim_3]; rfl
  have hordImpl : ∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 →
      ∑ i, ω i * α₀ i < ∑ i, ω i * α i := by
    intro α hNeInProof hα
    have hPα : MvPowerSeries.coeff α P ≠ 0 := by
      intro h
      apply hα
      rw [hg, map_smul, h, smul_zero]
    rw [Fintype.sum_option, Fintype.sum_option, hValueNeZero_18]
    simp only [hOneDistinct_2, hα₀, Finsupp.single_eq_same, Finsupp.single_apply, reduceCtorEq, if_false,
      mul_zero, Finset.sum_const_zero, add_zero, one_mul]
    by_contra hle
    rw [not_lt] at hle
    have hy : ∀ y, α (some y) = 0 := by
      intro y
      by_contra hy0
      have : μ + 1 ≤ ∑ y, (μ + 1) * α (some y) :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy0))
          (Finset.single_le_sum (f := fun y => (μ + 1) * α (some y))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
      omega
    have hFinsuppIdentity_5 : α = Finsupp.single none (α none) := by
      ext o
      cases o with
      | none => simp
      | some y => simp [hy y]
    have hne' : α none ≠ μ := by
      intro h
      apply hNeInProof
      rw [hFinsuppIdentity_5, h, hα₀]
    have hlt : α none < μ := by omega
    exact hPα (by rw [hFinsuppIdentity_5]; exact hlowImpl _ hlt)
  obtain ⟨hMvPowerSeries_11, hAevalIdentity_38, hPadicInt⟩ := hf
  have hMinPosIdentity := minPosInProof_2 hMvPowerSeries_11 hAevalIdentity_38
  have logHeightLeFinrank := lamInProof_94 (Option Y) ω hω g α₀ hValuationBound_2 hg1 hordImpl
  have hClosedBallIdentity : ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0), θ ∈ Set.Ioo 0 (min 1 (∏ k, min 1 (hMvPowerSeries_11 k))) :=
    Ioo_mem_nhdsGT (lt_min one_pos hMinPosIdentity)
  obtain ⟨θ, hAndInProof_5, hValuePos_26, hPolynomialEqZero_3⟩ := (logHeightLeFinrank.and hClosedBallIdentity).exists
  have hDominantModulusEqLtOfLeOfNe : MvPowerSeriesCondition_5 (fun i => θ ^ ω i) := fun i => pow_pos hValuePos_26 _
  have hExpEqMinLeRight : ∀ i, θ ^ ω i ≤ hMvPowerSeries_11 i := by
    intro i
    calc θ ^ ω i ≤ θ := pow_le_of_le_one (zero_le) (hPolynomialEqZero_3.le.trans (min_le_left _ _))
          (hω i).ne'
      _ ≤ ∏ k, min 1 (hMvPowerSeries_11 k) := hPolynomialEqZero_3.le.trans (min_le_right _ _)
      _ ≤ hMvPowerSeries_11 i := minBound_7 hMvPowerSeries_11 i
  have hfB : f ∈ mvPowerSeries_11 (fun i => θ ^ ω i) :=
    lt_of_le_of_lt (lamInProof_88 (Option Y) _ hMvPowerSeries_11 hExpEqMinLeRight f) hPadicInt
  obtain ⟨h, r, hfe, hbdImpl, hsupp⟩ := h4 (Option Y) Unit (fun i => θ ^ ω i) hDominantModulusEqLtOfLeOfNe (fun _ => α₀)
    (fun _ => g - MvPowerSeries.monomial α₀ 1) (fun _ => hAndInProof_5) f hfB
  refine ⟨p⁻¹ • h (), ?_, ?_⟩
  · refine ⟨fun i => θ ^ ω i, hDominantModulusEqLtOfLeOfNe, ?_⟩
    rw [((h1a (Option Y) _ (h ()) (h ()) p⁻¹).2.1)]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    have hb1 : mvPowerSeriesCoeff_2 (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ ≤
        2 * mvPowerSeriesCoeff_2 (fun i => θ ^ ω i) f := by
      simpa using hbdImpl
    have hb2 : mvPowerSeriesCoeff_2 (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ < ⊤ :=
      lt_of_le_of_lt hb1 (ENNReal.mul_lt_top (by norm_num) hfB)
    exact ENNReal.lt_top_of_mul_ne_top_left hb2.ne (valueNeZero_197 _ hDominantModulusEqLtOfLeOfNe α₀)
  · intro α hα
    have hr : f - p⁻¹ • h () * P = r := by
      have e : f = h () * g + r := by
        rw [hfe]
        simp
      rw [e, hg, mul_smul_comm, smul_mul_assoc]
      abel
    rw [hr]
    by_contra hNeInProof
    exact hsupp α hNeInProof () (by rw [hα₀]; exact Finsupp.single_le_iff.mpr hα)

theorem unfoldENNReal : MvPowerSeriesMonomialCondition :=
  summableMvPowerSeries_2 UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory.unfoldENNReal_3 UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory.unfoldENNReal_2

theorem unfoldENNReal_4 : MvPowerSeriesCoeffCondition_2 :=
  mvPowerSeriesCoeff_7 UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory.unfoldENNReal_3 UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory.eNNRealTsumLeTsum unfoldENNReal minMinPos

end

end UnlikelyIntersections.B.LtTopOfMulNeTopLeftTsumGeometricTheory
