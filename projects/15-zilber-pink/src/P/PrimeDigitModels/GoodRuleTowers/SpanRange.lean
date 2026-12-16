module

public import P.PrimeDigitModels.GoodRuleTowers.SpanRangeIndicatorBase
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def indicatorBaseLow (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
def indicatorBase_4 (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, windowIndicator η l

theorem constMeasure : IsBoundedWeight p 0 := IsBoundedWeight.const 0
theorem constIndicatorBase : IsBoundedWeight p 1 := IsBoundedWeight.const 1
theorem sumMembership_2 {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0}
    (h : ∀ i ∈ s, IsBoundedWeight p (γ i)) :
    IsBoundedWeight p (∑ i ∈ s, γ i) :=
  Finset.sum_induction _ (IsBoundedWeight p) (fun _ _ => IsBoundedWeight.add) constMeasure h
theorem lowInProof_2 (l : ℝ) (j i : ℕ) : IsBoundedWeight p (indicatorBaseLow η l j i) := by
  unfold indicatorBaseLow
  split_ifs
  exacts [indicatorBase_2 η l, constMeasure]
theorem indicatorBase_3 : IsBoundedWeight p (indicatorBase_4 η Λ) :=
  constIndicatorBase.intermediateFieldGt (sumMembership_2 (p := p) fun l _ => indicatorBase_2 η l).1
theorem mulIdentity_298 (l μ : ℝ) : windowIndicator η l μ * windowIndicator η l μ = windowIndicator η l μ := by
  by_cases h : μ ∈ window η l <;> simp [windowIndicator, h]
theorem indicatorBaseEqZero_2 {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : windowIndicator η l μ * indicatorBase_4 η Λ μ = 0 := by
  by_cases h : μ ∈ window η l
  · simpa [windowIndicator, indicatorBase_4, h, tsub_eq_zero_iff_le] using
      Finset.single_le_sum (f := (windowIndicator η · μ)) (fun _ _ => zero_le) hl
  · simp [windowIndicator, h]
section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l')
include hd
theorem lIdentity_2 {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ window η l)
    (hμ' : μ ∈ window η l') : l = l' :=
  le_antisymm (not_lt.1 fun e => lt_asymm (hμ'.2.trans_le (hd l' hl' l hl e)) hμ.1)
    (not_lt.1 fun e => lt_asymm (hμ.2.trans_le (hd l hl l' hl' e)) hμ'.1)
theorem indicatorBaseEqZero_3 {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) :
    windowIndicator η l μ * windowIndicator η l' μ = 0 := by
  by_cases h : μ ∈ window η l
  · have h' : μ ∉ window η l' := fun h' => e (lIdentity_2 hd hl hl' h h')
    simp [windowIndicator, h']
  · simp [windowIndicator, h]
theorem indicatorBaseEqOne_2 : ∑ l ∈ Λ, windowIndicator η l + indicatorBase_4 η Λ = 1 :=
  add_tsub_cancel_of_le fun μ => by
    by_cases hex : ∃ l ∈ Λ, μ ∈ window η l
    · obtain ⟨l, hl, hμ⟩ := hex
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
        simpa [windowIndicator, hμ] using indicatorBaseEqZero_3 hd hl hl' e.symm μ]
      simp [windowIndicator, hμ]
    · rw [Finset.sum_apply, Finset.sum_eq_zero fun l hl => by
        simpa [windowIndicator] using fun h => hex ⟨l, hl, h⟩]
      exact zero_le
end Disjoint

theorem zModGt {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) : IsUniformLocal fun ω (q : σ × Fin n) => digitAt p q.2 (E q.1 ω) :=
  hE.comp (uniqueApplySymmApply (((Equiv.refl σ).arrowCongr (.ofBijective _ (bijectiveGtZMod n))).trans
    (Equiv.curry _ _ _).symm))
variable (D) in
def spanRange_7 (E : MixedSampleSpace → ZMod (p ^ n)) : Set W.M.F :=
  {y | ∃ γ, (∀ i, IsBoundedWeight p (γ i)) ∧ y = digitFiltration D n γ E}

theorem spanRangeIdentity_23 : spanRangeIndicatorBase_2 D n η Λ = digitFiltration D n fun _ => indicatorBase_4 η Λ := rfl
theorem spanIdentityMemRangeEq {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : MixedSampleSpace → ZMod (p ^ n)) :
    digitFiltration D n γ E = digitFiltration D n γ' E :=
  spanIdentity fun i hi => by rw [h i (Finset.mem_range.1 hi)]
variable [W.IsDense] {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E)
include hE
theorem spanRangeIdentity_10 {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsBoundedWeight p (γ i)) (c : ℝ≥0) :
    digitFiltration D n (c • γ) E = c • digitFiltration D n γ E :=
  (spanRangeIdentity h h c hE).2.1
theorem valueEqZero_78 : digitFiltration D n 0 E = 0 := by
  simpa [RadialMetricAction.valueEqZero_3] using spanRangeIdentity_10 (D := D) hE (fun _ => constMeasure) 0
theorem spanRange_9 : SmulBoxMatrixInfixlData (spanRange_7 D E) := by
  obtain ⟨𝒦, spanInProof_19, mem, -⟩ :=
    D.flat (E := fun i : Fin n => digitAt p i ∘ E)
      (hE.comp (uniqueApplySymmApply (.ofBijective _ (bijectiveGtZMod n))))
  refine spanInProof_19.elimCone ⟨⟨0, fun _ => constMeasure, (valueEqZero_78 hE).symm⟩, ?_, ?_⟩ ?_
  · rintro a _ ⟨γ, hγ, rfl⟩
    exact ⟨a • γ, fun i => (hγ i).smul a, (spanRangeIdentity_10 hE hγ a).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (spanRangeIdentity hγ hγ' 0 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact spanInProof_19.spanMembership fun i hi => mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
theorem spanEqSpanRange {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, IsBoundedWeight p (γ q i)) :
    boxSum s (fun q => digitFiltration D n (γ q) E) = digitFiltration D n (∑ q ∈ s, γ q) E := by
  classical
  have hf := spanRange_9 (D := D) hE
  induction s using Finset.induction_on with
  | empty => simpa using (valueEqZero_78 (D := D) hE).symm
  | insert a s ha ih =>
    have hs : ∀ i, IsBoundedWeight p ((∑ q ∈ s, γ q) i) := fun i => by
      rw [Finset.sum_apply]; exact sumMembership_2 fun q _ => h q i
    rw [spanIdentity_4 hf ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha]
    exact ((spanRangeIdentity (h a) hs 0 hE).1).symm
theorem matrixEqMin_2 {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) :
    conePairing (digitFiltration D n (indicatorBaseLow η l j) E) (digitFiltration D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((windowIndicator η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(spanRangeIdentity (D := D) (fun i => lowInProof_2 l j i) hγ 0 hE).2.2,
    ← Finset.sum_subset (Finset.range_mono hj)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [indicatorBaseLow, Finset.mem_range.1 hi]
  · intro i _ hi
    simp [indicatorBaseLow, Finset.mem_range.not.1 hi]
omit hE in
theorem indicatorBaseIdentity {l : ℝ} (h : IsAdmissibleWindow p η l) : ∫ μ, (windowIndicator η l μ : ℝ) ∂D.m = windowMass η := by
  rw [D.measureIdentity_2 (le_trans (by norm_num) h.seven_le)]
  exact h.indicatorBaseIdentity.1
theorem matrixEqMul_9 {l : ℝ} (h : IsAdmissibleWindow p η l) {j : ℕ} (hj : j ≤ n) :
    conePairing (digitFiltration D n (indicatorBaseLow η l j) E) (entropyFiltration W E) = j * windowMass η := by
  rw [← spanRangeIdentity_2 (D := D) hE, matrixEqMin_2 (D := D) hE hj fun _ => constIndicatorBase]
  simp [indicatorBaseIdentity h]
theorem matrixEqMul_23 {l : ℝ} (h : IsAdmissibleWindow p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    conePairing (digitFiltration D n (indicatorBaseLow η l j) E) (digitFiltration D n (indicatorBaseLow η l j') E) = j * windowMass η := by
  rw [matrixEqMin_2 (D := D) hE (hj.trans hj') fun i => lowInProof_2 l j' i,
    Finset.sum_eq_card_nsmul (b := windowMass η) fun i hi => ?_]
  · simp
  simp only [indicatorBaseLow, if_pos ((Finset.mem_range.1 hi).trans_le hj), mulIdentity_298, indicatorBaseIdentity h]
theorem matrixEqZero_25 {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    conePairing (digitFiltration D n (indicatorBaseLow η l j) E) (spanRangeIndicatorBase_2 D n η Λ E) = 0 := by
  rw [spanRangeIdentity_23, matrixEqMin_2 (D := D) hE hj fun _ => indicatorBase_3]
  simp [indicatorBaseEqZero_2 hl]
theorem matrixEqMin_3 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ)
    (hl' : l' ∈ Λ) (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    conePairing (digitFiltration D n (indicatorBaseLow η l j) E) (digitFiltration D n (indicatorBaseLow η l' j') E) = 0 := by
  rw [matrixEqMin_2 (D := D) hE hj fun i => lowInProof_2 l' j' i]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold indicatorBaseLow
  split_ifs <;> simp [indicatorBaseEqZero_3 hd hl hl' e]
theorem spanIdentity_53 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') :
    boxSum Finset.univ (fun l : Λ => digitFiltration D n (indicatorBaseLow η l n) E) ⊞₂ spanRangeIndicatorBase_2 D n η Λ E = entropyFiltration W E := by
  rw [spanEqSpanRange (D := D) hE _ fun q : Λ => lowInProof_2 (η := η) q n, spanRangeIdentity_23,
    ← (spanRangeIdentity (D := D) ?_ (fun _ => indicatorBase_3) 0 hE).1, ← spanRangeIdentity_2 (D := D) hE]
  · refine spanIdentityMemRangeEq (fun i hi => ?_) E
    simp only [Pi.add_apply, Finset.sum_apply, indicatorBaseLow, if_pos hi, Finset.sum_coe_sort Λ (windowIndicator η)]
    exact indicatorBaseEqOne_2 hd
  · exact fun i => by rw [Finset.sum_apply]; exact sumMembership_2 fun q _ => lowInProof_2 _ _ _
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory
