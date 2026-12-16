module

public import P.Framework.SubmoduleSystems.L2Filtrations.AevalEqRange

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {ι : Type*} [DecidableEq ι]

def FilterCondition_2 (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i

omit [DecidableEq ι] in
theorem FilterCondition_2.disjointUnionImpl {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : FilterCondition_2 g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.image f).bddBelow
  simpa [Finset.filter_true_of_mem fun i hi => hc (Finset.mem_image_of_mem f hi)] using h c

theorem FilterCondition_2.insertUpdate {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : FilterCondition_2 g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    FilterCondition_2 g f (insert a P) (Function.update m a (g (insert a P) - g P)) := by
  intro c
  by_cases hc : c ≤ f a
  · rw [Finset.filter_true_of_mem fun i hi =>
      (Finset.mem_insert.1 hi).elim (· ▸ hc) fun hi => hc.trans (least i hi),
      Finset.sum_insert ha, Function.update_self, Finset.sum_update_of_notMem ha, h.disjointUnionImpl]
    ring
  · simp only [Finset.filter_insert, hc, ↓reduceIte]
    rw [h c, Finset.sum_update_of_notMem fun hi => ha (Finset.mem_filter.1 hi).1]

theorem logPos_6 {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) :
    ∃ m, FilterCondition_2 g f P m := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hNeInProof
    · exact ⟨0, fun c => by simp [h0]⟩
    obtain ⟨a, ha, hminImpl⟩ := P.exists_min_image f hNeInProof
    obtain ⟨m, hm⟩ := ih (P.erase a) (Finset.erase_ssubset ha)
    have hw := hm.insertUpdate (Finset.notMem_erase a P) fun i hi => hminImpl i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    exact ⟨_, hw⟩

private theorem isUpperSetErase [PartialOrder ι] {f : ι → ℝ} (hf : StrictMono f)
    {P D : Finset ι} (hD : IsUpperSet (D : Set ι)) (polynomialInProof_117 : D ⊆ P) {a : ι}
    (hminImpl : ∀ i ∈ P, f a ≤ f i) : IsUpperSet ((D.erase a : Finset ι) : Set ι) := by
  intro x y hxy hx
  rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
  refine ⟨?_, hD hxy hx.2⟩
  rintro rfl
  exact lt_irrefl _ ((hf (lt_of_le_of_ne hxy hx.1)).trans_le (hminImpl x (polynomialInProof_117 hx.2)))

theorem sumBound_119 [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, FilterCondition_2 g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hNeInProof
    · refine ⟨0, fun c => by simp [h0], fun D hD _ => ?_⟩
      simp [Finset.subset_empty.1 hD, h0]
    obtain ⟨a, ha, hminImpl⟩ := P.exists_min_image f hNeInProof
    have hPa := isUpperSetErase hf hP subset_rfl hminImpl
    obtain ⟨m, hm, hle⟩ := ih (P.erase a) (Finset.erase_ssubset ha) hPa
    have hw := hm.insertUpdate (Finset.notMem_erase a P) fun i hi => hminImpl i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    refine ⟨_, hw, fun D polynomialInProof_117 hD => ?_⟩
    by_cases hPowBound_85 : a ∈ D
    · have key := sup D (P.erase a) hD hPa
      rw [Finset.union_erase_of_mem hPowBound_85, Finset.union_eq_right.2 polynomialInProof_117, Finset.inter_erase,
        Finset.inter_eq_left.2 polynomialInProof_117] at key
      have h1 := hle (D.erase a) (Finset.erase_subset_erase a polynomialInProof_117)
        (isUpperSetErase hf hD polynomialInProof_117 hminImpl)
      rw [← Finset.add_sum_erase D _ hPowBound_85, Function.update_self,
        Finset.sum_update_of_notMem (Finset.notMem_erase a D)]
      linarith
    · rw [Finset.sum_update_of_notMem hPowBound_85]
      exact hle D (Finset.subset_erase.2 ⟨polynomialInProof_117, hPowBound_85⟩) hD

variable [Fintype ι]

def univFilter_25 (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem univFilterEqSum_2 (m f : ι → ℝ) :
    univFilter_25 (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i * aevalEqRange (f i) a := by
  funext a
  by_cases h : a ≤ 0 <;>
    simp [univFilter_25, aevalEqRange, h, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite]

omit [DecidableEq ι] in
theorem integrableGtSum (m f : ι → ℝ) : Integrable (univFilter_25 (fun D => ∑ i ∈ D, m i) f) := by
  rw [univFilterEqSum_2]
  exact integrable_finsetSum _ fun i _ => (integrableGtVolume (f i)).const_mul (m i)

omit [DecidableEq ι] in
theorem univFilterEqSum (m f : ι → ℝ) :
    ∫ a, univFilter_25 (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  simp only [univFilterEqSum_2]
  rw [integral_finsetSum _ fun i _ => (integrableGtVolume (f i)).const_mul (m i)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, ioiEqPow]

omit [DecidableEq ι] in
theorem FilterCondition_2.univFilterIdentity_3 {g : Finset ι → ℝ} {f m : ι → ℝ} (h : FilterCondition_2 g f Finset.univ m) :
    univFilter_25 g f = univFilter_25 (fun D => ∑ i ∈ D, m i) f := by
  funext a
  simp only [univFilter_25, h a, h.disjointUnionImpl]

theorem integrableUnivFilter {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (univFilter_25 g f) := by
  obtain ⟨m, hm⟩ := logPos_6 h0 f Finset.univ
  rw [hm.univFilterIdentity_3]
  exact integrableGtSum m f

private theorem univFilterBound_5 [PartialOrder ι] {g : Finset ι → ℝ} {f F m : ι → ℝ} (hf : Monotone f)
    (hw : FilterCondition_2 g F Finset.univ m)
    (hle : ∀ D ⊆ Finset.univ, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i) (a : ℝ) :
    univFilter_25 g f a ≤ univFilter_25 (fun D => ∑ i ∈ D, m i) f a := by
  have := hle (Finset.univ.filter fun i => a ≤ f i) (Finset.subset_univ _)
    fun x y hxy hx => by simp_all; exact hx.trans (hf hxy)
  simp only [univFilter_25, hw.disjointUnionImpl]
  split_ifs <;> linarith

theorem univFilterBound [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f')
    (strict : StrictMono fun i => f i + f' i) :
    (∫ a, univFilter_25 g f a) + ∫ a, univFilter_25 g f' a ≤ ∫ a, univFilter_25 g (fun i => f i + f' i) a := by
  obtain ⟨m, hw, hle⟩ := sumBound_119 h0 sup strict Finset.univ (by simp [isUpperSet_univ])
  have i1Impl := integral_mono (integrableUnivFilter h0 f) (integrableGtSum m f) (univFilterBound_5 hf hw hle)
  have i2Impl := integral_mono (integrableUnivFilter h0 f') (integrableGtSum m f') (univFilterBound_5 hf' hw hle)
  rw [univFilterEqSum] at i1Impl i2Impl
  rw [hw.univFilterIdentity_3, univFilterEqSum]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
