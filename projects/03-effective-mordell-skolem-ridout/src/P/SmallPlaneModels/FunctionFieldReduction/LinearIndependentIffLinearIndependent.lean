module
public import P.SmallPlaneModels.FunctionFieldReduction.GenusIdentityEqTopIff

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}

theorem algebraMapLeSum {M ι : Type} [Field M] [Algebra M L] {u : ι → L} (hu : ∀ i, u i ∈ R.W)
    (h : ∀ (s : Finset ι) (c : ι → M), ∑ i ∈ s, R.existsPresheafStalk (algebraMap M L (c i)) * R.existsPresheafStalk (u i) = 0 →
      ∀ i ∈ s, R.existsPresheafStalk (algebraMap M L (c i)) = 0)
    (s : Finset ι) (c : ι → M) {i : ι} (hi : i ∈ s) :
    R.valuationValueGroup (algebraMap M L (c i)) ≤ R.valuationValueGroup (∑ j ∈ s, c j • u j) := by
  classical
  obtain ⟨i0, hi0Impl, hmax⟩ := s.exists_max_image (fun j => R.valuationValueGroup (algebraMap M L (c j))) ⟨i, hi⟩
  refine (hmax i hi).trans ?_
  by_cases h0 : c i0 = 0
  · simp [h0]
  have hv0Impl : 0 < R.valuationValueGroup (algebraMap M L (c i0)) := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff, map_eq_zero]
    exact h0
  by_contra hlt
  rw [not_le] at hlt
  set a : ι → M := fun j => c j / c i0 with mvPowerSeriesSlice
  have hva : ∀ j, R.valuationValueGroup (algebraMap M L (a j)) =
      R.valuationValueGroup (algebraMap M L (c j)) / R.valuationValueGroup (algebraMap M L (c i0)) := by
    intro j
    simp only [mvPowerSeriesSlice, map_div₀]
  have haW : ∀ j ∈ s, algebraMap M L (a j) ∈ R.W := by
    intro j hj
    rw [iffValuationLeOneIff, hva j, div_le_one₀ hv0Impl]
    exact hmax j hj
  have hS : ∑ j ∈ s, c j • u j = c i0 • ∑ j ∈ s, a j • u j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, mvPowerSeriesSlice, mul_div_cancel₀ _ h0]
  have hlt' : R.valuationValueGroup (∑ j ∈ s, a j • u j) < 1 := by
    rw [hS, Algebra.smul_def, map_mul] at hlt
    have := hlt
    rw [← mul_one (R.valuationValueGroup (algebraMap M L (c i0))), mul_assoc, one_mul] at this
    exact (mul_lt_mul_iff_right₀ hv0Impl).mp this
  have hmem : ∀ j ∈ s, a j • u j ∈ R.W := fun j hj => by
    rw [Algebra.smul_def]
    exact mul_mem (haW j hj) (hu j)
  have hRootsEqSum : ∑ j ∈ s, a j • u j ∈ R.W := R.W.sum_mem hmem
  have hres : ∑ j ∈ s, R.existsPresheafStalk (algebraMap M L (a j)) * R.existsPresheafStalk (u j) = 0 := by
    rw [← (residueIff hRootsEqSum).mpr hlt', sumIdentity_50 hmem]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Algebra.smul_def, huHcardIdentity_2 (haW j hj) (hu j)]
  have := h s a hres i0 hi0Impl
  simp [mvPowerSeriesSlice, div_self h0] at this

variable {ι : Type} {u : ι → L}

theorem UnivSupCondition_3.valuationEqOne_10 (hu : R.UnivSupCondition_3 u) (i : ι) : R.valuationValueGroup (u i) = 1 :=
  isLocalRingIff.mp (hu.linearIndependent.ne_zero i)

theorem UnivSupCondition_3.algebraMapLeAeval (hu : R.UnivSupCondition_3 u) (s : Finset ι) (c : ι → k) {i : ι}
    (hi : i ∈ s) : R.valuationValueGroup (algebraMap k L (c i)) ≤ R.valuationValueGroup (∑ j ∈ s, c j • u j) := by
  refine algebraMapLeSum hu.mem (fun t d hd j hj => ?_) s c hi
  simp only [algebraMapIdentity_78, ← Algebra.smul_def] at hd ⊢
  rw [linearIndependent_iff'.mp hu.linearIndependent t (fun j => R.cardFactorial_5 (d j)) hd j hj, map_zero]

theorem UnivSupCondition_3.sumIff_2 (hu : R.UnivSupCondition_3 u) (s : Finset ι) (c : ι → k) :
    ∑ j ∈ s, c j • u j ∈ R.W ↔ ∀ i ∈ s, c i ∈ R.valuationSubringInProof_11 := by
  constructor
  · intro h i hi
    rw [ValuationSubring.mem_comap, iffValuationLeOneIff]
    exact (hu.algebraMapLeAeval s c hi).trans (iffValuationLeOneIff.mp h)
  · intro h
    exact R.W.sum_mem fun j hj => (algebraMapEqMul (h j hj) (hu.mem j)).1

theorem UnivSupCondition_3.sumEqAlgebraMap_4 (hu : R.UnivSupCondition_3 u) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k) : ∃ i ∈ s, R.valuationValueGroup (∑ j ∈ s, c j • u j) = R.valuationValueGroup (algebraMap k L (c i)) := by
  obtain ⟨i0, hi0Impl, hmax⟩ := s.exists_max_image (fun j => R.valuationValueGroup (algebraMap k L (c j))) hs
  refine ⟨i0, hi0Impl, le_antisymm ?_ (hu.algebraMapLeAeval s c hi0Impl)⟩
  refine Valuation.map_sum_le _ fun j hj => ?_
  rw [Algebra.smul_def, map_mul, hu.valuationEqOne_10, mul_one]
  exact hmax j hj

theorem UnivSupCondition_3.linearIndependentInProof_16 (hu : R.UnivSupCondition_3 u) : LinearIndependent k u := by
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  have := hu.algebraMapLeAeval s g hi
  rw [hg, map_zero, le_zero_iff, Valuation.zero_iff] at this
  exact (FaithfulSMul.algebraMap_injective k L) (by rw [this, map_zero])

theorem UnivSupCondition_3.comp {κ : Type} (hu : R.UnivSupCondition_3 u) {e : κ → ι} (he : Function.Injective e) :
    R.UnivSupCondition_3 (u ∘ e) :=
  ⟨fun i => hu.mem (e i), hu.linearIndependent.comp e he⟩

theorem UnivSupCondition_3.submoduleIdentity_102 (hu : R.UnivSupCondition_3 u) :
    R.submoduleCardFactorial (Submodule.span k (Set.range u)) =
      Submodule.span cardFactorial (Set.range fun i => R.existsPresheafStalk (u i)) := by
  classical
  apply le_antisymm
  · rw [iffSubmoduleSpanLe_3]
    intro f hf
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    by_cases hW : (c.sum fun i a => a • u i) ∈ R.W
    · have hc := (hu.sumIff_2 c.support c).mp hW
      have hmem : ∀ j ∈ c.support, c j • u j ∈ R.W := fun j hj => (algebraMapEqMul (hc j hj) (hu.mem j)).1
      rw [Finsupp.sum, sumIdentity_50 hmem]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [(algebraMapEqMul (hc j hj) (hu.mem j)).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [valueEqZero_116 hW]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact iffSubmoduleSubsetSpan_2.mpr ⟨u i, Submodule.subset_span ⟨i, rfl⟩, hu.mem i, rfl⟩

theorem powGt_40 {x : L} (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) :
    R.UnivSupCondition_3 fun i : ℕ => x ^ i := by
  have hxW : x ∈ R.W := iffValuationLeOneIff.mpr (oneIdentity_37 hx).le
  refine ⟨fun i => pow_mem hxW i, ?_⟩
  simp only [powIdentity_31]
  have hinj : LinearMap.ker (aeval (R := cardFactorial) (R.existsPresheafStalk x)).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx)
  have := (Polynomial.basisMonomials cardFactorial).linearIndependent.map' _ hinj
  convert this using 1
  ext i
  simp

theorem transcendentalInProof {x : L} (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) : Transcendental k x := by
  have hli := (powGt_40 (R := R) hx).linearIndependentInProof_16
  refine transcendental_iff.mpr fun p hp => ?_
  rw [aeval_eq_sum_range] at hp
  have h0 := linearIndependent_iff'.mp hli _ (fun i => p.coeff i) hp
  ext n
  rw [coeff_zero]
  by_cases hn : n ≤ p.natDegree
  · exact h0 n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · exact coeff_eq_zero_of_natDegree_lt (not_le.mp hn)

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
