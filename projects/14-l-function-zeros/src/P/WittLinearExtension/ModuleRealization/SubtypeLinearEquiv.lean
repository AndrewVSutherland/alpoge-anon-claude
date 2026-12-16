module

public import P.WittLinearExtension.ModuleRealization.PrimeSubmoduleSubfieldCondition
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VectorModPow

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (VectorModPow stableGLModPow basisVec)

variable {p m : ℕ}

private lemma submoduleSubsetSpanMem_3 {k l : ℕ} (existsDenCast : k ≠ l) : (basisVec k : VectorModPow p m) ∈ hyp (1 : stableGLModPow p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 existsDenCast, rfl⟩

private lemma valueEqZero_405 {l : ℕ} {x : VectorModPow p m} (hx : x ∈ hyp (1 : stableGLModPow p m) l) : x l = 0 := by
  have hle : hyp (1 : stableGLModPow p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have existsDenCast : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [ArithmeticProofFramework.ResidueGeometry.column, basisVec, existsDenCast]
  simpa using hle hx

private lemma finsuppIdentity_47 {s : stableGLModPow p m} {i : ℕ} (hs : EquivSwapCondition s i) (k : ℕ) (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : VectorModPow p m) = c • basisVec k := by simp [basisVec]
  rw [hk, map_smul, hs k]
  simp [basisVec]

private lemma xIdentity_79 {s : stableGLModPow p m} {i : ℕ} (hs : EquivSwapCondition s i) {x : VectorModPow p m} (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0Impl : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [finsuppIdentity_47 hs, Equiv.swap_apply_of_ne_of_ne hk0Impl hki]

private lemma equivSwapApplyLeftEq_2 {g s : stableGLModPow p m} {i : ℕ} (hs : EquivSwapCondition s i) (hg0 : g.1 (basisVec 0) = basisVec 0)
    (hgi : g.1 (basisVec i) = basisVec i) (listHeightLog : valuationStrictBound g (hyp 1 0) = hyp 1 0) (hhi : valuationStrictBound g (hyp 1 i) = hyp 1 i) (k : ℕ) :
    s.1 (g.1 (basisVec k)) = g.1 (s.1 (basisVec k)) := by
  by_cases hk0Impl : k = 0
  · subst hk0Impl
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have hmem0 : g.1 (basisVec k) ∈ hyp (1 : stableGLModPow p m) 0 := by
    rw [← listHeightLog]; exact Submodule.mem_map_of_mem (submoduleSubsetSpanMem_3 hk0Impl)
  have hSubmoduleSubfieldEqBy : g.1 (basisVec k) ∈ hyp (1 : stableGLModPow p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (submoduleSubsetSpanMem_3 hki)
  rw [xIdentity_79 hs (valueEqZero_405 hmem0) (valueEqZero_405 hSubmoduleSubfieldEqBy), hs k,
    Equiv.swap_apply_of_ne_of_ne hk0Impl hki]

theorem subtypeLinearEquiv : PrimeSubgroupZModCondition := by
  intro p _ m g s i hs hg0 hgi listHeightLog hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : VectorModPow p m) = c • basisVec k := by simp [basisVec]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [equivSwapApplyLeftEq_2 hs hg0 hgi listHeightLog hhi k]

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
