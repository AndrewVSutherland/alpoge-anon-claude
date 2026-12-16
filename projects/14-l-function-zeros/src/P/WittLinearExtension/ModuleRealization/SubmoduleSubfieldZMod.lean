module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

open Filter
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace PrimeSubgroupZModCondition_3

def submoduleSubfieldZMod_5 (p m i : ℕ) : VectorModPow p m ≃ₗ[ZMod (p ^ (m + 1))] VectorModPow p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem equivIdentity_19 (p m i l : ℕ) : submoduleSubfieldZMod_5 p m i (basisVec l) = basisVec (Equiv.swap 0 i l) := by
  simp [submoduleSubfieldZMod_5, basisVec]

theorem subgroupZModMembership_2 (p m i : ℕ) : submoduleSubfieldZMod_5 p m i ∈ stableGLModPow p m := by
  show ∀ᶠ n in atTop, submoduleSubfieldZMod_5 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := equivIdentity_19 p m i n
  simpa [basisVec, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end PrimeSubgroupZModCondition_3

open PrimeSubgroupZModCondition_3 in
theorem equivIdentity_8 : PrimeSubgroupZModCondition_3 := fun p _ m i =>
  ⟨⟨submoduleSubfieldZMod_5 p m i, subgroupZModMembership_2 p m i⟩, fun l => equivIdentity_19 p m i l⟩

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
