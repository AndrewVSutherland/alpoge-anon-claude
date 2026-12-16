module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.WittLinearExtension.ModuleRealization.SubmoduleSubfieldSubfield
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension ArtinLSeries.WittLinearExtension.ModuleRealization
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow basisVec)

namespace ArithmeticAllDegreesFormCondition_44

theorem finsuppIdentity_51 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : VectorModPow p m) = a • basisVec k := by
  simp [basisVec, Finsupp.smul_single]

end ArithmeticAllDegreesFormCondition_44

open ArithmeticAllDegreesFormCondition_16 ArithmeticAllDegreesFormCondition_44 in
theorem supportToList : ArithmeticAllDegreesFormCondition_44 := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => submoduleSubfieldSubfield_3 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, submoduleSubfieldSubfield_3, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, finsuppIdentity_51 l _⟩
  · intro l
    rw [flatMapEqSum, Finset.sum_map_toList w.support fun i => wittVectorTeichmuller (submoduleSubfieldSubfield_3 (m := m) i (t i) (m + 1))]
    simp only [finsuppSingle_11 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
