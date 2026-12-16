module

public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem submoduleSystemSSup {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, SubmoduleSystem.GeneratedBy 𝒰 ι A) :
    SubmoduleSystem.GeneratedBy 𝒰 ι (sSup s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.sup_id_eq_sSup]
  exact Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) fun A hA => h A hA
theorem submoduleSystemSInf {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, SubmoduleSystem.GeneratedBy 𝒰 ι A) :
    SubmoduleSystem.GeneratedBy 𝒰 ι (sInf s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.inf_id_eq_sInf]
  exact Finset.inf_induction (SubmoduleSystem.GeneratedBy.top ι) (fun _ a _ b => a.inf b) fun A hA => h A hA
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
