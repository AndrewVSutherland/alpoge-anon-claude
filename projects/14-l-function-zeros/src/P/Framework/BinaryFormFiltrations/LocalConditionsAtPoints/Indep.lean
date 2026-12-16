module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
public import P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), SubmoduleSystem.GeneratedBy 𝒰 ι S → SubmoduleSystem.GeneratedBy 𝒰' κ T →
    FiniteMassSubmoduleSystem.rank (M := M) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : Data M k)
    (hE : ∀ v a, SubmoduleSystem.GeneratedBy 𝒰 Unit ((E.z v).step a)) (hEImpl : ∀ v a, SubmoduleSystem.GeneratedBy 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.saturatedFiltration.fiber p = E.saturatedFiltration.fiber p ⊞₂ E'.saturatedFiltration.fiber p := by
  let D : Data M k := ⟨E''.g, E''.det, E''.pairwise_point_ne, E''.z, fun v => E.R v + E'.R v,
    fun v => by rw [hz v]; exact (E.int v).box (E'.int v)⟩
  have hs : KroneckerWordTheory.UltrafilterTendstoTendstoCharZero 𝒰 𝒰' E E' D :=
    { prod := fun _ _ _ _ S T hS hT => h S T hS hT, word := hE, submoduleSystemStep_2 := hEImpl, g' := hg.1, g'' := hg.2,
      z := hz, R := fun _ => rfl }
  simpa [hs.add hp] using natAbsIdentity_4 D E'' (.refl _) 0 (fun _ => ⟨1, by simp [D]⟩) (fun _ => by simp [D])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
end BinaryForms
end ArithmeticProofFramework
