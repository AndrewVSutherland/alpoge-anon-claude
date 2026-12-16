module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.Spec
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective

@[expose] public section

noncomputable section
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem surjectiveHZ {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsUniformLocal Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : IsUniformLocal Z' := by
  choose g hg using hZImpl.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact LevelLift.equivOfBijective hZImpl ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3

end
