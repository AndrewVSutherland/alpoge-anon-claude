module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Right
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem hIIndep {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : MixedSampleSpace → Γ} {T' : MixedSampleSpace → Δ}
    (hT : IsUniformLocal (pairVariables T T')) {A B : Set h.W.M.F} (hA : ∀ y ∈ A, IsFixedByStabilizer T y) (hB : ∀ z ∈ B, IsFixedByStabilizer T' z) :
    OrderDualCondition h A B := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := DependsOnIndATheory.pairwiseGtDisjoint (IsDenseEqvTheory_2.indepInProof_6 hT)
  exact ⟨g, I, I', hd, fun y hy => ((hA y hy).smul g).renamingZIdentity hI, fun z hz => ((hB z hz).smul g).renamingZIdentity hI'⟩

end ArtinLSeries.LamDenseIsDenseLamData
