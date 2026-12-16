module
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.GaloisReductionEstimates.EquivariantFamilies.ComapSubmodule
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.MeanFixTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

theorem famIdentity_4 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ}
    [∀ α, NeZero (q α)] (N : ℕ) {a : τ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α))
    (X : MixedSampleSpace → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : IsUniformLocal X) :
    (FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o i α => X o (α, i)) =
      w.spanUniv_7 N J (fun k ω => X ω k) := by
  obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : τ × Fin N, IsPolarToInvariants ((J k.1).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun ω => X ω k) ∧
      IsFixedByStabilizer (fun ω => X ω k) ((J k.1).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun ω => X ω k) := fun k =>
    ⟨matrixCondition_4 w.A.prod ((J k.1).toNeZeroSubmoduleZModDigitsData.toFamImpl.mean _ (hU k)), (J k.1).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hI hx
  have hp := hK.spanIdentity_15 hmem
  have hc := hK.spanIdentity_33 (s := Finset.univ) (t := Finset.univ)
    (u := fun (α : τ) (i : Fin N) => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun ω => X ω (α, i))
    (fun α _ i _ => hmem (α, i))
  exact (hp.trans hc).symm

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.MeanFixTheory_2

end
