module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinLSeries.LocalResolutionData.NatCastZmodValPropTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ArithmeticProofFramework.ResidueGeometry

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {K : Set X}

theorem spanIdentity_165 (h : SmulBoxMatrixInfixlData K) {α : Type} [Fintype α] (u : Option α → X) (hu : ∀ i, u i ∈ K) :
    boxSum Finset.univ u = u none ⊞₂ boxSum Finset.univ fun a => u (some a) := by
  classical
  have hU : (Finset.univ : Finset (Option α)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  have hn : none ∉ (Finset.univ : Finset α).map Function.Embedding.some := by simp
  rw [hU, spanIdentity_4 h hn (fun i _ => hu i),
    IndepIsDenseTheory.spanIdentity_7 h Function.Embedding.some (fun i _ => hu _)]
  rfl

theorem spanIdentity_82 (h : SmulBoxMatrixInfixlData K) {ι : Type} [Fintype ι] (u : Option (Option ι) → X)
    (hu : ∀ i, u i ∈ K) :
    boxSum Finset.univ u = u none ⊞₂ u (some none) ⊞₂ boxSum Finset.univ fun z => u (some (some z)) := by
  rw [spanIdentity_165 h u hu, spanIdentity_165 h (fun a => u (some a)) (fun a => hu _),
    SmulBoxMatrixInfixlData.elimInProof h (hu _) (hu _) (ZeroFreeHalfPlane.spanMemK h _ fun i _ => hu _)]

end ArtinLSeries.LocalResolutionData.NatCastZmodValPropTheory

end
