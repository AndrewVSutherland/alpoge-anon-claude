import P.SiegelModularVarieties.UniformizingMaps.MapsToBlocks
import P.SiegelModularVarieties.UniformizingMaps.ElimCompInlInrFderivPi
import P.SiegelModularVarieties.PureShimuraAssembly.AddBoundSubring
import P.SiegelModularVarieties.SiegelSpaceAction.MulIdentityOfReal
import P.SiegelModularVarieties.SiegelSpaceAction.SymOfApply
import P.SiegelModularVarieties.SiegelSpaceAction.ArithmeticActionSym
import P.SiegelModularVarieties.SiegelSpaceAction.SymPosDef
import P.SiegelModularVarieties.SiegelSpaceAction.IdealConditionHopen
import P.SiegelModularVarieties.UniformizingMaps.LowSubmodule
import P.SiegelModularVarieties.UniformizingMaps.MvPolynomial

set_option autoImplicit false
namespace MixedShimura.A
open SiegelModularVarieties.SequenceOfBlowupsCondition
theorem finValuation (x : LieCanonicalHeightsAddBoundGraphData) : Jb :=
  have hValuationSubringGtPowerSeries := symPosDef hfInProof mulIdentityOfReal symOfApply
  ⟨mulIdentityOfReal, arithmeticActionSym hfInProof, hValuationSubringGtPowerSeries, OptimalSubvarieties.UniformizingMaps.subringInProof_36.submoduleSym_2 hfInProof mulIdentityOfReal hValuationSubringGtPowerSeries (idealConditionHopen hfInProof mulIdentityOfReal hValuationSubringGtPowerSeries),
    OptimalSubvarieties.UniformizingMaps.lowSubmodule mulIdentityOfReal symOfApply hValuationSubringGtPowerSeries huPairIdentity, PureShimura.AutomorphicForms.P.addBoundSubring x.cone x.ch x.aut x.hc x.subringInProof_26 x.lv⟩
theorem finValuationAtlas (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) : BaseSubmonoidMatrixCondition := fullGam a x (finValuation x)
theorem finValuationAtlas_2 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (atlas : OptimalSubvarieties.UniformizingMaps.SymCondition) (en : OptimalSubvarieties.UniformizingMaps.SubfieldAddSubmonoidCondition) (l1 : LieMinpolyIdentityCondition) (expLeNorm : IsOpenIsConnectedCondition_2) (logLeMul : SubgroupZModMinpolyIdentityCondition) : BaseMetricCondition :=
  infinitePlaceInProof_16 a x (finValuation x) atlas en l1 expLeNorm logLeMul (finValuationAtlas a x)
end MixedShimura.A
