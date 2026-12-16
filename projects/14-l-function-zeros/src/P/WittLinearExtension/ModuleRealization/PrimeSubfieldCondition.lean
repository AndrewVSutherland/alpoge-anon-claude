module

public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def PrimeSubfieldCondition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : WittVectorSubfieldCarrier p), ∃ t : ℕ → PrimeFieldClosure p,
  (p : WittVectorSubfieldCarrier p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c)

end ArtinLSeries.WittLinearExtension.ModuleRealization
