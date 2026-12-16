module

public import P.WittLinearExtension.ModuleRealization.SubmoduleZModCondition
public import P.WittLinearExtension.TeichmullerFibres.HyPos
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace ArithmeticAllDegreesFormCondition_34

theorem locIdentity_4 {Γ : Type} (a b : subgroupEquiv) (Z : MixedSampleSpace → Γ) : moveVar (a * b) Z = moveVar a (moveVar b Z) := by
  rfl

theorem eIdentity {Γ : Type} (a : subgroupEquiv) (Z : MixedSampleSpace → Γ) : moveVar a⁻¹ (moveVar a Z) = Z := by
  rw [← locIdentity_4, inv_mul_cancel]
  rfl

end ArithmeticAllDegreesFormCondition_34

open ArithmeticAllDegreesFormCondition_34 in
theorem lamKey : ArithmeticAllDegreesFormCondition_34 := by
  intro indepInProof_39 p _ _ W _ D S U lam m hU hUI hok R h h' g v j hv0Impl hvu hj hg0 hgh hAevalIdentity_4
  have key := indepInProof_39 hyPos p W D S U lam m hU hUI hok (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val hv0Impl hvu hj hg0 hgh (fun l hl => by rw [locIdentity_4, hAevalIdentity_4 l hl, eIdentity])
  rw [← key, smul_smul, mul_inv_cancel_left]

end ArtinLSeries.WittLinearExtension.ModuleRealization
