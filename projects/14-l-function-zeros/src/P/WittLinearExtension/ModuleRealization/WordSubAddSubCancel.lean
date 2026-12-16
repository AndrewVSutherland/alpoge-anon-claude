module

public import P.WittLinearExtension.ModuleRealization.PrimeSubmoduleSubfieldCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

open Filter
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_12

theorem realZMODConditionV {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : IsUnitRealZMODConditionCarrier p} (huv : u.RealZMODCondition n v)
    (hvw : v.RealZMODCondition n w) : u.RealZMODCondition n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end PrimeSubfieldCondition_12

theorem wordInProof_3 : PrimeSubfieldCondition_12 := by
  intro subfieldInProof_129 hcardInProof_6 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := hcardInProof_6 p m w hw
  exact (subfieldInProof_129 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (PrimeSubfieldCondition_12.realZMODConditionV huw hc))

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
