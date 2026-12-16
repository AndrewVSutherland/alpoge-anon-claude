module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.Framework.PointHyperplaneModels.ModelAxioms.Isomorphic
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}

theorem matrixEqZero_43 (h : Indep Z Z') {x u : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x) (hu : IsFixedByStabilizer Z' u) :
    conePairing x u = 0 := by
  have := LevelLift.matrixIdentity_27 h hN hx ((submoduleMatrixIsClosed Z').1.zero) hu
  rwa [boxEqTop, matrixEqZero_2] at this

theorem boxMatrixEq_2 (h : Indep Z Z') {x y z : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y)
    (hz : IsFixedByStabilizer Z' z) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxz := matrixEqZero_43 h hN hx hz
  have hxy := matrixEqZero_43 h hN hx hy
  have hBoxIdentity_13 := matrixEqZero_43 h hN hx ((submoduleMatrixIsClosed Z').1.box _ hz _ hy)
  have hzxy : conePairing z (x ⊞₂ y) = conePairing z y := by
    rw [matrixIdentity, LevelLift.matrixIdentity_27 h hN hx hy hz, matrixIdentity]
  rw [boxMidIdentityEq (x ⊞₂ y) z, Top.expandEq (by rw [hzxy, matrixIdentity z x, hxz, zero_add])
    (by rw [hBoxIdentity_13, hxz, hxy, add_zero]), boxMidIdentityEq z y]

end ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory
