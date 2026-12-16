import P.EffectiveAbelianVarieties.QExpansionSystems.MatrixElimCondition

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure SymMapSymSymMapData (ν : Type) [Fintype ν] where
  map : V ν ≃ₗ[ℝ] V ν
  mulMemOfReal : (ν → ℤ) × (ν → ℤ)
  hEqInProof_10 : ∀ l, ∃ l', map (weierstrassPIdentity l) = weierstrassPIdentity l'
  hEqInProof_8 : ∀ l, ∃ l', map.symm (weierstrassPIdentity l) = weierstrassPIdentity l'
  sym_map : ∀ a b, sym (map a) (map b) = sym a b

def SymMapSymSymMapData.MatrixDetCondition_2 (T : SymMapSymSymMapData ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a, mapsToIdentity W (T.map a) = A *ᵥ mapsToIdentity Ω a) ∧
    ∀ a, intermediateFieldInProof Ω a = κ * algebraicIndependentEqZero 1 (nNeValuation 2 T.mulMemOfReal) (intermediateFieldInProof W) (T.map a)

end ExplicitAbelianVarieties
