module
public import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsMatrixZModDet
public import P.EllipticGaloisImages.AuxiliaryFunctions.Order
public import P.EllipticGaloisImages.AuxiliaryFunctions.LamNeZero
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.DiscriminantBoundedFilterSubmodule

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

theorem posPole (hF : PrimeMatrixCondition_3) (hJImpl : CorollariesCondition) (hO : AnalyticOrderAtOfComplexCondition) (hSt : CardCondition_13)
    (hI : RedMDifferentiableCondition) (hL : PrimeZModCondition_12)
    (hH : ModularGroupRangeFilterCondition) (hD : RangeArithmeticFunctionCondition) (hS : ModularGroupLogCondition) : PrimeZModCondition_14 := by
  intro p _ t N₀ m₀ c F hp ht H
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.existsMatrixZModDet_2 hF hp ht
  exact ⟨N₀ / 50000, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      integerInProof := h.integerInProof
      level := h.level
      tensor := h.tensor
      twist := h.twist
      continuousPlaceEq := h.continuousPlaceEq
      differentiableOnIdentity_2 := h.differentiableOnIdentity_2
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.lamNeZero hF hJImpl hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size hJImpl hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ }⟩

end Corollaries
