module
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

theorem powerSeriesIdentity_11 (σ : ℂ ≃+* ℂ) (p a : ℕ) (w : ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (powerSeries_4 p a w) = powerSeries_4 p a (σ w) := by
  ext N
  simp only [PowerSeries.coeff_map, powerSeries_4, PowerSeries.coeff_mk, map_add, map_sub, map_sum,
    map_mul, map_natCast, apply_ite (σ : ℂ →+* ℂ), map_pow, map_inv₀, map_div₀, map_one, map_ofNat,
    map_zero, RingHom.coe_coe]

end Corollaries
