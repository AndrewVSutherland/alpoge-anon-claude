import P.NumberFieldHouses.IdealNormBounds.BlockSize

section

open scoped BigOperators
noncomputable section
namespace Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

def wittVectorAevalIdentity_2 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    idealMvPowerSeries K (fun _ : ι × Fin d => n) →ₐ[K] idealMvPowerSeries K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* idealMvPowerSeries K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalIdentity p
        (fun _ : ι × Fin d => n) K (q.1, a))

end Arithmetic
