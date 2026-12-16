module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.TorsionQExpansions.MEqMul

@[expose] public section

namespace Corollaries

open Matrix

theorem zModCard : PrimeMatrixCondition_2 := by
  intro p _ μ M M' hp hμ h
  exact mEqMul_2 μ (hμ.trans (by rw [ZMod.card]; omega)) M M' fun a =>
    (h a).imp fun U ⟨hU, hPowLeQ_3⟩ => ⟨hU, by rw [hPowLeQ_3, Matrix.mulVec_mulVec]⟩

end Corollaries
