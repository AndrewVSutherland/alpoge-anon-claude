module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RedMDifferentiableCondition
public import P.EllipticGaloisImages.SL2LiftCounting.CardLeFinsupp

@[expose] public section

namespace Corollaries

theorem countIdentity_5 (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) :
    piFinsetIcc_8 p g T = ValLtZModTheory.countImpl p g T :=
  rfl

theorem countIdentity : PrimeZModCondition_12 := by
  intro p _ g T hT hT₀
  rw [countIdentity_5]
  exact ValLtZModTheory.cardLeFinsupp g hT hT₀

end Corollaries
