module
public import P.EllipticGaloisImages.LargeImageFrames.ModularFormCondition

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries

def weierstrassCurve_9 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

def PrimeWeierstrassCurveCondition_27 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → CorollariesCondition_9 weierstrassCurve_9 p

def ArithmeticVariantsCondition_59 : Prop := FInProof_2 → PrimeWeierstrassCurveCondition_27

end Arithmetic.Variants.ModularFormHeights
