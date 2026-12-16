import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.ForAllData
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.HeightBelow
set_option autoImplicit false

namespace CanonicalHeights.Poly
open Arithmetic.AbelianHeights

def Over {K : Ground} [NumberField K] (A : AbelianVariety K) (H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ ω : TopFormModel K A.functionField A.dim, ω.Regular → RelativeForm.HeightBelowInProof K A ω H

def OverGround : Prop := ForAllDataInProof fun {_ _ A _} c B => A.dim ≠ 0 → (∀ P, GeneratesInProof {P} → Over A (B * c.canonInProof P)) ∧
  (∀ t, GeneratesInProof {P | c.canonInProof P ≤ t} → Over A (B * t)) ∧ ∀ (r : ℕ) (P : Fin r → RationalPointInProof A), LinearIndependent ℤ P →
    GeneratesInProof (Set.range P) → Over A ((B * r) ^ r * c.idealMemAdjoin P)

end CanonicalHeights.Poly
