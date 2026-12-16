import P.DiophantineApplications.PadicValuationGraphs.BaseConditionCondition
import P.DiophantineApplications.DirectionalValuations.SrcEdge

noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {F : Type} [Field F] (t : F) (A B C : F → F)
def ClsPrimesCondition (w : Valuation F Γ) : Prop := ∀ g, w (A g ^ 2) ≤ w g ∧ w (t * B g ^ 2) ≤ w g ∧ w (C g) ≤ w g
def lift (δ : F → F) (g : F) : F := A g ^ 2 * t * B g ^ 2 +
  ((δ g - 2 * A g * δ (A g) - 2 * t * B g * δ (B g) - B g ^ 2 * δ t) / 2 - C g - δ (C g)) ^ 2
end

def SubmoduleConditionDetCondition : Prop := Over fun p _ F _ _ D => p = 2 → ∀ z c η Φ (H : submoduleInProof_22 D z c), CharZeroMvPolynomialCondition_2 z c η Φ → H.SignIdentityWittVectorCondition η →
  SubElimCondition z c η → ∀ a, subalgebraInProof c a ∨ a = 0 → ∃ A B C : F → F,
    (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
    (∀ ρ, IntegralIdentityLogCondition c a ρ → ClsPrimesCondition (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
    (subalgebraInProof c a → ClsPrimesCondition (z - algebraMap _ F a) A B C (H.u a)) ∧
    ∀ b g, subalgebraInProof c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1
def AevalIdentityCondition_3 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F) (t : F) (A B C : F → F), w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → Odd (primrecSucc (w t)) →
  (∀ g, g = A g ^ 2 + t * B g ^ 2 + 2 * C g) → ClsPrimesCondition t A B C w → BoundMaxOfFnData w δ (lift t A B C δ)
def OverBaseConditionCondition : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : GenIndexLocRedData l D), A.AtTopMeasureCondition → PairSpaceCondition D → BaseCondition_3 D

def ModelCondition_14 : Prop := OverBaseCondition → SubmoduleConditionDetCondition → AevalIdentityCondition_3 → OverBaseConditionCondition
def ModelCondition_12 : Prop := PrimePadicAlgClCondition → ModelInProof → OverValuationConditionCondition → OverMaxConditionCondition_2 → OverMaxConditionCondition → OverBaseConditionCondition → BaseConditionCondition

end Arithmetic.LevelSeven
