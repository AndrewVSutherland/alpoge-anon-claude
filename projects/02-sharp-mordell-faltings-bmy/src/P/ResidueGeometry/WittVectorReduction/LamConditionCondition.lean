import P.ResidueGeometry.TeichmullerMatrices.ArithmeticAllDegreesFormCondition2
import P.ResidueGeometry.TeichmullerMatrices.MatrixDetCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

def ArithmeticAllDegreesFormCondition_60 : Prop := PrimeNeZeroCondition_5 fun ζ ξ κ => BaseSubmoduleZModBotData ζ ξ κ → ∀ l, SubmoduleZModCondition_20 ξ l → SubmoduleZModCondition_21 ξ l

def SubmoduleZModCondition_22 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ κ => BaseSubmoduleZModBotData ζ ξ κ →
  ∀ κ₁ l, SubmoduleZModSmulOnePointData ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → MixedSampleSpace → ZMod (p ^ n)) (V : B → MixedSampleSpace → ZMod (p ^ n)),
    IsUniformLocal (fun ω α => Sum.elim Z V α ω) → IsUniformLocal (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, MatrixSubfieldCondition ζ ξ (Sum.elim Z V) (.inr b) N ∧ MatrixSubfieldCondition ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : ResidueGeometry.PrimeFieldClosure p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (matrixInProof_184 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (matrixInProof_184 b k c t) (Pi.single ((), j) 1)) ≤ 4 * l * √(ResidueGeometry.H fun ω => Z k ω - Z' k ω)

def LamConditionCondition_14 : Prop := PrimeSubfieldCondition_2 → PrimeMatrixCondition_8 → PrimeMatrixCondition_7 → LamCondition_3 → ArithmeticAllDegreesFormCondition_95 → ArithmeticAllDegreesFormCondition_88 →
  SubmoduleZModCondition_22 → PrimeNeZeroCondition_5 fun ζ ξ κ => BaseSubmoduleZModBotData ζ ξ κ →
  ∀ κ₁ l, SubmoduleZModSmulOnePointData ζ κ κ₁ l → SubmoduleZModCondition_20 ξ l

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
