import P.ResidueGeometry.TeichmullerMatrices.ArithmeticAllDegreesFormCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

def SubmoduleZModCondition_14 : Prop := PrimeSubfieldCondition_2 → MatrixIsUnitCondition → SubmoduleZModCondition_6 → PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ _ =>
  SubmoduleZModCondition_4 ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
    (t : ResidueGeometry.PrimeFieldClosure p), α ≠ γ → IsUniformLocal (fun ω α => E α ω) → (∀ m, subMembership (fun j => a (α, j)) (m + i) ≤ subMembership (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)).updateRow α
      (Pi.single α (1 : WittVectorSubfieldCarrier p) + ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p t) • (Pi.single γ (1 : WittVectorSubfieldCarrier p) : σ → WittVectorSubfieldCarrier p)))
      a = ζ E a

def SubmoduleZModCondition_5 : Prop := PrimeSubfieldCondition_2 → ArithmeticAllDegreesFormCondition_11 → ArithmeticAllDegreesFormCondition_2 → ArithmeticAllDegreesFormCondition_10 → MatrixIsUnitCondition → SubmoduleZModCondition_6 → SubmoduleZModCondition_14 →
  PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ _ => SubmoduleZModCondition_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (u : σ → WittVectorSubfieldCarrier p),
    IsUniformLocal (fun ω α => E α ω) → (∀ α, (p : WittVectorSubfieldCarrier p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
