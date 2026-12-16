import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition5

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

def PrimeNeZeroCondition_54 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (ζ : BotStepLinesCases W n),
  BaseSubmoduleZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M),
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → Function.Injective (Sum.elim top bot) →
    Function.Injective (fun v => (N v : ZMod p)) →
    SubmoduleZModMatrixBotData ξ κ Z w top bot N s a b₁ c₁ → SubmoduleZModMatrixBotData ξ κ Z w top bot N s a b₂ c₂ →
    SubmoduleZModMatrixBotData ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def ArithmeticAllDegreesFormCondition_100 : Prop := PrimeNeZeroCondition_36 → PrimeNeZeroCondition_44 → PrimeNeZeroCondition_54 → PrimeNeZeroCondition_22 → PrimeNeZeroCondition_51 →
  SubmoduleZModCondition_28 → ModFibreTransportBotData.ArithmeticAllDegreesFormCondition_9 → PrimeNeZeroCondition_28

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
