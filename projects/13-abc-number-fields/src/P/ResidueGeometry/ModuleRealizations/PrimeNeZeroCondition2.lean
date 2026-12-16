import P.ResidueGeometry.ModuleRealizations.IsUnitRelativeInequalityAtCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

def PrimeNeZeroCondition_36 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (ζ : BotStepLinesCases W n),
  BaseSubmoduleZModBotData ζ ξ κ → SubmoduleZModCondition_26 ξ κ → SubmoduleZModCondition_15 ξ κ

def PrimeNeZeroCondition_44 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (ζ : BotStepLinesCases W n),
  BaseSubmoduleZModBotData ζ ξ κ → SubmoduleZModCondition_27 ξ κ → SubmoduleZModCondition_26 ξ κ

def PrimeNeZeroCondition_22 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (ζ : BotStepLinesCases W n),
  BaseSubmoduleZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a b : σ × Fin n → ℝ≥0), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    SubmoduleZModMatrixBotData ξ κ Z w top bot N s a b (BinaryForms.submonoidEnd.coeffEqSupport (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) (ξ Z w b))

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
