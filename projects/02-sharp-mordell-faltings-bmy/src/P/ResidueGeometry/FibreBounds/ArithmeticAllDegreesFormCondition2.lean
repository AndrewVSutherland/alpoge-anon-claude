import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition
import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition4

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

open Classical in
def PrimeNeZeroCondition_69 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (ζ : BotStepLinesCases W n),
  BaseSubmoduleZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a : σ × Fin n → ℝ≥0) (β : B) (j : Fin n) (θ : ℝ≥0) (c : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M),
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → Function.Injective (Sum.elim top bot) →
    (∀ β', SubMembershipCondition (fun i => a (top β', i)) fun i => a (bot β', i)) →
    IsUnitRelativeInequalityAtCondition ξ κ Z w (top β) (bot β) (arithmeticAllDegreesForm_8 (top β) (bot β) j)
      (insert ((s.coeff 0 : ResidueGeometry.PrimeFieldClosure p)) (Finset.univ.image fun v => ((N v : WittVectorSubfieldCarrier p).coeff 0 : ResidueGeometry.PrimeFieldClosure p))) c →
    SubmoduleZModMatrixBotData ξ κ Z w top bot N s a (θ • arithmeticAllDegreesForm_8 (top β) (bot β) j) (θ • c)

def ArithmeticAllDegreesFormCondition_67 : Prop := PrimeNeZeroCondition_36 → PrimeNeZeroCondition_44 → PrimeNeZeroCondition_54 → PrimeNeZeroCondition_22 → PrimeNeZeroCondition_69 →
  SubmoduleZModCondition_23 → SubmoduleZModCondition_24 → ModFibreTransportBotData.ArithmeticAllDegreesFormCondition_9 → PrimeNeZeroCondition_28

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
