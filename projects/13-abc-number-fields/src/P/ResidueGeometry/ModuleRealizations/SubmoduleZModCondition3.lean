import P.ResidueGeometry.ModuleRealizations.PrimeNeZeroCondition2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def arithmeticAllDegreesForm_8 {σ : Type} [DecidableEq σ] (α γ : σ) (j : Fin n) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∧ x.2 = j then 1 else if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

def SubmoduleZModCondition_23 : Prop := PrimeSubfieldCondition_2 → ModFibreTransportBotData.ArithmeticAllDegreesFormCondition_9 →
  PrimeNeZeroCondition_5 fun {p} _ _ {_} {n} ζ ξ κ => SubmoduleZModCondition_4 ξ → BaseSubmoduleZModBotData ζ ξ κ → SubmoduleZModCondition_8 ζ ξ κ →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (ResidueGeometry.PrimeFieldClosure p)), α ≠ γ → IsUniformLocal (fun ω α => Z α ω) →
      ∃ c, IsUnitRelativeInequalityAtCondition ξ κ Z (1 : Matrix A A (WittVectorSubfieldCarrier p)) α γ (arithmeticAllDegreesForm_8 α γ j) F c

def SubmoduleZModCondition_24 : Prop := PrimeSubfieldCondition_2 →
  PrimeNeZeroCondition_5 fun {p} _ _ {_} {n} ζ ξ κ => SubmoduleZModCondition_4 ξ → BaseSubmoduleZModBotData ζ ξ κ →
    (∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (ResidueGeometry.PrimeFieldClosure p)), α ≠ γ → IsUniformLocal (fun ω α => Z α ω) →
      ∃ c, IsUnitRelativeInequalityAtCondition ξ κ Z (1 : Matrix A A (WittVectorSubfieldCarrier p)) α γ (arithmeticAllDegreesForm_8 α γ j) F c) →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ) (j : Fin n) (F : Finset (ResidueGeometry.PrimeFieldClosure p)), α ≠ γ →
      IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ∃ c, IsUnitRelativeInequalityAtCondition ξ κ Z w α γ (arithmeticAllDegreesForm_8 α γ j) F c

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
