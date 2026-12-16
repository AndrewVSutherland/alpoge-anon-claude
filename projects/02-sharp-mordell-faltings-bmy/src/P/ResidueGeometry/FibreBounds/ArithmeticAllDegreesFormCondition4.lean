import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition5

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

def PrimeNeZeroCondition_86 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (ζ : BotStepLinesCases W n),
  BaseSubmoduleZModBotData ζ ξ κ → ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ), α ≠ γ → IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
    (∀ (j : Fin n) (F : Finset (ResidueGeometry.PrimeFieldClosure p)), ∃ c, IsUnitRelativeInequalityAtCondition ξ κ Z w α γ (arithmeticAllDegreesForm_8 α γ j) F c) →
    ∀ (e : σ × Fin n → ℝ≥0) (F : Finset (ResidueGeometry.PrimeFieldClosure p)), (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      SubMembershipCondition (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, IsUnitRelativeInequalityAtCondition ξ κ Z w α γ e F c

def ArithmeticAllDegreesFormCondition_102 : Prop := SubmoduleZModCondition_23 → SubmoduleZModCondition_24 → PrimeNeZeroCondition_86 → SubmoduleZModCondition_28

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
