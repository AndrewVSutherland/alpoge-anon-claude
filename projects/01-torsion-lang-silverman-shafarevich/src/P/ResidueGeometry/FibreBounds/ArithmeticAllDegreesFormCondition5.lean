import P.ResidueGeometry.WittVectorReduction.BotTop

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

def PrimeNeZeroCondition_36 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (ζ : BotStepLinesCases W n),
  BaseSubmoduleZModBotData ζ ξ κ → SubmoduleZModCondition_26 ξ κ → SubmoduleZModCondition_15 ξ κ

def PrimeNeZeroCondition_44 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (ζ : BotStepLinesCases W n),
  BaseSubmoduleZModBotData ζ ξ κ → SubmoduleZModCondition_27 ξ κ → SubmoduleZModCondition_26 ξ κ

def PrimeNeZeroCondition_84 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (ζ : BotStepLinesCases W n),
  BaseSubmoduleZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M),
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → Function.Injective (Sum.elim top bot) →
    SubmoduleZModMatrixBotData ξ κ Z w top bot N s a b₁ c₁ → SubmoduleZModMatrixBotData ξ κ Z w top bot N s a b₂ c₂ →
    SubmoduleZModMatrixBotData ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def PrimeNeZeroCondition_22 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (ζ : BotStepLinesCases W n),
  BaseSubmoduleZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a b : σ × Fin n → ℝ≥0), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    SubmoduleZModMatrixBotData ξ κ Z w top bot N s a b (BinaryForms.submonoidEnd.coeffEqSupport (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) (ξ Z w b))

open Classical in
def PrimeNeZeroCondition_51 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (ζ : BotStepLinesCases W n),
  BaseSubmoduleZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a : σ × Fin n → ℝ≥0) (β : B) (c : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M),
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → Function.Injective (Sum.elim top bot) →
    IsUnitRelativeInequalityAtCondition ξ κ Z w (top β) (bot β) (subInProof_51 (top β) (bot β) a)
      (insert ((s.coeff 0 : ResidueGeometry.PrimeFieldClosure p)) (Finset.univ.image fun v => ((N v : WittVectorSubfieldCarrier p).coeff 0 : ResidueGeometry.PrimeFieldClosure p))) c →
    SubmoduleZModMatrixBotData ξ κ Z w top bot N s a (subInProof_51 (top β) (bot β) a) c

def SubmoduleZModCondition_28 : Prop := PrimeSubfieldCondition_2 → ModFibreTransportBotData.ArithmeticAllDegreesFormCondition_9 →
  PrimeNeZeroCondition_5 fun {p} _ _ {_} {n} ζ ξ κ => SubmoduleZModCondition_4 ξ → BaseSubmoduleZModBotData ζ ξ κ → SubmoduleZModCondition_8 ζ ξ κ →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (ResidueGeometry.PrimeFieldClosure p)), α ≠ γ →
      IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      SubMembershipCondition (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, IsUnitRelativeInequalityAtCondition ξ κ Z w α γ e F c

def ArithmeticAllDegreesFormCondition_101 : Prop := PrimeNeZeroCondition_36 → PrimeNeZeroCondition_44 → PrimeNeZeroCondition_84 → PrimeNeZeroCondition_22 → PrimeNeZeroCondition_51 →
  SubmoduleZModCondition_28 → ModFibreTransportBotData.ArithmeticAllDegreesFormCondition_9 → PrimeNeZeroCondition_28

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
