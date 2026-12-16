module

public import P.WittLinearExtension.WittFrames.MatrixAlgCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

def ArithmeticAllDegreesFormCondition_11 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun _ ξ _ => SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_11 ξ ∧ SubmoduleZModCondition_12 ξ

def ArithmeticAllDegreesFormCondition_10 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun _ ξ κ => SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_13 ξ κ

def ArithmeticAllDegreesFormCondition_2 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun _ ξ _ => SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_17 ξ

def SystemLeadCondition_2 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun _ ξ _ => SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_7 ξ

def MatrixIsUnitCondition : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ _ => SubmoduleZModCondition_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittVectorSubfieldCarrier p)) (a : σ × Fin n → ℝ≥0), IsUnit M.det →
    (∀ E : σ → MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)),
      IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ξ Z (M * w) a = ξ Z w a

def SubmoduleZModCondition_6 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ _ => SubmoduleZModCondition_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ),
    IsUniformLocal (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α => WittVector.teichmuller p (t α : ResidueGeometry.PrimeFieldClosure p)) a = ζ E a

def SubmoduleZModCondition_18 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ _ => SubmoduleZModCondition_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (u : σ → WittVectorSubfieldCarrier p),
    IsUniformLocal (fun ω α => E α ω) → (∀ α, (p : WittVectorSubfieldCarrier p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def ArithmeticAllDegreesFormCondition_3 : Prop := PrimeSubfieldCondition_2 → MatrixIsUnitCondition → SubmoduleZModCondition_6 → SubmoduleZModCondition_18 →
  PrimeNeZeroCondition_5 fun _ ξ _ => SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_10 ξ

def SubmoduleZModCondition_9 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun {p} _ _ _ {n} ζ ξ _ => SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_10 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : WittVectorSubfieldCarrier p), α ≠ γ →
    IsUniformLocal (fun ω α => E α ω) → (∀ m, subMembership (fun j => a (α, j)) (m + i) ≤ subMembership (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)).updateRow α (Pi.single α (1 : WittVectorSubfieldCarrier p) + ((p : WittVectorSubfieldCarrier p) ^ i * χ) • (Pi.single γ (1 : WittVectorSubfieldCarrier p) : σ → WittVectorSubfieldCarrier p))) a = ζ E a

def ArithmeticAllDegreesFormCondition_4 : Prop := PrimeSubfieldCondition_2 → MatrixIsUnitCondition → SubmoduleZModCondition_9 → PrimeNeZeroCondition_5 fun _ ξ _ => SubmoduleZModCondition_4 ξ → SubmoduleZModCondition_10 ξ →
  SubmoduleZModCondition_19 ξ

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
