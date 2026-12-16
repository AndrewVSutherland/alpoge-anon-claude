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

def MatrixCondition_24 : Prop := PrimeNeZeroCondition_5 fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  MatrixAlgCondition ξ (1 : Matrix B B (WittVectorSubfieldCarrier _)) ∧ ∀ g h : Matrix B B (WittVectorSubfieldCarrier _), MatrixAlgCondition ξ g → MatrixAlgCondition ξ h → MatrixAlgCondition ξ (g * h)

def MatrixCondition_21 : Prop := PrimeNeZeroCondition_5 fun {p} _ _ {_} {n} _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (WittVectorSubfieldCarrier p)), (∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) → MatrixAlgCondition ξ g → MatrixAlgCondition ξ h

def MatrixTransvectionCondition : Prop := PrimeNeZeroCondition_5 fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → MatrixAlgCondition ξ (Matrix.transvection a b (c : WittVectorSubfieldCarrier p))

def SubfieldMatrixCondition : Prop := PrimeNeZeroCondition_5 fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (ResidueGeometry.PrimeFieldClosure p)ˣ), MatrixAlgCondition ξ (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p))))

def MatrixDetCondition_9 : Prop := PrimeMatrixCondition_7 → PrimeNeZeroCondition_5 fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittVectorSubfieldCarrier p)), g.det = 1 → MatrixAlgCondition ξ g) → SubmoduleZModCondition_4 ξ

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
