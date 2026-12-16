module
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.IndepHsplitTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

theorem quantitativeInProof_10 {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    {V : ∀ α, MixedSampleSpace → Θ α} (hV : IsUniformLocal fun o α => V α o) (a : κ) : IsUniformLocal (V a) :=
  (iffCardSubmoduleIndep.mp hV).1 a

theorem indepGt_14 {Γ₁ : Type} {W₁ : MixedSampleSpace → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, MixedSampleSpace → Θ α} (hV : IsUniformLocal fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) (a : κ) :
    Indep (V a) (pairVariables W₁ fun o (β : {β : κ // β ≠ a}) => V β.1 o) := by
  have hsplit : IsUniformLocal (pairVariables (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    ExportDependsOnTheory.submoduleIndep hV (Equiv.piSplitAt a Θ)
  have h' : Indep (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o := (indepIff.mp hsplit).2.2
  have h : Indep W₁ (pairVariables (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    (hVW.mono (fun ω ω' hω => Prod.ext (congrFun hω a) (funext fun β => congrFun hω β.1))
      (ExportDependsOnTheory.submoduleInjectiveSubmodule W₁)).symm
  exact (h.elimInProof h').2

end ZeroFreeHalfPlane.Field.QuantitativeImpl.IndepHsplitTheory
