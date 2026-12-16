module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem intermediateFieldEqAlgebraMap (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : Option ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z : ι, MixedSampleSpace → expIdentity E.w.D (q (some z))) (hX : E.LocalResolutionDataCondition X) :
    ∃ X' : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z), E.LocalResolutionDataCondition X' ∧ ∀ z, X' (some z) = X z := by
  have hZImpl : Loc (fun o (z : ι) => X z o) := hX.1
  obtain ⟨W, hW, conjInProof_6⟩ := isRatLeSqrt (expIdentity E.w.D (q none)) hZImpl
  have pairInProof_27 : IsUniformLocal (pairVariables W (fun o (z : ι) => X z o)) := indepIff.2 ⟨hW, hX, conjInProof_6⟩
  have h := ExportDependsOnTheory.submoduleIndep pairInProof_27 (Equiv.piOptionEquivProd (β := fun z => expIdentity E.w.D (q z))).symm
  exact ⟨fun z o => (Equiv.piOptionEquivProd (β := fun z => expIdentity E.w.D (q z))).symm (W o, fun z => X z o) z,
    h, fun z => rfl⟩

theorem submoduleIndepEquivGt_5 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)) (hX : E.LocalResolutionDataCondition X) (x : ι) :
    E.LocalResolutionDataCondition (fun z : {z // z ≠ x} => X z.1) := by
  have h := ExportDependsOnTheory.submoduleIndep hX (Equiv.piEquivPiSubtypeProd (fun z => z ≠ x) (fun z => expIdentity E.w.D (q z)))
  exact ExportDependsOnTheory.submoduleSubmoduleHA (E := fun o (z : {z // z ≠ x}) => X z.1 o)
    (E' := fun o (z : {z // ¬ z ≠ x}) => X z.1 o) h

theorem isEmptyElimSubmodule (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)) : E.LocalResolutionDataCondition X := by
  refine ⟨⟨∅, fun _ _ _ => funext fun i => isEmptyElim i⟩, fun c => ?_⟩
  have hc : ∀ ω : MixedSampleSpace, (fun i => X i ω) = c := fun ω => funext fun i => isEmptyElim i
  simp [eventProbability, hc]

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5

end
