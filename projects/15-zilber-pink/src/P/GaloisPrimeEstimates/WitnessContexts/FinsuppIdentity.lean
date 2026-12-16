module
public import P.GaloisPrimeEstimates.WitnessContexts.ExistsNeZeroLeRfl5
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.PiCongrLeftPiEquivPiSubtypeProdTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {c c₂ cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tA : κ → ℕ} {S : κ → DepTauCardDepData g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)}
  {V : ∀ α, MixedSampleSpace → Θ α} {Ps : Finset (valuationSubringInProof L)}

theorem submoduleIndepEquivGt_4 {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type} [∀ γ, Fintype (C γ)]
    {Ls : ∀ γ, MixedSampleSpace → C γ} (h : IsUniformLocal fun o γ => Ls γ o) {f : κ → ι} (hf : Function.Injective f) :
    IsUniformLocal fun o α => Ls (f α) o := by
  classical
  have h₀ := ExportDependsOnTheory.submoduleIndep h (Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range f) C)
  have h₁ := ExportDependsOnTheory.submoduleSubmoduleHA h₀
  exact ExportDependsOnTheory.submoduleIndep h₁ (Equiv.piCongrLeft' (fun b : Set.range f => C b.1) (Equiv.ofInjective f hf).symm)

open Classical in
theorem letIInProof_12 (U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps) :
    letI := U.lv.letIInProof_74; IsUniformLocal (fun o γ => U.lv.hExpIdentityIdentity γ o) := by
  letI := U.lv.letIInProof_74
  exact ExportDependsOnTheory.submoduleSubmoduleHA U.lv.hGt_3

open Classical in
theorem letIInProof_9 (U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps) {f : κ → QuantitativeCarrier κ Ps sc.n}
    (hf : Function.Injective f) : letI := U.lv.letIInProof_74; IsUniformLocal (fun o α => U.lv.hExpIdentityIdentity (f α) o) := by
  letI := U.lv.letIInProof_74
  exact submoduleIndepEquivGt_4 (Ls := fun γ => U.lv.hExpIdentityIdentity γ) (letIInProof_12 U) hf

open Classical in
theorem finsuppIdentity (U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps) (ω : ℕ) [NeZero ω] :
    letI := U.lv.letIInProof_74; ∃ W : κ → MixedSampleSpace → expIdentity w.D ω, IsUniformLocal (fun o => ((fun γ => U.lv.hExpIdentityIdentity γ o), (fun α => W α o))) := by
  letI := U.lv.letIInProof_74
  obtain ⟨E, hE, hI⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (κ → expIdentity w.D ω) (letIInProof_12 U).1
  exact ⟨fun α o => E o α, indepIff.2 ⟨letIInProof_12 U, hE, hI.symm⟩⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.PiCongrLeftPiEquivPiSubtypeProdTheory
