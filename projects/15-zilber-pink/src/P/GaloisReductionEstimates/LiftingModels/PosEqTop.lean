module

public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisPrimeEstimates.WitnessContexts.SpanUniv
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.IdealIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.OfSurjectiveKerLiftMkTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eqIffGt {K : Type} [Field K] (M : GaussianGeometry K) {Γ Δ : Type} (f : Γ → Δ)
    (hf : Function.Injective f) (Y : MixedSampleSpace → Γ) : entropyFiltration M (fun o => f (Y o)) = entropyFiltration M Y :=
  leAntisymmSetoidBoundEq (fun ω ω' h => by simp only [h]) (fun ω ω' h => hf h)

theorem posEqTop {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (hG : ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W) {TrdegSubmoduleCondition : FamElimInrDepNilData} (hBX : TrdegSubmoduleCondition.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    normLeBoundedContinuousFunction w.W (fun α o => submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o) t ⊞₂ TrdegSubmoduleCondition.top w.W =
      normLeBoundedContinuousFunction w.W (fun α => submoduleInProof_48 p (W α)) t ⊞₂ TrdegSubmoduleCondition.top w.W := by
  classical
  haveI : w.W.IsDense := w.toExt.isDense
  obtain ⟨R, _, e, he⟩ := ZeroFreeHalfPlane.Field.SurjInvEqSurjInvTheory.idealIdentity_9 (w.linearIndependentMemSubmodule 1) p.1.ι hG.dvd
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  set E : MixedSampleSpace → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (lieLeNorm (w.linearIndependentMemSubmodule 1) (W α o)) with hBallIdentity_2
  set Z : MixedSampleSpace → ∀ α, expIdentity w.D (AlgebraicNumbersImpl (pos α)) := fun o α => X (pos α) o with spaceInProof_38
  set f : (∀ α, expIdentity w.D (AlgebraicNumbersImpl (pos α))) → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun z α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (lieLeNorm (w.linearIndependentMemSubmodule 1) (z α)) with hfdefImpl
  obtain ⟨-, hIsUnitEqBy, indepInProof_38⟩ := indepIff.1 hG.hGt
  have squarefreeInProof_10 : IsUniformLocal E := by
    have h1 := ExportDependsOnTheory.submoduleIndep hIsUnitEqBy
      ((Equiv.piCongrRight fun _ : κ => e).trans (Equiv.arrowProdEquivProdArrow κ (fun _ => 𝓞 L ⧸ RingHom.ker p.1.ι) (fun _ => R)))
    have h2 : IsUniformLocal (pairVariables (fun o α => (e (W α o)).1) fun o α => (e (W α o)).2) := h1
    have h3 := (indepIff.1 h2).1
    have h4 : (fun o α => (e (W α o)).1) = E := by
      funext o α
      simp only [he, hBallIdentity_2]
    rwa [h4] at h3
  have hEZ : Indep E Z := by
    refine indepInProof_38.symm.mono (fun ω₁ ω₂ h => ?_) (fun ω₁ ω₂ h => ?_)
    · funext α
      have := congrFun h α
      simp only at this
      simp only [hBallIdentity_2, this]
    · funext α
      have := congrFun h (pos α)
      simp only at this
      simp only [spaceInProof_38, this]
  have hx := (ZeroFreeHalfPlane.Field.QuantitativeImpl.zModGt_2 (h := w.toSubmoduleMaskElimMaskData) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) t).eqv
  have hle := ZeroFreeHalfPlane.Field.QuantitativeImpl.zModGt_5 (h := w.toSubmoduleMaskElimMaskData) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) (s₀ := 1) ht
  have key := addIdentity_10 hx hle squarefreeInProof_10 hEZ f
  rw [one_smul] at key
  have htop : TrdegSubmoduleCondition.top w.W = entropyFiltration w.W Z := FamElimInrDepNilData.Is.top hBX
  rw [htop]
  have hl : normLeBoundedContinuousFunction w.W (fun α o => submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o) t =
      normLeBoundedContinuousFunction w.toSubmoduleMaskElimMaskData.W (fun α o => (E o + f (Z o)) α) t := by
    unfold normLeBoundedContinuousFunction
    refine spanIdentity fun α _ => ?_
    congr 1
    show entropyFiltration w.W (fun o => submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o) = entropyFiltration w.W (fun o => (E o + f (Z o)) α)
    have : (fun o => submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o) =
        fun o => RingHom.kerLift p.1.ι ((E o + f (Z o)) α) := by
      funext o
      simp only [hBallIdentity_2, hfdefImpl, spaceInProof_38, Pi.add_apply, map_add, RingHom.kerLift_mk, submoduleInProof_48, PairMemDomUpperData.submoduleInProof_5]
      exact add_comm _ _
    rw [this]
    exact eqIffGt _ _ (RingHom.kerLift_injective _) _
  have hr : normLeBoundedContinuousFunction w.W (fun α => submoduleInProof_48 p (W α)) t = normLeBoundedContinuousFunction w.toSubmoduleMaskElimMaskData.W (fun α o => E o α) t := by
    unfold normLeBoundedContinuousFunction
    refine spanIdentity fun α _ => ?_
    congr 1
    show entropyFiltration w.W (submoduleInProof_48 p (W α)) = entropyFiltration w.W (fun o => E o α)
    have : submoduleInProof_48 p (W α) = fun o => RingHom.kerLift p.1.ι (E o α) := by
      funext o
      simp only [hBallIdentity_2, RingHom.kerLift_mk, submoduleInProof_48, PairMemDomUpperData.submoduleInProof_5]
    rw [this]
    exact eqIffGt _ _ (RingHom.kerLift_injective _) _
  rw [hl, hr]
  exact key

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.OfSurjectiveKerLiftMkTheory
