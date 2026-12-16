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

def submoduleElim {κ : Type} {Γ Θ : κ → Type} (E : ∀ α, MixedSampleSpace → Γ α) (V : ∀ α, MixedSampleSpace → Θ α) :
    ∀ j : κ ⊕ κ, MixedSampleSpace → Sum.elim Γ Θ j
  | .inl α => E α
  | .inr α => V α

theorem submoduleElim_2 {Γ₁ : Type} {W₁ : MixedSampleSpace → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, MixedSampleSpace → Θ α} (hV : IsUniformLocal fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Γ : κ → Type} {E : ∀ α, MixedSampleSpace → Γ α} (hE : ∀ α, IsDeterminedBy (E α) W₁)
    (hEi : MutuallyIndependent E) : MutuallyIndependent (submoduleElim E V) := by
  obtain ⟨hOneIdentity_15, -⟩ := iffCardSubmoduleIndep.mp hV
  have hzInProof : Indep (fun o α => V α o) (fun o α => E α o) :=
    hVW.mono (fun _ _ h => h) (fun ω ω' h => funext fun α => hE α ω ω' h)
  refine ⟨fun j => ?_, fun c => ?_⟩
  · cases j with
    | inl α => exact hEi.1 α
    | inr α => exact (hOneIdentity_15 α).1
  · have logHeightLeFinrank : (fun ω => ∀ j, submoduleElim E V j ω = c j) = fun ω =>
        (fun α => V α ω) = (fun α => c (.inr α)) ∧ (fun α => E α ω) = (fun α => c (.inl α)) := by
      funext ω
      apply propext
      constructor
      · intro h
        exact ⟨funext fun α => h (.inr α), funext fun α => h (.inl α)⟩
      · rintro ⟨h1, h2⟩ j
        cases j with
        | inl α => exact congrFun h2 α
        | inr α => exact congrFun h1 α
    have hMaxEqBy : eventProbability (fun ω => (fun α => E α ω) = (fun α => c (.inl α))) =
        ∏ α, eventProbability (fun ω => E α ω = c (.inl α)) := by
      rw [← hEi.2 (fun α => c (.inl α))]
      congr 1
      funext ω
      exact propext funext_iff
    have hVpImpl : eventProbability (fun ω => (fun α => V α ω) = (fun α => c (.inr α))) =
        ∏ α, eventProbability (fun ω => V α ω = c (.inr α)) := by
      have honeImpl : ∀ α, eventProbability (fun ω => V α ω = c (.inr α)) = 1 / Fintype.card (Θ α) :=
        fun α => (hOneIdentity_15 α).2 (c (.inr α))
      rw [hV.2 (fun α => c (.inr α)), Finset.prod_congr rfl fun α _ => honeImpl α, Fintype.card_pi]
      simp only [one_div, Nat.cast_prod, Finset.prod_inv_distrib]
    show eventProbability (fun ω => ∀ j, submoduleElim E V j ω = c j) = ∏ j, eventProbability (fun ω => submoduleElim E V j ω = c j)
    rw [logHeightLeFinrank, hzInProof.2.2 (fun α => c (.inr α)) (fun α => c (.inl α)), Fintype.prod_sum_type, hVpImpl, hMaxEqBy, mul_comm]
    rfl

end ZeroFreeHalfPlane.Field.QuantitativeImpl.IndepHsplitTheory
