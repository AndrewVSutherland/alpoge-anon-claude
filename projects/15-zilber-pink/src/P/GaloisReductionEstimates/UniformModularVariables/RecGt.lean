module

public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Λ : σ → Type} [∀ α, Fintype (Λ α)] {T : ∀ α, MixedSampleSpace → Λ α}

open Classical in
theorem univFilter_20 (hT : MutuallyIndependent T) {Δ : σ → Type} {A : ∀ α, MixedSampleSpace → Δ α}
    (hA : ∀ α, IsDeterminedBy (A α) (T α)) : MutuallyIndependent A := by
  refine ⟨fun α => (hT.1 α).rootSharpMordellConjecture (hA α), fun c => ?_⟩
  let S : ∀ α, Finset (Λ α) := fun α => Finset.univ.filter fun v => ∃ ω, T α ω = v ∧ A α ω = c α
  have hS : ∀ α ω, A α ω = c α ↔ T α ω ∈ S α := by
    intro α ω
    constructor
    · intro h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ω, rfl, h⟩
    · intro h
      obtain ⟨ω', h1, h2⟩ := (Finset.mem_filter.1 h).2
      exact (hA α ω' ω h1).symm.trans h2
  have hloc : Loc fun ω α => T α ω := Loc.productSubmodules hT.1
  have e1 : eventProbability (fun ω => ∀ α, A α ω = c α) = eventProbability (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) := by
    refine propextSubmoduleEq fun ω => ?_
    rw [Fintype.mem_piFinset]
    exact forall_congr' fun α => hS α ω
  have e2 : eventProbability (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) =
      ∑ v ∈ Fintype.piFinset S, ∏ α, eventProbability (fun ω => T α ω = v α) := by
    rw [filterIdentity_3 hloc (· ∈ Fintype.piFinset S) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hT.2 v]
    exact propextSubmoduleEq fun ω => funext_iff
  have e3Impl : ∀ α, eventProbability (fun ω => A α ω = c α) = ∑ u ∈ S α, eventProbability (fun ω => T α ω = u) := by
    intro α
    rw [propextSubmoduleEq fun ω => hS α ω]
    rw [filterIdentity_3 (hT.1 α) (· ∈ S α) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [e1, e2, Finset.prod_congr rfl fun α _ => e3Impl α, Finset.prod_univ_sum]

theorem indepGt_8 (hT : MutuallyIndependent T) {Δ Δ' : σ → Type} {A : ∀ α, MixedSampleSpace → Δ α} {B : ∀ α, MixedSampleSpace → Δ' α}
    (hA : ∀ α, IsDeterminedBy (A α) (T α)) (hB : ∀ α, IsDeterminedBy (B α) (T α)) (hi : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  have hAB : ∀ α, IsDeterminedBy (pairVariables (A α) (B α)) (T α) := fun α ω ω' h =>
    Prod.ext (hA α ω ω' h) (hB α ω ω' h)
  have iA := univFilter_20 hT hA
  have iMemRules := univFilter_20 hT hB
  have hEvalDistinctEqPull := univFilter_20 hT hAB
  refine ⟨Loc.productSubmodules iA.1, Loc.productSubmodules iMemRules.1, fun a b => ?_⟩
  have e1 : eventProbability (fun ω => (fun α => A α ω) = a ∧ (fun α => B α ω) = b) =
      eventProbability (fun ω => ∀ α, pairVariables (A α) (B α) ω = (a α, b α)) := by
    refine propextSubmoduleEq fun ω => ?_
    simp only [funext_iff, Prod.mk.injEq, pairVariables]
    exact forall_and.symm
  have e2 : eventProbability (fun ω => (fun α => A α ω) = a) = eventProbability (fun ω => ∀ α, A α ω = a α) :=
    propextSubmoduleEq fun ω => funext_iff
  have e3Impl : eventProbability (fun ω => (fun α => B α ω) = b) = eventProbability (fun ω => ∀ α, B α ω = b α) :=
    propextSubmoduleEq fun ω => funext_iff
  rw [e1, e2, e3Impl, hEvalDistinctEqPull.2, iA.2, iMemRules.2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← (hi α).2.2]
  refine propextSubmoduleEq fun ω => ?_
  simp only [pairVariables, Prod.mk.injEq]

theorem indepGt_17 {Λ₀ Λ₁ Λ₂ : Type} [Fintype Λ₀] [Fintype Λ₁] [Fintype Λ₂] {M : MixedSampleSpace → Λ₀}
    (hM : IsUniformLocal M) (e : Λ₀ ≃ Λ₁ × Λ₂) : Indep (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2) := by
  have h := submoduleIndep hM e
  have h' : IsUniformLocal (pairVariables (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2)) := by
    simpa [pairVariables] using h
  exact (indepIff.1 h').2.2

theorem indepGt {Γ₀ wittVectorSubfield_16 : Type} (c : Γ₀) {B : MixedSampleSpace → wittVectorSubfield_16} (hB : Loc B) : Indep (fun _ : MixedSampleSpace => c) B := by
  refine ⟨⟨∅, fun _ _ _ => rfl⟩, hB, fun a b => ?_⟩
  by_cases h : c = a
  · subst h
    rw [oneIdentity_10 (A := fun _ : MixedSampleSpace => c = c) fun _ => rfl, one_mul]
    exact propextSubmoduleEq fun ω => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · rw [valueEqZero_26 (A := fun _ : MixedSampleSpace => c = a) fun _ => h, zero_mul]
    exact valueEqZero_26 fun ω h' => h h'.1

theorem recGt_3 {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {Z : ∀ j, MixedSampleSpace → Γ j} {Z' : ∀ j, MixedSampleSpace → Δ j}
    (hP : MutuallyIndependent fun j => pairVariables (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) :
    MutuallyIndependent (fun x : ι ⊕ ι => Sum.rec (motive := fun x => MixedSampleSpace → Sum.elim Γ Δ x) Z Z' x) := by
  refine ⟨fun x => ?_, fun c => ?_⟩
  · cases x with
    | inl j => exact (hi j).1
    | inr j => exact (hi j).2.1
  · have e1 : eventProbability (fun ω => ∀ x : ι ⊕ ι, Sum.rec (motive := fun x => MixedSampleSpace → Sum.elim Γ Δ x) Z Z' x ω = c x) =
        eventProbability (fun ω => ∀ j, pairVariables (Z j) (Z' j) ω = (c (Sum.inl j), c (Sum.inr j))) := by
      refine propextSubmoduleEq fun ω => ?_
      simp only [Sum.forall, pairVariables]
      exact ⟨fun h j => Prod.ext (h.1 j) (h.2 j),
        fun h => ⟨fun a => congrArg Prod.fst (h a), fun b => congrArg Prod.snd (h b)⟩⟩
    have e2 := hP.2 fun j => (c (Sum.inl j), c (Sum.inr j))
    simp only at e2
    refine e1.trans (e2.trans ?_)
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (propextSubmoduleEq fun ω => ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩).trans
      ((hi j).2.2 (c (Sum.inl j)) (c (Sum.inr j)))

end ZeroFreeHalfPlane
