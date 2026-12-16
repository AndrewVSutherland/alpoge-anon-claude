import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace xMembership_31

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def algebraMapIdentity {p : ℕ} (τ : Fin p → K) : IntermediateField L K :=
  (algebraicClosure (IntermediateField.adjoin L (Set.range τ)) K).restrictScalars L

theorem xMembership_61 {p : ℕ} (τ : Fin p → K) (x : K) :
    x ∈ algebraMapIdentity (L := L) τ ↔ IsAlgebraic (IntermediateField.adjoin L (Set.range τ)) x := by
  rw [algebraMapIdentity, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem nontrivialTensorProduct {p : ℕ} (τ : Fin p → K) (x : K) (hx : IsAlgebraic (algebraMapIdentity (L := L) τ) x) :
    x ∈ algebraMapIdentity (L := L) τ := by
  set F' := IntermediateField.adjoin L (Set.range τ)
  have h1 : IsAlgebraic (algebraicClosure F' K) x := hx
  have h2 : x ∈ algebraicClosure (algebraicClosure F' K) K := mem_algebraicClosure_iff.2 h1
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at h2
  obtain ⟨a, rfl⟩ := h2
  exact a.2

theorem xMembershipIsAlgebraicAlgebraMapMem {p : ℕ} (τ : Fin p → K) (a : Fin p) : τ a ∈ algebraMapIdentity (L := L) τ :=
  (xMembership_61 τ _).2 (isAlgebraic_algebraMap (R := IntermediateField.adjoin L (Set.range τ))
    (⟨τ a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩ :
      IntermediateField.adjoin L (Set.range τ)))

theorem isTranscendenceBasisInProof_2 {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent L τ) :
    IsTranscendenceBasis L (fun a => (⟨τ a, xMembershipIsAlgebraicAlgebraMapMem τ a⟩ : algebraMapIdentity (L := L) τ)) := by
  set E := algebraMapIdentity (L := L) τ
  set τ₀ : Fin p → E := fun a => ⟨τ a, xMembershipIsAlgebraicAlgebraMapMem τ a⟩
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨AlgebraicIndependent.of_comp E.val hτ, ⟨fun e => ?_⟩⟩
  set Rx := Algebra.adjoin L (Set.range τ₀)
  have hmapImpl : Rx.map E.val = Algebra.adjoin L (Set.range τ) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  let φ : Rx ≃+* Algebra.adjoin L (Set.range τ) :=
    (Rx.equivMapOfInjective E.val Subtype.val_injective).toRingEquiv.trans
      (Subalgebra.equivOfEq _ _ hmapImpl).toRingEquiv
  have he : IsAlgebraic (Algebra.adjoin L (Set.range τ)) (E.val e) :=
    (IntermediateField.isAlgebraic_adjoin_iff).1 ((xMembership_61 τ _).1 e.2)
  exact (isAlgebraic_ringHom_iff_of_comp_eq φ E.val.toRingHom Subtype.val_injective
    (by ext r; rfl)).1 he

end xMembership_31

theorem xMembership_31 : ArithmeticCondition_387 := by
  intro hAlgebraMapMemO hSub L K _ _ _ _ X Δ p m τ f hSLeUniv
  obtain ⟨hτ, hf, -⟩ := hAlgebraMapMemO L K X Δ p m τ f hSLeUniv
  exact ⟨xMembership_31.algebraMapIdentity τ, fun a => ⟨τ a, xMembership_31.xMembershipIsAlgebraicAlgebraMapMem τ a⟩,
    fun i => ⟨f i, (xMembership_31.xMembership_61 τ _).2 (hf i)⟩, hSub L K _ ⟨X⟩,
    xMembership_31.nontrivialTensorProduct τ, xMembership_31.isTranscendenceBasisInProof_2 τ hτ, fun _ => rfl,
    fun _ => rfl⟩

end Arithmetic.GeneralTypeModels
