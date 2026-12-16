module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ActIdentity
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework
namespace OptionEquivSumPUnitIffTrueTheory

section Lattice
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem arithmeticActionIdentity_15 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (x : α → M.W) :
    arithmeticAction M.W (reindexMatrix K e) x = x ∘ e.symm := by
  funext k
  rw [arithmeticActionEqSum, Finset.sum_eq_single (e.symm k)]
  · simp [reindexMatrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [reindexMatrix, this]
  · simp

theorem supportMonomialIdentity_23 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (U : β → M.Sub Unit) :
    (BinaryForms.piSubspace (U ∘ e)).map (reindexMatrix K e) = BinaryForms.piSubspace U := by
  ext y
  rw [SubmoduleSystem.Sub.specIffTop, BinaryForms.iffEquivIdentity]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    rw [BinaryForms.iffEquivIdentity] at hx
    have := hx (e.symm j)
    simpa [arithmeticActionIdentity_15] using this
  · intro hy
    refine ⟨y ∘ e, ?_, ?_⟩
    · rw [BinaryForms.iffEquivIdentity]
      intro a
      simpa using hy (e a)
    · rw [arithmeticActionIdentity_15]
      funext k
      simp

theorem supportMonomialIdentity_11 {α β : Type} [Fintype α] [Fintype β] (U : α → M.Sub Unit) (V : β → M.Sub Unit) :
    BinaryForms.piSubspace (Sum.elim U V) = (BinaryForms.piSubspace U).directSum (BinaryForms.piSubspace V) := by
  ext x
  rw [BinaryForms.iffEquivIdentity, SubmoduleSystem.Sub.directSumSubmodulesIffInl, BinaryForms.iffEquivIdentity, BinaryForms.iffEquivIdentity]
  constructor
  · intro h
    exact ⟨fun a => h (.inl a), fun b => h (.inr b)⟩
  · rintro ⟨h, h'⟩ (a | b)
    · exact h a
    · exact h' b

theorem supportMonomialIdentity_20 (V : Unit → M.Sub Unit) : BinaryForms.piSubspace V = V () := by
  ext x
  rw [BinaryForms.iffEquivIdentity]
  constructor
  · intro h
    have hx : (fun _ : Unit => x ()) = x := by funext u; rfl
    simpa [hx] using h ()
  · intro h u
    have hx : (fun _ : Unit => x u) = x := by funext v; rfl
    rw [hx]
    exact h

theorem supportMonomialEqBot {α : Type} [Fintype α] [IsEmpty α] (U : α → M.Sub Unit) : BinaryForms.piSubspace U = ⊥ := by
  ext x
  have hx : x = 0 := funext fun a => isEmptyElim a
  subst hx
  simp only [SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot, iff_true]
  exact Submodule.zero_mem _

end Lattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem supportMonomial_9 {α : Type} [Fintype α] (U : α → h.W.M.Sub Unit) (hU : ∀ j, h.W.IsStepGenerated (U j)) :
    h.W.IsStepGenerated (BinaryForms.piSubspace U) :=
  BinaryForms.KroneckerWordTheory.submoduleSystem hU

theorem subEqZero_16 {α : Type} [Fintype α] : h.onePoint (⊥ : h.W.M.Sub α) = 0 := by
  unfold Ext.onePoint
  rw [map_bot, h.deg.degEqZero, zero_div]

def SubSupportMonomialCondition_3 (α : Type) [Fintype α] : Prop :=
  ∀ U : α → h.W.M.Sub Unit, (∀ j, h.W.IsStepGenerated (U j)) → h.onePoint (BinaryForms.piSubspace U) = ∑ j, h.onePoint (U j)

theorem univEqEmptySumEmpty {α : Type} [Fintype α] [IsEmpty α] : SubSupportMonomialCondition_3 h α := by
  intro U _
  rw [supportMonomialEqBot, subEqZero_16, Finset.univ_eq_empty, Finset.sum_empty]

theorem sumUnique : SubSupportMonomialCondition_3 h Unit := by
  intro U _
  rw [supportMonomialIdentity_20, Fintype.sum_unique]

theorem supportMonomialInl {α β : Type} [Fintype α] [Fintype β] (ha : SubSupportMonomialCondition_3 h α) (hb : SubSupportMonomialCondition_3 h β) :
    SubSupportMonomialCondition_3 h (α ⊕ β) := by
  intro U hU
  have hw1 := supportMonomial_9 h (U ∘ Sum.inl) fun j => hU _
  have hw2Impl := supportMonomial_9 h (U ∘ Sum.inr) fun j => hU _
  calc h.onePoint (BinaryForms.piSubspace U) = h.onePoint ((BinaryForms.piSubspace (U ∘ Sum.inl)).directSum (BinaryForms.piSubspace (U ∘ Sum.inr))) := by
        rw [← supportMonomialIdentity_11, Sum.elim_comp_inl_inr]
    _ = ∑ a, h.onePoint (U (.inl a)) + ∑ b, h.onePoint (U (.inr b)) := by
        classical
        rw [Ext.directSumSubmodulesEqAdd_2 h _ _ hw1 hw2Impl, ha (U ∘ Sum.inl) fun j => hU _, hb (U ∘ Sum.inr) fun j => hU _]
        rfl
    _ = ∑ j, h.onePoint (U j) := (Fintype.sum_sum_type fun j => h.onePoint (U j)).symm

theorem supportMonomialMatrix_2 {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (ha : SubSupportMonomialCondition_3 h α) :
    SubSupportMonomialCondition_3 h β := by
  intro U hU
  classical
  have hw := supportMonomial_9 h (U ∘ e) fun j => hU _
  calc h.onePoint (BinaryForms.piSubspace U) = h.onePoint ((BinaryForms.piSubspace (U ∘ e)).map (reindexMatrix L e)) := by rw [supportMonomialIdentity_23]
    _ = h.onePoint (BinaryForms.piSubspace (U ∘ e)) := Ext.matrixIdentity_135 h e _ hw
    _ = ∑ a, h.onePoint (U (e a)) := ha (U ∘ e) fun j => hU _
    _ = ∑ b, h.onePoint (U b) := Equiv.sum_comp e (fun b => h.onePoint (U b))

theorem equivOptionEquivSumPUnit : ∀ n : ℕ, SubSupportMonomialCondition_3 h (Fin n)
  | 0 => univEqEmptySumEmpty h
  | n + 1 => supportMonomialMatrix_2 h ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)
      (supportMonomialInl h (equivOptionEquivSumPUnit n) (sumUnique h))

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem supportMonomialEqSum (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.IsStepGenerated (U j)) :
    h.onePoint (BinaryForms.piSubspace U) = ∑ j, h.onePoint (U j) :=
  supportMonomialMatrix_2 h (Fintype.equivFin κ).symm (equivOptionEquivSumPUnit h _) U hU

end OptionEquivSumPUnitIffTrueTheory
end ZeroFreeHalfPlane.Field
