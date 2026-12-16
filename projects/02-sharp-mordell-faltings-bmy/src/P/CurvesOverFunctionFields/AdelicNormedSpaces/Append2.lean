import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ExpLenBound

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.PairBothTheory

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def appendInProof_3 (j : V ≃+ V') (e : Fin r → V) : Fin (r + r) → V × V' :=
  Fin.append (fun i => (e i, 0)) (fun i => (0, (j ∘ e) i))

theorem appendEqCastAdd (j : V ≃+ V') (e : Fin r → V) (a : Fin (r + r) → Ω) :
    ∑ i, a i • appendInProof_3 j e i =
      (∑ i, a (Fin.castAdd r i) • e i, ∑ i, a (Fin.natAdd r i) • (j ∘ e) i) := by
  rw [Fin.sum_univ_add]
  ext <;> simp only [appendInProof_3, Fin.append_left, Fin.append_right, Prod.fst_sum, Prod.snd_sum, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero, add_zero, zero_add]

theorem appendEqSum_2 (j : V ≃+ V') (e : Fin r → V) (x y : Fin r → Ω) :
    ∑ i, Fin.append x y i • appendInProof_3 j e i = (∑ i, x i • e i, ∑ i, y i • (j ∘ e) i) := by
  rw [appendEqCastAdd]
  simp only [Fin.append_left, Fin.append_right]

theorem linearIndependentAppend {j : V ≃+ V'} {e : Fin r → V} (he : LinearIndependent Ω e)
    (hje : LinearIndependent Ω (j ∘ e)) : LinearIndependent Ω (appendInProof_3 j e) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [appendEqCastAdd] at ha
  have h1 := Fintype.linearIndependent_iff.mp he _ (congrArg Prod.fst ha)
  have h2 := Fintype.linearIndependent_iff.mp hje _ (congrArg Prod.snd ha)
  intro i
  induction i using Fin.addCases with
  | left i => exact h1 i
  | right i => exact h2 i

theorem submoduleEqBoth (j : V ≃+ V') (e : Fin r → V) :
    Submodule.span Ω (Set.range (appendInProof_3 j e)) = both Ω j e := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [appendInProof_3, Fin.append_left]
      exact Submodule.mem_prod.mpr ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.zero_mem _⟩
    | right i =>
      simp only [appendInProof_3, Fin.append_right]
      exact Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, Submodule.subset_span ⟨i, rfl⟩⟩
  · rintro ⟨v, w⟩ hvw
    obtain ⟨hvImpl, hw⟩ := Submodule.mem_prod.mp hvw
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hvImpl
    obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
    rw [← appendEqSum_2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem finrankEqAdd_7 {j : V ≃+ V'} {e : Fin r → V} (he : LinearIndependent Ω e)
    (hje : LinearIndependent Ω (j ∘ e)) : finrank Ω (both Ω j e) = r + r := by
  rw [← submoduleEqBoth, finrank_span_eq_card (linearIndependentAppend he hje), Fintype.card_fin]

theorem appendGt_2 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {j : V ≃+ V'}
    {e : Fin r → V} (h : UnivSupCondition b ν e) (h' : UnivSupCondition b ν' (j ∘ e)) :
    UnivSupCondition b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (appendInProof_3 j e) := by
  intro a
  rw [appendEqCastAdd]
  simp only
  rw [h, h']
  apply le_antisymm
  · apply sup_le <;> apply Finset.sup_le <;> intro i _
    · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ (Fin.castAdd r i))
    · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ (Fin.natAdd r i))
  · apply Finset.sup_le
    intro i _
    induction i using Fin.addCases with
    | left i =>
      exact le_sup_of_le_left (Finset.le_sup (f := fun i => b (a (Fin.castAdd r i))) (Finset.mem_univ i))
    | right i =>
      exact le_sup_of_le_right (Finset.le_sup (f := fun i => b (a (Fin.natAdd r i))) (Finset.mem_univ i))

end Arithmetic.FunctionFieldCurves.Pair.PairBothTheory
