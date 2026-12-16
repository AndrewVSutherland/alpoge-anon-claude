module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition
open MvPolynomial Module AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

open Classical in
def corollariesLogCotangent_2 (W : ι → C) (i : ι) : C := if W i = 0 then 1 else W i

theorem valueNeZero_312 (W : ι → C) (i : ι) : corollariesLogCotangent_2 W i ≠ 0 := by
  unfold corollariesLogCotangent_2
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem genMembership_11 (W : ι → C) (i : ι) : corollariesLogCotangent_2 W i ∈ gen W := by
  unfold corollariesLogCotangent_2
  split_ifs
  · exact one_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

def cardInProof_20 (W : ι → C) : Fin (Fintype.card ι + 1) → C :=
  Fin.cons 1 fun b => corollariesLogCotangent_2 W ((Fintype.equivFin ι).symm b)

theorem cardMemGen (W : ι → C) (b : Fin (Fintype.card ι + 1)) : cardInProof_20 W b ∈ gen W := by
  induction b using Fin.cases with
  | zero => simp [cardInProof_20]
  | succ b => simpa [cardInProof_20] using genMembership_11 W _

theorem intermediateFieldEqGen (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (cardInProof_20 W)) = gen W := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨b, rfl⟩
    exact cardMemGen W b
  · rintro _ ⟨i, rfl⟩
    by_cases hi : W i = 0
    · rw [hi]; exact zero_mem _
    · refine IntermediateField.subset_adjoin _ _ ⟨(Fintype.equivFin ι i).succ, ?_⟩
      simp [cardInProof_20, corollariesLogCotangent_2, hi]

def imLmEqReLm (W : ι → C) (b : Fin (Fintype.card ι + 1)) : gen W := ⟨cardInProof_20 W b, cardMemGen W b⟩

theorem intermediateFieldEqTop_9 (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (imLmEqReLm W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (imLmEqReLm W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact (intermediateFieldEqGen W).symm ▸ z.2
  obtain ⟨z', hz', hzzImpl⟩ := hz
  exact (Subtype.ext hzzImpl : z' = z) ▸ hz'

def rootSharpMordellConjecture_2 (W : ι → C) {n : ℕ} (aevalEqPolynomial : Basis (Fin n) (gen W) (Derivation ℚ (gen W) (gen W))) : Pair where
  K := gen W
  M := Fintype.card ι
  x := imLmEqReLm W
  x_zero := Subtype.ext (by simp [imLmEqReLm, cardInProof_20])
  x_ne b h := by
    have h' : cardInProof_20 W b = 0 := congrArg Subtype.val h
    induction b using Fin.cases with
    | zero => simp [cardInProof_20] at h'
    | succ b => exact valueNeZero_312 W _ (by simpa [cardInProof_20] using h')
  hIntermediateFieldEqTop := intermediateFieldEqTop_9 W
  n := n
  aevalEqPolynomial := aevalEqPolynomial
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def cardInProof_19 (T₀ : Finset ι) (s : Fin T₀.card) : Fin (Fintype.card ι + 1) :=
  (Fintype.equivFin ι (T₀.equivFin.symm s : ι)).succ

end Corollaries.LogCotangent.GPointConditionCondition
