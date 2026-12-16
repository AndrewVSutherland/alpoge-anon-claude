import P.ArithmeticMiyaokaYau.BranchFrames.ParFrame
import P.ArithmeticMiyaokaYau.BranchFrames.FinParam

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition
open scoped Classical

theorem toNatFin : LiftLamConditionCondition := by
  intro o minAnalyticAt k K _ _ _ _ X s b hb L
  have pd := minAnalyticAt.toNatInProof k K
  have cl := o.evalEqPow.aevalEqAlgebraMap
  have fin := addIdentityFiniteIUnion cl o.val.cardIffValuationIdentity hb L
  have h (c : k) := pd.zeros _ (sub_ne_zero.mpr (algebraMapDistinct_3 X c))
  have le (c : k) : (h c).1.toFinset.card ≤ asIdealEqP X := by
    rw [← Set.ncard_eq_toFinset_card _ (h c).1]
    refine (h c).2.1.trans ?_
    rw [sub_eq_add_neg, ← map_neg]
    exact (pd.add _ _).trans (by rw [pd.const, (pd.rank _ (algebraMapDistinct_3 X)).1]; rfl)
  refine ⟨fin.toFinset.card, ?_, fun i => fin.toFinset.equivFin.symm i, ?_⟩
  · refine le_trans (Finset.card_le_card (t := Finset.univ.biUnion fun t : Fin s × Fin s × Fin (L + 1) =>
      (h (b t.1 + (t.2.2 : ℕ) * (b t.2.1 - b t.1))).1.toFinset) fun y hy => ?_) ?_
    · obtain ⟨h1, -, i, j, l, hl, h2⟩ := fin.mem_toFinset.mp hy
      exact Finset.mem_biUnion.mpr ⟨(i, j, ⟨l, by omega⟩), Finset.mem_univ _,
        (Set.Finite.mem_toFinset _).mpr (h2 ▸ cl.ratFunc_2 k K y _ h1)⟩
    · exact (Finset.card_biUnion_le_card_mul _ _ _ fun t _ => le _).trans (by simp [mul_assoc])
  · ext y
    exact ⟨fun ⟨i, e⟩ => e ▸ fin.mem_toFinset.mp (fin.toFinset.equivFin.symm i).2,
      fun hy => ⟨fin.toFinset.equivFin ⟨y, fin.mem_toFinset.mpr hy⟩, by simp⟩⟩

end Arithmetic.EffectiveFormImpl
