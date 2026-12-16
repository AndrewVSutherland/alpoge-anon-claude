module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing
public import P.VarietiesOverNumberFields.PlacesAndVarieties.PlaceLeBound

@[expose] public section

namespace Arithmetic.CompleteVarieties

theorem valueHN : ArithmeticCondition_147 := by
  intro hL k _ _ V D l hl F _ _ _ P hP
  obtain ⟨U, f, s, t, hxU, hf, -, hb⟩ := hl P.pt
  obtain ⟨N, hN⟩ := ArithmeticCondition_147.placeLeBound fun j => P.value (t j)
  obtain ⟨N', hN'⟩ := hb N
  have hD : Variety.IsUnitAt P.pt (D.eqn P.pt) := not_not.1 hP
  have hu : Variety.IsUnitAt P.pt f := by
    simpa [div_mul_cancel₀ _ (D.eqnNeZero P.pt)] using (hf P.pt hxU).mul hD
  have hvImpl : P.value f ≠ 0 := P.valueIff.2 hu
  have hValueNonneg_61 : ((N' : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N'.ne_zero
  refine (((hL F).2.2.1 _ hvImpl).1.union ((hL F).2.2.1 _ hValueNonneg_61).1).subset fun w hw => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  have hB : w.bound N' = 1 := by simp [Place.bound, hc.2]
  have h := hN' F P w hxU hP fun j => hN w j
  rw [hB, Real.log_one, hc.1, Real.log_one, add_zero] at h
  exact hw (abs_nonpos_iff.1 h)

end Arithmetic.CompleteVarieties
