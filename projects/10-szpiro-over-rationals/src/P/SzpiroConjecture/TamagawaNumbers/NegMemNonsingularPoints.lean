module

public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve

open Classical in
theorem negMemNonsingularPoints : CorollariesCondition_368 := by
  intro haddImpl p _ W _
  have neg_mem (P) (hP : P ∈ nonsingularPoints W) : -P ∈ nonsingularPoints W := by
    by_contra h
    exact haddImpl p W (-P) P h hP (by simpa using zeroMemNonsingularPoints W)
  let H : AddSubgroup (W.baseChange ℚ_[p]).toAffine.Point :=
    { carrier := nonsingularPoints W
      zero_mem' := zeroMemNonsingularPoints W
      add_mem' := fun {P Q} hP hQ ↦ by
        by_contra h
        exact haddImpl p W _ _ h (neg_mem Q hQ) (by simpa using hP)
      neg_mem' := fun {P} hP ↦ neg_mem P hP }
  exact congrArg SetLike.coe (AddSubgroup.closure_eq H)

end Corollaries
