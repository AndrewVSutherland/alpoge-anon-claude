import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace ArbitrarySumSingleIndexTheory

private theorem pEqQ_29 {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : PlaceImpl k F}
    (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

private theorem finsuppEqMul {k F : Type} [Field k] [Field F] [Algebra k F] (P : PlaceImpl k F)
    (n : ℤ) : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P n : EqnLocallyOpensToBaseData k F) = n := by
  simp [EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_single_index]

end ArbitrarySumSingleIndexTheory

open ArbitrarySumSingleIndexTheory in
theorem hderivLiftHlengthMap : GenusFinrankCondition → InfinitePlaceCondition → FrameConditionCondition_7 := by
  intro hderivLift haveILimUnder hlength _ hPl _ _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hC hC' sumElimInProof_5
  have := hC
  have := hC'
  have : Nonempty (PlaceImpl k F) := by
    have := haveILimUnder k F
    infer_instance
  obtain P := Classical.arbitrary (PlaceImpl k F)
  obtain ⟨P', hP', hU⟩ := (hPl k F k' F' hC hC' sumElimInProof_5).2 P
  set n : ℤ := ((2 * genusImpl k F + 2 * genusImpl k' F' : ℕ) : ℤ) with hn
  have h1 : ∀ (Q : PlaceImpl k F) (Q' : PlaceImpl k' F'), Q'.R.comap (algebraMap F F') = Q.R →
      (Finsupp.single P' n : EqnLocallyOpensToBaseData k' F') Q' = (Finsupp.single P n : EqnLocallyOpensToBaseData k F) Q := by
    intro Q Q' hQ
    by_cases hq : P = Q
    · subst hq
      simp [hU Q' hQ]
    · have hq' : P' ≠ Q' := by
        rintro rfl
        exact hq (pEqQ_29 (hP'.symm.trans hQ))
      simp [hq, hq']
  have h2 : ∀ Q' : PlaceImpl k' F', (∀ Q : PlaceImpl k F, Q'.R.comap (algebraMap F F') ≠ Q.R) →
      (Finsupp.single P' n : EqnLocallyOpensToBaseData k' F') Q' = 0 := by
    intro Q' hQ
    have hq : P' ≠ Q' := by
      rintro rfl
      exact hQ P hP'
    simp [hq]
  have hEqImpl := hlength k F k' F' hC hC' sumElimInProof_5 _ _ h1 h2
  have hF := hderivLift k F (Finsupp.single P n) (by rw [finsuppEqMul]; omega)
  have hF' := hderivLift k' F' (Finsupp.single P' n) (by rw [finsuppEqMul]; omega)
  rw [finsuppEqMul] at hF hF'
  rw [hEqImpl] at hF'
  omega

end Arithmetic.FunctionFieldCurves
