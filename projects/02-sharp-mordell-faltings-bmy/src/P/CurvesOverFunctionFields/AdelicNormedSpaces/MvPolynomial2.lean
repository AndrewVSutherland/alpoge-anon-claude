import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField

theorem mvPolynomialInProof_283 : PlaceConditionCondition := by
  intro hc hL hR _ _ hS L Ω _ _ _ t hb a ha
  obtain ⟨N, -, haN, -⟩ := hL L Ω t hb GenElimCondition.numberFieldEqOne {a}
  obtain ⟨hInjBound, π, hπ⟩ := hR L Ω t hb N
  have := hInjBound
  have hordImpl := hπ.2.2
  set a' : N.1 := ⟨a, haN a (Finset.mem_singleton_self a)⟩
  have ha' : a' ≠ 0 := fun h => ha (congrArg Subtype.val h)
  set ψ : PlaceImpl L N.1 →₀ ℝ := (evalLePow L a').mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero with hψ
  have hfunImpl : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (b.1 a)) = fun b => ψ (π b) * b.mvPolynomialIdentity N := by
    funext b
    rw [hψ, Finsupp.mapRange_apply, valuationIdentityIdentity_4 hc.ratFunc_4 ha', ← hordImpl b a']
  obtain ⟨hDslopeIdentity, spanUniv_33⟩ := hS L Ω t hb N π hπ ψ
  rw [hfunImpl]
  refine ⟨hDslopeIdentity, ?_⟩
  rw [spanUniv_33]
  have hsum : ψ.sum (fun _ x => x) = ((evalLePow L a').asIdealEqP : ℝ) := by
    rw [hψ, Finsupp.sum_mapRange_index (fun _ => rfl), EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum, Finsupp.sum,
      Int.cast_sum]
  rw [hsum, hc.arithmeticCondition_2 L N.1 a' ha']
  simp

end Arithmetic.FunctionFieldCurves
