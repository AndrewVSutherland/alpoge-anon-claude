import P.FunctionFieldValuations.UltraproductFunctionFields.BoundedDegree

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds

open Polynomial in
theorem isAlgClosedOfExistsRoot (_ : ValuationData_2) : UltrafilterSurjectiveCondition_3 := by
  intro 𝒰 E _ K _ e he hE
  refine IsAlgClosed.of_exists_root K fun p hp hi => ?_
  obtain ⟨r, rfl, d, m⟩ := lifts_and_natDegree_eq_and_monic (f := e) (p := p)
    ((lifts_iff_coeff_lifts _).2 fun n => he.1 _) hp
  have : ∀ k, ∃ x, (r.map (Pi.evalRingHom E k)).IsRoot x := fun k => IsAlgClosed.exists_root _ (by
    rw [m.degree_map, degree_eq_natDegree m.ne_zero, d]
    exact_mod_cast hi.natDegree_pos.ne')
  choose x hx using this
  refine ⟨e x, ?_⟩
  have : r.eval x = 0 := funext fun k => by
    have := hx k
    rwa [IsRoot.def, show x k = Pi.evalRingHom E k x from rfl, eval_map_apply] at this
  rw [eval_map_apply, this, map_zero]

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
