module
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition6

@[expose] public section

namespace Arithmetic.CurveFunctionFields

theorem hOLeAntisymm : ValuationSubringCondition_17 := by
  intro F K _ _ _ _ O O' hO hO' hle
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨c, hc⟩ := hO'.2 x hx
  have hnon : x - algebraMap F K c ∈ O.nonunits :=
    (ValuationSubring.nonunits_le_nonunits.mpr hle) (O'.mem_nonunits_iff.mpr hc)
  have hmem : x - algebraMap F K c ∈ O :=
    (O.valuation_le_one_iff _).mp (le_of_lt (O.mem_nonunits_iff.mp hnon))
  simpa using O.add_mem _ _ hmem (hO.1 c)

end Arithmetic.CurveFunctionFields
