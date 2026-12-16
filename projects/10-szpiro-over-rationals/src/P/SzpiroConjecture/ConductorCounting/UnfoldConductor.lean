module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem isModelOfIff (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℚ_[p])
    (E : WeierstrassCurve ℚ_[p]) : IsModelOf W (C • E) ↔ IsModelOf W E := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D * C, by rw [mul_smul, hD]⟩
  · rintro ⟨D, hD⟩
    exact ⟨D * C⁻¹, by rw [mul_smul, inv_smul_smul, hD]⟩

private theorem oggValuesIdentity (C : VariableChange ℚ_[p]) (E : WeierstrassCurve ℚ_[p]) :
    oggValues (C • E) = oggValues E := by
  ext f
  simp only [oggValues, Set.mem_ofPred_eq, isModelOfIff]

private theorem baseChangeIdentity_4 (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    (C • E).baseChange ℚ_[p] = C.baseChange ℚ_[p] • E.baseChange ℚ_[p] :=
  (map_variableChange E C _).symm

theorem unfoldConductor : VariableChangeWeierstrassCurve := by
  intro C E
  unfold conductor conductorExponent
  refine finprod_congr fun p => ?_
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [baseChangeIdentity_4, oggValuesIdentity]

end Corollaries.ConductorCount
