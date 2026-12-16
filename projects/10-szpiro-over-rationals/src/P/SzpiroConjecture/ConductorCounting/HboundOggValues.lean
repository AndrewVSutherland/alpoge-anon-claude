module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

private theorem valueNeZero_417 {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]}
    {W : WeierstrassCurve ℤ_[p]} (hE : E.Δ ≠ 0) (hW : IsModelOf W E) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hE h

theorem hboundOggValues : CorollariesConductorCountCondition_9 := by
  intro hTypeInProof_12 frameInProof_98 p _ E hE W κ hW hκ
  have hbound := frameInProof_98 p W κ (valueNeZero_417 hE hW) hκ
  have hValuationSubringIdentity : oggValues E = {W.Δ.valuation + 1 - κ.componentCountImpl} := by
    ext f
    refine ⟨?_, fun hf => ⟨W, κ, hW, hκ, by rw [Set.mem_singleton_iff.mp hf]; omega⟩⟩
    rintro ⟨W', κ', hW', hκ', hf⟩
    obtain ⟨rfl, hvImpl⟩ := hTypeInProof_12 p E hE W W' κ κ' hW hW' hκ hκ'
    rw [Set.mem_singleton_iff]
    omega
  rw [conductorExponent, hValuationSubringIdentity, csInf_singleton]
  omega

end Corollaries.ConductorCount
