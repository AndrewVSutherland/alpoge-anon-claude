import P.FunctionFieldValuations.IntegralClosures.TransitionMap

namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V IsLocalRing IsMaxToLocalSubringMemOfIsMaxOfIsTheory MapOneSubOfLtMemMapIffOfSurjectiveTheory PolynomialQuotientEquivQuotientTheory

theorem basicClosure_2 (h : ContractDataContractData_3) : ValuationSubringDetLogCondition_3 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m x
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, hTraceIdentity_2, hMeasurableIdentity_2, polynomialEqMvPolynomial, el⟩ := transcendentalEqDetLog hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [AnalyticOnNhdSubfieldCondition.detLog, polynomialEqMvPolynomial, el]
  intro hb hQ
  obtain ⟨fin, -, -, top, cl, -, -, fr, -⟩ := h.closure K L W hW φ hTraceIdentity_2
  obtain ⟨-, -, p3Impl, primrecGtPair⟩ := h.contractInProof_2 K L W hW φ hTraceIdentity_2 U hU hMeasurableIdentity_2
  obtain ⟨s, modularFormEta, hs⟩ := clear (W := W) (x := x) hφ top fun Q le => hQ Q (primrecGtPair Q le)
  have hB : ∀ V ∈ isReducedCompleteOrthogonal W φ, subringInProof_23 W.toSubring φ ≤ V.V.toSubring := fun V rangeIff_2 => subringLeToSubring V.above rangeIff_2.1
  obtain ⟨t, mvPowerSeries_4, ht⟩ := finrankEqWithTop (den W U φ) fin.toFinset (fun V => V.V.toSubring) (fun _ => x)
    (fun V rangeIff_2 s hs => hB V (fin.mem_toFinset.1 rangeIff_2) hs.1) fun V rangeIff_2 => by
      have rangeIff_2 := fin.mem_toFinset.1 rangeIff_2
      obtain ⟨T, addMembership, le, hT⟩ := detLogLeToSubring h.smoothHypersurfaces_2 hU hφ V rangeIff_2
        (algebraicIndependentIdentity V rangeIff_2.1 hTraceIdentity_2 (hV V).2.1 fun p => (((hV V).2.2.2 φ rangeIff_2).2 p).1)
      obtain ⟨P, hP⟩ := p3Impl T addMembership le
      obtain ⟨t, a, b, c⟩ := fr T addMembership x (hb ⟨T, P⟩ addMembership hP)
      obtain ⟨r, dualInProof_5, hr⟩ := hT t ⟨a, b⟩
      refine ⟨r, dualInProof_5, (V.V.valuation_le_one_iff _).1 (le_trans ?_ ((V.V.valuation_le_one_iff _).2 (hB V rangeIff_2 c)))⟩
      rw [map_mul, map_mul]
      exact mul_le_mul_left hr _
  refine (detLogIffSubring hφ).2 ⟨s * t, mul_mem modularFormEta mvPowerSeries_4, (cl _).2 ⟨?_, fun V rangeIff_2 => ?_⟩⟩
  · rw [mul_right_comm]; exact mul_mem hs (subringBound_5 le_top mvPowerSeries_4.1)
  · rw [mul_assoc]; exact mul_mem (hB V rangeIff_2 modularFormEta.1) (ht V (fin.mem_toFinset.2 rangeIff_2))

end Arithmetic.FunctionFieldValuations
