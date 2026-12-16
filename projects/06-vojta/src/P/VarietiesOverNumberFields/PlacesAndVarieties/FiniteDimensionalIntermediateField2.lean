module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.ElimGtPow2
public import P.VarietiesOverNumberFields.PlacesAndVarieties.FiniteDimensionalIntermediateField
public import P.VarietiesOverNumberFields.PlacesAndVarieties.NLePow

@[expose] public section

namespace Arithmetic.CompleteVarieties

open ArithmeticCondition_82 in
theorem finiteDimensionalIntermediateField : ArithmeticCondition_82 := by
  intro hden htrImpl k K ι _ _ _ _ _ n τ b hτ hfg
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K :=
    finiteDimensionalIntermediateField_5 hτ hfg
  set d := Module.finrank (IntermediateField.adjoin k (Set.range τ)) K
  let β := Module.finBasis (IntermediateField.adjoin k (Set.range τ)) K
  let b' : ι ⊕ Fin d ⊕ Unit → K := Sum.elim b (Sum.elim (fun a => (β a : K)) fun _ => 1)
  obtain ⟨q, c, hq0Impl, hRenameInl_2⟩ := hden k K (ι ⊕ Fin d ⊕ Unit) n τ b' hτ
  have hq : ValuationSubringAlgebraMapCondition_9 k τ c (MvPolynomial.aeval τ q) := by
    simpa [b'] using hRenameInl_2 (Sum.inr (Sum.inr ()))
  have hqb : ∀ i, ValuationSubringAlgebraMapCondition_9 k τ c (MvPolynomial.aeval τ q * b i) := fun i => by
    simpa [b'] using hRenameInl_2 (Sum.inl i)
  have hMvPowerSeriesIdentity_2 : ∀ a, ValuationSubringAlgebraMapCondition_9 k τ c (MvPolynomial.aeval τ q * β a) := fun a => by
    simpa [b'] using hRenameInl_2 (Sum.inr (Sum.inl a))
  have hs0 : MvPolynomial.aeval τ q ≠ 0 := fun h => hq0Impl (hτ.1.eq_zero_of_aeval_eq_zero q h)
  refine ⟨d * (c + 1) ^ n, fun e N f hf hfb => ?_⟩
  have fMembership : ∀ j a, ValuationSubringAlgebraMapCondition_9 k τ (c * (e + 1))
      (MvPolynomial.aeval τ q ^ (e + 1) * f j * β a) := fun j a =>
    elimGtPow hq hqb (hMvPowerSeriesIdentity_2 a) (hfb j)
  choose Q hDegreeEqWithBot hTraceEqFinrank using fun j a => htrImpl k K n (c * (e + 1)) τ _ hτ.1 (fMembership j a)
  have hN := nLePow_13 β (pow_ne_zero (e + 1) hs0) hf Q hDegreeEqWithBot hTraceEqFinrank
  calc N ≤ d * (c * (e + 1) + 1) ^ n := hN
    _ ≤ d * ((c + 1) * (e + 1)) ^ n := by
        gcongr
        nlinarith
    _ = d * (c + 1) ^ n * (e + 1) ^ n := by rw [mul_pow, mul_assoc]

end Arithmetic.CompleteVarieties
