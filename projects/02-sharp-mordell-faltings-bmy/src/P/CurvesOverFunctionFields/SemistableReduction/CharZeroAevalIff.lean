import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module
open scoped NNReal Classical

private theorem valueEqZero_2 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (cl : CardInjectiveSupportMonomialPrimes)
    (P : PlaceImpl k F) : P.val 0 = 0 := (P.iffAlgebraMap cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem aNeZero {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    {P : PlaceImpl k F} {a : F} (h : P.valuationIdentity a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuationEqWithZero

theorem charZeroAevalIff : ArithmeticCondition_197 := by
  intro cl k F _ _ _ hc X P
  have : CharZero k := hc.charZeroInProof
  have hz := P.evalIdentity_6 cl.ratFunc_3
  set z := P.aevalIff_4
  have hz0Impl : z ≠ 0 := aNeZero (P := P) (by omega)
  obtain ⟨hD, hK⟩ := X.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 P hz
  have keep : ∀ f, P.oneLeFinrank 0 f → P.oneLeFinrank 0 ((X.D z)⁻¹ * X.D f) := fun f hf =>
    (cl.placeCondition_2 k F P _).1 ((cl.ratFunc_11 k F P z (((X.D z)⁻¹ • X.D).restrictScalars ℤ) 0 hz fun c => by simp).1.2
      (by simp [hD]) f ((cl.placeCondition_2 k F P _).2 hf))
  have hinv : P.valuationIdentity (X.D z)⁻¹ = X.K P := by rw [P.orderIdentity cl.unfoldVAdd hD, hK]
  refine ⟨fun c h => ?_, fun h => ?_, fun u c hu hn => ?_⟩
  · have := X.hD
    rw [h] at this
    simp at this
  · have := keep _ h
    rwa [X.hD, mul_one, P.valuationIdentityIff (inv_ne_zero hD), hinv] at this
  · have hDt : X.D (u • X.x + algebraMap k F c) = algebraMap k F u := by
      simp [X.hD, Algebra.algebraMap_eq_smul_one]
    generalize u • X.x + algebraMap k F c = t at hn hDt
    have ht : t ≠ 0 := aNeZero hn
    obtain ⟨s, hs0, hs, htsImpl⟩ : ∃ s, s ≠ 0 ∧ P.valuationIdentity s = 0 ∧ t = z ^ P.valuationIdentity t * s := by
      refine ⟨t / z ^ P.valuationIdentity t, div_ne_zero ht (zpow_ne_zero _ hz0Impl), ?_, (mul_div_cancel₀ _ (zpow_ne_zero _ hz0Impl)).symm⟩
      rw [P.valuationIdentityIdentity_2 cl.unfoldVAdd ht (zpow_ne_zero _ hz0Impl), P.valuationIdentityIdentity cl.unfoldVAdd hz0Impl, hz]
      ring
    generalize P.valuationIdentity t = n at hn htsImpl
    have hn' : (n : k) ≠ 0 := by exact_mod_cast hn
    have e : algebraMap k F u * (X.D z)⁻¹ =
        algebraMap k F n * (z ^ (n - 1) * s) + z ^ n * ((X.D z)⁻¹ * X.D s) := by
      rw [← hDt, htsImpl, Derivation.leibniz, Derivation.leibniz_zpow]
      simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
      field_simp
      ring
    have h1 : P.valuationIdentity (algebraMap k F n * (z ^ (n - 1) * s)) = n - 1 := by
      rw [P.valuationIdentityIdentity_7 cl.unfoldVAdd cl.ratFunc hn', cl.unfoldVAdd k F P _ _ (zpow_ne_zero _ hz0Impl) hs0,
        P.valuationIdentityIdentity cl.unfoldVAdd hz0Impl, hz, hs]
      ring
    rw [← hinv, ← P.valuationIdentityIdentity_7 cl.unfoldVAdd cl.ratFunc hu, e]
    rcases P.algebraMapInProof_3 cl.unfoldVAdd (Or.inr (le_refl (P.valuationIdentity (z ^ n)))) (keep s (Or.inr hs.ge)) with h | h
    · rw [h, add_zero, h1]
    · rw [P.valuationIdentityIdentity cl.unfoldVAdd hz0Impl, hz] at h
      rw [P.valuationIdentityIdentity_9 cl (mul_ne_zero ((map_ne_zero _).2 hn') (mul_ne_zero (zpow_ne_zero _ hz0Impl) hs0)) (by omega), h1]

end Arithmetic.FunctionFieldCurves.NodalReduction
