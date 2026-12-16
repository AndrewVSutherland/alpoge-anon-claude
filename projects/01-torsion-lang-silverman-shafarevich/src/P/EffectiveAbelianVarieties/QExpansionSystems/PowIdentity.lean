import P.EffectiveAbelianVarieties.QExpansionSystems.OnePosFactorial
import P.EffectiveAbelianVarieties.LevelThetaRelations.FactorialDvdMulRight
import P.EffectiveAbelianVarieties.QExpansionSystems.FoundationsLemmas

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Arithmetic.AbelianHeights MvPolynomial

private theorem powIdentity_179 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (h : SiegelImpl τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → CharZeroDerivationRankGermData g M) :
    inrInl_10 M f (τ, z) = matrixElim M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (expInProof_2 M τ z (f s)) fun j =>
      fderiv ℂ (fun w => expInProof_2 M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, matrixElim, ← e, inrInl_10]
  congr 1
  ext s t
  cases t with
  | none => simp [inlIsRight, elimInProof_22]
  | some j =>
    have d := ((differentiableGt h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, inlIsRight, elimInProof_22, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem factorialUnfold : ArithmeticAbelianHeightsCondition_17 := by
  intro g
  refine ⟨factorialInProof_23 g, ?_, fun M hM hd τ h L _ _ i y hy hζ => ((factorialDvdMulRight_2 g M hM hd).1 τ h L i y hy hζ).1.ge⟩
  unfold factorialInProof_23 factorialInProof factorialInProof_6
  positivity

theorem powIdentity_268 : ArithmeticAbelianHeightsCondition_31 := by
  intro g
  obtain ⟨N, hN, h⟩ := onePosFactorial g
  refine ⟨N, hN, fun M hM hd f => ?_⟩
  obtain ⟨q, hq, e⟩ := (h M hM hd).2.1 f
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  rw [← powIdentity_179 hτ]
  convert e ((τ, z), s, t) hτ using 4
  ext r
  cases r <;> rfl

end ExplicitAbelianVarieties
