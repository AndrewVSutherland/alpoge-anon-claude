module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open scoped NNReal ENNReal

public theorem leISupOfLeLe_4 {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ} {s : FieldPointAbsoluteValueStrictData} {φ : F} {x : Fin g → F}
    {v : Valuation F ℝ≥0} {t : ℝ≥0} (h : ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier φ x) t) : (t : ℝ≥0∞) ≤ valuationInProof_3 s φ x :=
  le_iSup₂_of_le v t (le_iSup (fun _ : ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier φ x) t => (t : ℝ≥0∞)) h)

public theorem liftENNReal : LiftCondition_223 := by
  intro lift E F _ _ _ _ _ _ s l g φ x σ hl hd hσ
  refine ENNReal.mul_le_of_forall_lt fun a ha b hb => ?_
  lift b to ℝ≥0 using hb.ne_top
  obtain ⟨v, t, ρ, hn, h₁, h₂, -⟩ := lift E F s l g φ x σ b hl hd hσ hb
  refine (mul_le_mul_left ha.le _).trans (le_trans ?_ (leISupOfLeLe_4 hn))
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_comm]
  exact (mul_le_mul_right h₂ _).trans h₁

end Arithmetic.AbelianHeights.Dual
