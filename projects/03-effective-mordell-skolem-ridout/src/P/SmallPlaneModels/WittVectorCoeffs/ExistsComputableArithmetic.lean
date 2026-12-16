module
public import P.SmallPlaneModels.AdmissibleFamilies.SizeHm
public import P.SmallPlaneModels.AdmissibleFamilies.IterateOneFactorial
public import P.SmallPlaneModels.WittVectorCoeffs.SizeCondition

@[expose] public section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm

theorem jumpInProof_21 {G : ℕ → ℕ} (h : MvPolynomialCardCondition_11 G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    NumberFieldFinrankCondition_104 g d (jump^[15] G (g + d) : ℕ) := by
  rw [show 15 = 6 + 9 from rfl, Function.iterate_add_apply]
  exact jumpInProof_29 (h.1.valuationConditionEffectiveForm 9) (jumpInProof_28 h evalIdentityLogCondition) hg d

theorem existsComputableArithmetic {G : ℕ → ℕ} (hG : Computable G) (h : MvPolynomialCardCondition_11 G) :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → NumberFieldFinrankCondition_104 g d (A g d) :=
  ⟨fun g d => jump^[15] G (g + d), (computableArithmetic hG 15).comp Primrec.nat_add.to_comp,
    fun _ d hg => jumpInProof_21 h hg d⟩

end Arithmetic.CurveReduction
