import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.ProveClosedDistanceConstraints2
set_option autoImplicit false
open IntermediateField FunctionFieldHeights GrpAlgebraicClosureTheory EquationIffNonsingularOfEventuallyTheory EffectiveEliminationInputs.EffectiveForm
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace GrpLeadingCoeffNeZeroTheory

def AckMatrixCondition : Prop := (∀ j j' x x', j ≤ j' → x ≤ x' → A j x ≤ A j' x') ∧ (∀ j x, EffectiveElimination.T 99 x ≤ A j x) ∧
  (∀ j n x y, n ≤ y + 99 → x ≤ y → (A j)^[n] x ≤ A (j + 1) y) ∧ ∀ j x, 2 ≤ x → A j x ≤ ack (j + 5) x
def PrimrecPrimrecRelCondition_2 : Prop := ∀ g, {a | matrixInProof_2 g a}.encard ≤ (EffectiveElimination.T 10 g : ℕ) ∧ (∀ a, matrixInProof_2 g a → affineHeightEqLogHeight a ≤ g + 1) ∧
  (∀ a ∈ intermediateFieldAlgebraicNumbers_2 g, affineHeightEqLogHeight a ≤ g → matrixInProof_2 (EffectiveElimination.T 20 g) a) ∧ (∀ a, CardNatAbsCondition g a → matrixInProof_2 (g + 2) a) ∧ (∀ q : ℤ, q.natAbs ≤ g → matrixInProof_2 (g + 1) q) ∧
  (∀ a, (∀ s : AlgebraicNumbersImpl ≃ₐ[ℚ] AlgebraicNumbersImpl, (∀ c, matrixInProof_2 g c → s c = c) → s a = a) → a ∈ intermediateFieldAlgebraicNumbers_2 g) ∧
  ∃ _ : NumberField (intermediateFieldAlgebraicNumbers_2 g), Module.finrank ℚ (intermediateFieldAlgebraicNumbers_2 g) ≤ EffectiveElimination.T 15 g ∧ (NumberField.discr (intermediateFieldAlgebraicNumbers_2 g)).natAbs ≤ EffectiveElimination.T 20 g
def AffineHeightInlIdentityCondition : Prop := (∀ a b : AlgebraicNumbersImpl, 0 ≤ affineHeightEqLogHeight a ∧ affineHeightEqLogHeight (a + b) ≤ affineHeightEqLogHeight a + affineHeightEqLogHeight b + 1 ∧ affineHeightEqLogHeight (a * b) ≤ affineHeightEqLogHeight a + affineHeightEqLogHeight b ∧ ∀ n : ℤ, affineHeightEqLogHeight (a ^ n) = n.natAbs * affineHeightEqLogHeight a) ∧
  ∀ (κ : Type) [Fintype κ] (g : ℕ) (w : κ → AlgebraicNumbersImpl), (∀ P, Bounded g P → affineHeightEqLogHeight (aeval w P) ≤ g * (∑ l, affineHeightEqLogHeight (w l) + 1)) ∧
    ∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : AlgebraicNumbersImpl), NatDegreeBoundedDegreeCondition g P → P.map (aeval w).toRingHom ≠ 0 →
      P.eval₂ (aeval w).toRingHom a = 0 → affineHeightEqLogHeight a ≤ (2 * g + 2) * (∑ l, affineHeightEqLogHeight (w l) + 1)
def CharZeroFamCondition : Prop := ∀ (L τ κ : Type) [Field L] [Algebra AlgebraicNumbersImpl L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L),
  AlgebraicIndependent AlgebraicNumbersImpl y → card τ ≤ g → card κ ≤ g → (∀ l, TotalDegreeCondition y g (w l)) →
  (∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : L), NatDegreeBoundedDegreeCondition g P → P.map (aeval w).toRingHom ≠ 0 →
    P.eval₂ (aeval w).toRingHom a = 0 → TotalDegreeCondition y (EffectiveElimination.T 20 g) a) ∧ (∀ a, QuotOfSize g w a → TotalDegreeCondition y (EffectiveElimination.T 20 g) a) ∧
  (∀ a, AlgebraicIndependent AlgebraicNumbersImpl w → TotalDegreeCondition w g a → TotalDegreeCondition y (EffectiveElimination.T 20 g) a) ∧
  (¬ AlgebraicIndependent AlgebraicNumbersImpl w → Exceptional (EffectiveElimination.T 20 g) w) ∧ (1 ≤ g → ∀ t, TotalDegreeCondition y g (y t)) ∧ ∀ c, matrixInProof_2 g c → TotalDegreeCondition y g (algebraMap AlgebraicNumbersImpl L c)
def FiniteDimensionalFinrankCondition_2 : Prop := subringInProof_3 fun Ω _ _ _ _ G M => (∀ g u, g ≤ G → TotalDegreeCondition M.y g u → M.SrcCompatAevalIffTgtData u ∧ (M.val u = 0 → u = 0)) ∧
  (∀ (κ : Type) (w : κ → Ω), (∀ l, M.SrcCompatAevalIffTgtData (w l)) → (∀ P : MvPolynomial κ AlgebraicNumbersImpl, M.SrcCompatAevalIffTgtData (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧ ∀ P : MvPolynomial κ ℤ, M.SrcCompatAevalIffTgtData (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧
  (∀ u, M.SrcCompatAevalIffTgtData u → M.val u ≠ 0 → M.SrcCompatAevalIffTgtData u⁻¹ ∧ M.val u⁻¹ = (M.val u)⁻¹) ∧
  ∀ (p : Polynomial Ω) (p' : Polynomial AlgebraicNumbersImpl) (c : AlgebraicNumbersImpl), (∀ i, M.SrcCompatAevalIffTgtData (p.coeff i) ∧ M.val (p.coeff i) = p'.coeff i) → p' ≠ 0 →
    p'.eval c = 0 → ∃ z, p.eval z = 0 ∧ M.SrcCompatAevalIffTgtData z ∧ M.val z = c
end GrpLeadingCoeffNeZeroTheory
