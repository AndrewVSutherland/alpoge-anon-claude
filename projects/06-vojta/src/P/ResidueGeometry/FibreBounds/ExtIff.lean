import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition3

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_76

variable {n : ℕ}

def extIffInProof_2 (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * cardEqT Bool n κ x y * b y

def extIffInProof_3 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem addIdentity_592 (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    extIffInProof_2 κ (a + a') b = extIffInProof_2 κ a b + extIffInProof_2 κ a' b := by
  simp only [extIffInProof_2, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem addIdentity_223 (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    extIffInProof_2 κ a (b + b') = extIffInProof_2 κ a b + extIffInProof_2 κ a b' := by
  simp only [extIffInProof_2, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem applyIteNNRealEq (κ : ℝ) (q r : Bool × Fin n) :
    extIffInProof_2 κ (extIffInProof_3 q) (extIffInProof_3 r) = cardEqT Bool n κ q r := by
  simp only [extIffInProof_2, extIffInProof_3, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem extIffEq (h : 0 < n) : arithmeticAllDegreesForm_4 (⟨0, h⟩ : Fin n) = extIffInProof_3 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_4, extIffInProof_3, Fin.ext_iff]

theorem addIdentity_575 {k : ℕ} (h : k + 1 < n) :
    arithmeticAllDegreesForm_4 (⟨k + 1, h⟩ : Fin n) = extIffInProof_3 (false, ⟨k + 1, h⟩) + extIffInProof_3 (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_4, extIffInProof_3, Fin.ext_iff]

theorem addIdentity_395 (h : 0 < n) :
    arithmeticAllDegreesForm_10 (⟨0, h⟩ : Fin n) = extIffInProof_3 (false, ⟨0, h⟩) + extIffInProof_3 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_10, extIffInProof_3, Fin.ext_iff]

theorem addIdentity_569 {k : ℕ} (h : k + 1 < n) :
    arithmeticAllDegreesForm_10 (⟨k + 1, h⟩ : Fin n) = (extIffInProof_3 (false, ⟨k + 1, h⟩) + extIffInProof_3 (true, ⟨k + 1, h⟩)) +
      (extIffInProof_3 (false, ⟨k, by omega⟩) + extIffInProof_3 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithmeticAllDegreesForm_10, extIffInProof_3, Fin.ext_iff]

end PrimeNeZeroCondition_76

open PrimeNeZeroCondition_76 in
theorem keyMatrix : PrimeNeZeroCondition_76 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j hZImpl hw
  have key : ∀ a b, conePairing (ξ Z w a) (ξ Z w b) = extIffInProof_2 κ a b := fun a b => hξ.gram Z w a b hZImpl hw
  rw [← matrixEqPow, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [extIffEq hj, addIdentity_395 hj]
    simp only [addIdentity_592, addIdentity_223, applyIteNNRealEq]
    simp [cardEqT]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [addIdentity_575 hj, addIdentity_569 hj]
    simp only [addIdentity_592, addIdentity_223, applyIteNNRealEq]
    simp [cardEqT]
    exact ⟨by ring, by ring, by ring⟩

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
