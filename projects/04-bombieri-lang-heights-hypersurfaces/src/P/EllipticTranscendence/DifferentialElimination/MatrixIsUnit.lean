import Mathlib
import P.EllipticTranscendence.DifferentialElimination.NumberFieldValuationCondition
import P.EllipticTranscendence.DifferentialElimination.DerivationExtCommutatorApply

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M.SumUnivThreeCoeffMkTheory

open MvPolynomial IsogenyEstimates IsogenyEstimates.M IsogenyEstimates.M.AddChooseMulFactorialMulFactorialTheory

open MvPolynomial IsogenyEstimates IsogenyEstimates.M IsogenyEstimates.M.AddChooseMulFactorialMulFactorialTheory

theorem matrixEqZero_131 (p r c : Fin 3) : V ℚ p (matrixInProof_129 ℚ r c) = 0 := by
  have hl : ∀ q : Fin 3, V ℚ q (X 0) = 0 := by
    intro q; fin_cases q <;> simp [V, powIdentity_123, mulIdentity_355, rangeIdentityIdentity]
  have ha : ∀ q : Fin 3, V ℚ q (X 1) = 0 := by
    intro q; fin_cases q <;> simp [V, powIdentity_123, mulIdentity_355, rangeIdentityIdentity]
  have h2 : V ℚ p (2 : CharpolyCarrier ℚ) = 0 := hasDerivAtGtEval ℚ _
  fin_cases r <;> fin_cases c <;>
    simp [matrixInProof_129, matrixInProof_162, ratFunc_6, YaImpl, charpolyCarrier, Derivation.leibniz, hl, ha, h2]

theorem matrixEqZero_92 (j : ℕ) : ∀ (p m c : Fin 3), V ℚ p (matrixInProof_391 j m c) = 0 := by
  induction j with
  | zero =>
    intro p m c
    by_cases hmcImpl : m = c
    · subst hmcImpl; simp [matrixInProof_391]
    · simp [matrixInProof_391, hmcImpl]
  | succ j ih =>
    intro p m c
    simp only [matrixInProof_391, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_add, map_sum,
      Derivation.leibniz, sumIdentity_73, ih, matrixEqZero_131, smul_zero, add_zero, Finset.sum_const_zero,
      map_zero, mul_zero]


theorem factorialIdentity_26 (b : CharpolyCarrier ℚ) (j : ℕ) :
    ((j.factorial : ℚ)⁻¹) • (D ℚ)^[j + 1] b =
      ((j : CharpolyCarrier ℚ) + 1) * (((j + 1).factorial : ℚ)⁻¹ • (D ℚ)^[j + 1] b) := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  congr 1
  rw [show ((j : CharpolyCarrier ℚ) + 1) = algebraMap ℚ (CharpolyCarrier ℚ) ((j + 1 : ℕ) : ℚ) by simp, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  have h1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : ((j.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

open MvPolynomial IsogenyEstimates IsogenyEstimates.M

section G
variable {zilberPinkHeightsIdentity K : Type} [Field zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K]

theorem mulEqAdd_135 (ddImpl : Derivation zilberPinkHeightsIdentity K K) (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map ddImpl = A.map ddImpl * B + A * B.map ddImpl := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem matrixIdentity_911 (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l : K) (n : Fin 3 → K) (subringInProof_5 : Matrix (Fin 3) (Fin 3) K)
    (h2 : ∀ i, (matrixInProof_256 ddImpl l n * subringInProof_5) i 2 = matrixMulVec ddImpl l (matrixMulVec ddImpl l (matrixMulVec ddImpl l n)) i)
    (h0 : ∀ r, subringInProof_5 r 0 = ![0, 1, 0] r) (h1 : ∀ r, subringInProof_5 r 1 = ![0, 0, 1] r) :
    (matrixInProof_256 ddImpl l n).map ddImpl - ddImpl l • (matrixInProof_135 l * matrixInProof_256 ddImpl l n) = matrixInProof_256 ddImpl l n * subringInProof_5 := by
  ext i j
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h0, matrixInProof_256, matrixMulVec, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h1, matrixInProof_256, matrixMulVec, Matrix.mulVec, dotProduct]
  · show _ = (matrixInProof_256 ddImpl l n * subringInProof_5) i 2
    rw [h2 i]
    simp [Matrix.mul_apply, Fin.sum_univ_three, matrixInProof_256, matrixMulVec, Matrix.mulVec, dotProduct]

end G


end IsogenyEstimates.M.SumUnivThreeCoeffMkTheory

namespace IsogenyEstimates.M

open MvPolynomial IsogenyEstimates.M.SumUnivThreeCoeffMkTheory

theorem matrixCondition_72 : MatrixCondition_56 := by
  intro k j
  ext m c
  simp [IsogenyEstimates.M.SumUnivThreeCoeffMkTheory.matrixEqZero_92]

theorem powerSeriesPowerSeries : PowerSeriesDerivativeCondition_3 := by
  intro b
  refine ⟨PowerSeries.ext fun j => ?_, PowerSeries.ext fun j => ?_⟩
  · simp only [powerSeries_14, powerSeries_13, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, Derivation.map_smul,
      ← Function.iterate_succ_apply' (D ℚ)]
    rw [factorialIdentity_26 b j, mul_comm]
  · simp only [powerSeries_13, PowerSeries.coeff_mk, PowerSeries.coeff_derivative,
      ← Function.iterate_succ_apply (D ℚ)]
    rw [factorialIdentity_26 b j, mul_comm]

theorem matrixIsUnit_3 : DerivationDetCondition := by
  intro zilberPinkHeightsIdentity K _ _ _ ddImpl l l' n n' hdetImpl hyp
  set matrixInProof_2 := matrixInProof_256 ddImpl l n with hMatrixBound_9
  set matrixInProof_994 := matrixInProof_256 ddImpl l' n' with matrixInProof_1005
  set v := matrixMulVec ddImpl l (matrixMulVec ddImpl l (matrixMulVec ddImpl l n))
  have hU : IsUnit matrixInProof_2.det := isUnit_iff_ne_zero.mpr hdetImpl
  let subringInProof_5 : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r j => (![![0, 1, 0] r, ![0, 0, 1] r, (matrixInProof_2⁻¹.mulVec v) r] : Fin 3 → K) j
  have hS0 : ∀ r, subringInProof_5 r 0 = ![0, 1, 0] r := fun r => rfl
  have hS1 : ∀ r, subringInProof_5 r 1 = ![0, 0, 1] r := fun r => rfl
  have hcol : ∀ (A : Matrix (Fin 3) (Fin 3) K) i, (A * subringInProof_5) i 2 = (A.mulVec (matrixInProof_2⁻¹.mulVec v)) i := by
    intro A i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, subringInProof_5]
  have hT : matrixInProof_2.map ddImpl - ddImpl l • (matrixInProof_135 l * matrixInProof_2) = matrixInProof_2 * subringInProof_5 := by
    apply matrixIdentity_911 ddImpl l n subringInProof_5 _ hS0 hS1
    intro i
    rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hT' : matrixInProof_994.map ddImpl - ddImpl l' • (matrixInProof_135 l' * matrixInProof_994) = matrixInProof_994 * subringInProof_5 := by
    apply matrixIdentity_911 ddImpl l' n' subringInProof_5 _ hS0 hS1
    intro i
    rw [hcol, Matrix.inv_def, Matrix.smul_mulVec, Matrix.mulVec_smul, ← hyp, smul_smul,
      Ring.inverse_mul_cancel _ hU, one_smul]
  set Ps := matrixInProof_994 * matrixInProof_2⁻¹
  have hPN : Ps * matrixInProof_2 = matrixInProof_994 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]
  have key : Ps.map ddImpl * matrixInProof_2 = (ddImpl l' • (matrixInProof_135 l' * Ps) - ddImpl l • (Ps * matrixInProof_135 l)) * matrixInProof_2 := by
    have e1 := mulEqAdd_135 ddImpl Ps matrixInProof_2
    rw [hPN] at e1
    have e2 : matrixInProof_994.map ddImpl = ddImpl l' • (matrixInProof_135 l' * matrixInProof_994) + matrixInProof_994 * subringInProof_5 := by rw [← hT']; abel
    have e3Impl : matrixInProof_2.map ddImpl = ddImpl l • (matrixInProof_135 l * matrixInProof_2) + matrixInProof_2 * subringInProof_5 := by rw [← hT]; abel
    rw [e3Impl, e2, Matrix.mul_add, ← Matrix.mul_assoc Ps matrixInProof_2 subringInProof_5, hPN, Matrix.mul_smul] at e1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (matrixInProof_135 l') Ps matrixInProof_2, hPN,
      Matrix.mul_assoc Ps (matrixInProof_135 l) matrixInProof_2]
    rw [← sub_eq_zero] at e1 ⊢
    rw [← neg_eq_zero, ← e1]
    abel
  have := congrArg (· * matrixInProof_2⁻¹) key
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU] using this

end IsogenyEstimates.M
