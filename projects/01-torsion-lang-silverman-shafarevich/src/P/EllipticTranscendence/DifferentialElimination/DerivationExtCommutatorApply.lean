import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.DifferentialElimination.PowerSeriesDerivation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace IsogenyEstimates.M.AddChooseMulFactorialMulFactorialTheory

open MvPolynomial IsogenyEstimates IsogenyEstimates.M Finset

section
variable (k : Type) [CommRing k]

theorem powIdentity_713 (i : Fin 5) : e k (X i) = ![0, 0, charpolyCarrier_2 k ^ 2 - charpolyCarrier_4 k, 4 * (charpolyCarrier_2 k * charpolyCarrier_4 k - charpolyCarrier_3 k),
    6 * (charpolyCarrier_2 k * charpolyCarrier_3 k - charpolyCarrier_4 k ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, Pi.single_apply]

theorem mulIdentity_1155 (i : Fin 5) : h k (X i) = ![0, 0, 2 * charpolyCarrier_2 k, 4 * charpolyCarrier_4 k, 6 * charpolyCarrier_3 k] i := by
  fin_cases i <;> simp [h, pderiv_X, Pi.single_apply]

theorem rangeIdentityIdentity_4 (i : Fin 5) : rangeIdentity_3 k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [rangeIdentity_3, pderiv_X, Pi.single_apply]

theorem powIdentity_123 (i : Fin 5) : e k (X i) = ![0, 0, X 2 ^ 2 - X 3, 4 * (X 2 * X 3 - X 4),
    6 * (X 2 * X 4 - X 3 ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, charpolyCarrier_2, charpolyCarrier_4, charpolyCarrier_3]

theorem mulIdentity_355 (i : Fin 5) : h k (X i) = ![0, 0, 2 * X 2, 4 * X 3, 6 * X 4] i := by
  fin_cases i <;> simp [h, pderiv_X, charpolyCarrier_2, charpolyCarrier_4, charpolyCarrier_3]

theorem rangeIdentityIdentity (i : Fin 5) : rangeIdentity_3 k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [rangeIdentity_3, pderiv_X]

theorem powIdentity_191 (i : Fin 5) : D k (X i) = ![1, -(2 * X 1 ^ 2 * (2 * X 0 - 1)),
    X 1 * (X 2 ^ 2 - X 3) + X 1 * X 0 * (X 0 - 1), X 1 * (4 * (X 2 * X 3 - X 4)),
    X 1 * (6 * (X 2 * X 4 - X 3 ^ 2))] i := by
  fin_cases i
  · exact oneIdentity_50 k
  · exact powIdentity_186 k
  · exact algebraMapIdentity_105 k
  · exact mulIdentity_434 k
  · exact powIdentity_198 k

theorem ofNatEqZero_4 (δ : Derivation k (CharpolyCarrier k) (CharpolyCarrier k)) (n : ℕ) [n.AtLeastTwo] :
    δ (OfNat.ofNat n : CharpolyCarrier k) = 0 := by
  rw [← Nat.cast_ofNat (R := CharpolyCarrier k)]
  exact δ.map_natCast _

theorem hasDerivAtGtEval (δ : Derivation k (CharpolyCarrier k) (CharpolyCarrier k)) : δ 2 = 0 := ofNatEqZero_4 k δ 2
theorem mulLePow (δ : Derivation k (CharpolyCarrier k) (CharpolyCarrier k)) : δ 4 = 0 := ofNatEqZero_4 k δ 4
theorem valueEqZero_18 (δ : Derivation k (CharpolyCarrier k) (CharpolyCarrier k)) : δ 6 = 0 := ofNatEqZero_4 k δ 6

end

noncomputable def matrixInProof_28 (i : ℕ) : Matrix (Fin 3) (Fin 3) (CharpolyCarrier ℚ) := (matrixInProof_129 ℚ).map ((D ℚ)^[i])

theorem mulEqAdd_84 (P Q : Matrix (Fin 3) (Fin 3) (CharpolyCarrier ℚ)) :
    (P * Q).map (D ℚ) = P.map (D ℚ) * Q + P * Q.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sumIdentity_615 (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → Matrix (Fin 3) (Fin 3) (CharpolyCarrier ℚ)) :
    (∑ x ∈ s, F x).map (D ℚ) = ∑ x ∈ s, (F x).map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp [Matrix.sum_apply, map_sum]

theorem matrixMapApplyEq_6 (c : ℕ) (P : Matrix (Fin 3) (Fin 3) (CharpolyCarrier ℚ)) :
    (c • P).map (D ℚ) = c • P.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, map_nsmul]

theorem matrixIdentity_1233 (i : ℕ) : (matrixInProof_28 i).map (D ℚ) = matrixInProof_28 (i + 1) := by
  refine Matrix.ext fun m k => ?_
  simp only [matrixInProof_28, Matrix.map_apply, Function.iterate_succ_apply']

theorem addEqAntidiagonal (n : ℕ) :
    matrixInProof_391 (n + 1) = ∑ ijImpl ∈ antidiagonal n, n.choose ijImpl.1 • (matrixInProof_28 ijImpl.1 * matrixInProof_391 ijImpl.2) := by
  induction n with
  | zero =>
    refine Matrix.ext fun m k => ?_
    simp [matrixInProof_391, matrixInProof_28, Matrix.one_apply, apply_ite (D ℚ)]
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => matrixInProof_28 i * matrixInProof_391 j) n]
    show (matrixInProof_391 (n + 1)).map (D ℚ) + matrixInProof_391 (n + 1) * matrixInProof_129 ℚ = _
    rw [ih, sumIdentity_615, Finset.sum_mul]
    simp only [matrixMapApplyEq_6, mulEqAdd_84, matrixIdentity_1233, smul_mul_assoc, matrixInProof_391]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ijImpl hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [mul_add, smul_add, Matrix.mul_assoc]
    abel

theorem factorialIdentity_33 (i j : ℕ) : ((i + j).factorial : ℚ)⁻¹ * ((i + j).choose i : ℚ) =
    (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
  have h0 := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h0
  have h := congrArg (fun t : ℕ => (t : ℚ)) h0
  push_cast at h
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hc : ((i + j).choose i : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem term (i j : ℕ) (x y : CharpolyCarrier ℚ) :
    ((i + j).factorial : ℚ)⁻¹ • ((i + j).choose i • (x * y)) =
      ((i.factorial : ℚ)⁻¹ • x) * ((j.factorial : ℚ)⁻¹ • y) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm, factorialIdentity_33]

theorem factorialIdentity_29 (n : ℕ) (z : CharpolyCarrier ℚ) :
    (((n + 1).factorial : ℚ)⁻¹ • z) * ((n : CharpolyCarrier ℚ) + 1) = ((n.factorial : ℚ)⁻¹) • z := by
  rw [show ((n : CharpolyCarrier ℚ) + 1) = algebraMap ℚ (CharpolyCarrier ℚ) (n + 1) by simp, mul_comm,
    ← Algebra.smul_def, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem sumIdentity_73 (k : Fin 3) (x : CharpolyCarrier ℚ) :
    V ℚ k (D ℚ x) = D ℚ (V ℚ k x) + ∑ p : Fin 3, matrixInProof_129 ℚ p k * V ℚ p x := by
  have ha : D ℚ (e ℚ x) - e ℚ (D ℚ x) = ratFunc_6 ℚ * h ℚ x := by
    have key : ⁅D ℚ, e ℚ⁆ = ratFunc_6 ℚ • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [powIdentity_123, mulIdentity_355, rangeIdentityIdentity, powIdentity_191, hasDerivAtGtEval, mulLePow, valueEqZero_18, ratFunc_6, YaImpl, charpolyCarrier, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hb : D ℚ (h ℚ x) - h ℚ (D ℚ x) = -2 * YaImpl ℚ * e ℚ x + 2 * ratFunc_6 ℚ * rangeIdentity_3 ℚ x := by
    have key : ⁅D ℚ, h ℚ⁆ = (-2 * YaImpl ℚ) • e ℚ + (2 * ratFunc_6 ℚ) • rangeIdentity_3 ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [powIdentity_123, mulIdentity_355, rangeIdentityIdentity, powIdentity_191, hasDerivAtGtEval, mulLePow, valueEqZero_18, ratFunc_6, YaImpl, charpolyCarrier, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hc : D ℚ (rangeIdentity_3 ℚ x) - rangeIdentity_3 ℚ (D ℚ x) = -(YaImpl ℚ * h ℚ x) := by
    have key : ⁅D ℚ, rangeIdentity_3 ℚ⁆ = (-(YaImpl ℚ)) • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [powIdentity_123, mulIdentity_355, rangeIdentityIdentity, powIdentity_191, hasDerivAtGtEval, mulLePow, valueEqZero_18, ratFunc_6, YaImpl, charpolyCarrier, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  fin_cases k <;> simp [V, matrixInProof_129, matrixInProof_162, Fin.sum_univ_three]
  · linear_combination -ha
  · linear_combination -hb
  · linear_combination -hc

theorem powEqAntidiagonal_5 (b : CharpolyCarrier ℚ) (n : ℕ) : ∀ k : Fin 3, V ℚ k ((D ℚ)^[n] b) =
    ∑ m : Fin 3, ∑ ijImpl ∈ antidiagonal n,
      n.choose ijImpl.1 • (matrixInProof_391 ijImpl.1 m k * (D ℚ)^[ijImpl.2] (V ℚ m b)) := by
  induction n with
  | zero =>
    intro k
    simp [matrixInProof_391, Matrix.one_apply]
  | succ n ih =>
    intro k
    have hp : ∀ m : Fin 3, ∑ ijImpl ∈ antidiagonal (n + 1),
        (n + 1).choose ijImpl.1 • (matrixInProof_391 ijImpl.1 m k * (D ℚ)^[ijImpl.2] (V ℚ m b)) =
        ∑ ijImpl ∈ antidiagonal n, n.choose ijImpl.1 • (matrixInProof_391 ijImpl.1 m k * (D ℚ)^[ijImpl.2 + 1] (V ℚ m b)) +
        ∑ ijImpl ∈ antidiagonal n, n.choose ijImpl.2 • (matrixInProof_391 (ijImpl.1 + 1) m k * (D ℚ)^[ijImpl.2] (V ℚ m b)) :=
      fun m => sum_antidiagonal_choose_succ_nsmul
        (fun i j => matrixInProof_391 i m k * (D ℚ)^[j] (V ℚ m b)) n
    rw [Finset.sum_congr rfl fun m _ => hp m, Function.iterate_succ_apply', sumIdentity_73, ih]
    simp only [ih, Fin.sum_univ_three, map_add, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ijImpl hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [matrixInProof_391, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Function.iterate_succ_apply', nsmul_eq_mul]
    ring

end IsogenyEstimates.M.AddChooseMulFactorialMulFactorialTheory

namespace IsogenyEstimates.M

open MvPolynomial IsogenyEstimates Finset IsogenyEstimates.M.AddChooseMulFactorialMulFactorialTheory

theorem inrIntermediateField : IntermediateFieldInrSubmodule := by
  intro k _ b
  have key : ⁅D k, e k⁆ = ratFunc_6 k • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [powIdentity_123, mulIdentity_355, rangeIdentityIdentity, powIdentity_191, hasDerivAtGtEval, mulLePow, valueEqZero_18, ratFunc_6, YaImpl, charpolyCarrier, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem keyRangeIdentity : CoreConditionIntermediateField := by
  intro k _ b
  have key : ⁅D k, h k⁆ = (-2 * YaImpl k) • e k + (2 * ratFunc_6 k) • rangeIdentity_3 k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [powIdentity_123, mulIdentity_355, rangeIdentityIdentity, powIdentity_191, hasDerivAtGtEval, mulLePow, valueEqZero_18, ratFunc_6, YaImpl, charpolyCarrier, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem keyRangeIdentity_2 : SymInrSubmoduleCondition_2 := by
  intro k _ b
  have key : ⁅D k, rangeIdentity_3 k⁆ = (-(YaImpl k)) • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [powIdentity_123, mulIdentity_355, rangeIdentityIdentity, powIdentity_191, hasDerivAtGtEval, mulLePow, valueEqZero_18, ratFunc_6, YaImpl, charpolyCarrier, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem matrixDetFinThree : SymSubmoduleCondition_2 := by
  intro k _
  simp only [matrixInProof_376, V, powerSeries_7, Matrix.det_fin_three, Matrix.of_apply]
  simp [powIdentity_713, mulIdentity_1155, rangeIdentityIdentity_4, HasDerivAtCondition_2]
  ring

theorem mapSubDerivation : SubmoduleInrSubmoduleCondition := by
  intro k _
  have hl := oneIdentity_50 k
  have ha := powIdentity_186 k
  simp only [tendstoGtAtTop, map_sub, Derivation.leibniz, smul_eq_mul, hl, ha]
  have h2 : D k (2 : CharpolyCarrier k) = 0 := by
    have := (D k).map_natCast 2
    simpa using this
  have h1 : D k (1 : CharpolyCarrier k) = 0 := (D k).map_one_eq_zero
  rw [h2, h1]
  ring

theorem unfoldMatrix_7 : PowerSeriesDerivativeCondition_4 := by
  unfold PowerSeriesDerivativeCondition_4
  refine Matrix.ext fun m k => PowerSeries.ext fun j => ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, matrixPowerSeries, Matrix.of_apply, powerSeries_14,
    PowerSeries.coeff_derivative, PowerSeries.coeff_mk, map_add, map_sum,
    PowerSeries.coeff_mul_C, matrixInProof_391]
  rw [factorialIdentity_29]
  simp only [Derivation.map_smul, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, smul_add,
    Finset.smul_sum, smul_mul_assoc]

theorem unfoldMatrix_5 : PowerSeriesDerivativeCondition_2 := by
  unfold PowerSeriesDerivativeCondition_2
  refine Matrix.ext fun m k => PowerSeries.ext fun n => ?_
  rw [Matrix.map_apply, PowerSeries.coeff_derivative, Matrix.mul_apply, map_sum]
  simp only [matrixPowerSeries, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mul, powerSeries_13,
    Matrix.map_apply]
  rw [factorialIdentity_29, addEqAntidiagonal]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum, matrixInProof_28,
    Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ijImpl hij => ?_
  obtain ⟨i, j⟩ := ijImpl
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem powerSeriesCoeffMk : PowerSeriesCondition_4 := by
  intro k b
  refine PowerSeries.ext fun n => ?_
  simp only [powerSeries_14, powerSeries_13, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_mul, matrixPowerSeries,
    Matrix.of_apply, Derivation.map_smul]
  rw [powEqAntidiagonal_5 b n k]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ijImpl hij => ?_
  obtain ⟨i, j⟩ := ijImpl
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem matrixMulApply_12 : PowerSeriesCoeffCondition_6 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [matrixPowerSeries, matrixInProof_391]
  · simp [matrixPowerSeries, matrixInProof_391, matrixInProof_129, matrixInProof_162]
  · simp [matrixPowerSeries, matrixInProof_391, matrixInProof_129, matrixInProof_162, Matrix.mul_apply, Fin.sum_univ_three]
    rw [MvPolynomial.smul_eq_C_mul]
    have : (C (2⁻¹ : ℚ) : CharpolyCarrier ℚ) * 2 = 1 := by
      rw [show (2 : CharpolyCarrier ℚ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    linear_combination (YaImpl ℚ ^ 2) * this

theorem unfoldMatrix : M1Impl :=
  ⟨inrIntermediateField, keyRangeIdentity, keyRangeIdentity_2, matrixDetFinThree, mapSubDerivation, unfoldMatrix_7, unfoldMatrix_5, powerSeriesCoeffMk,
    matrixMulApply_12⟩

end IsogenyEstimates.M
