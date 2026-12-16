module
public import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg2

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory

namespace CharZeroAlgebraicIndependent_12

variable {σ K : Type} [Field K] (y : σ → K)

def polynomialInProof_102 (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

theorem polynomialEqAeval_22 (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (polynomialInProof_102 y P).eval x = aeval (fun o : Option σ ↦ o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polynomialInProof_102]
  | add p q hp hq => simp_all [polynomialInProof_102]
  | mul_X p n hp => cases n <;> simp_all [polynomialInProof_102]

theorem polynomialIdentity_156 (P : MvPolynomial (Option σ) ℤ) :
    polynomialInProof_102 y (pderiv none P) = (polynomialInProof_102 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [polynomialInProof_102]
  | add p q hp hq => simp_all [polynomialInProof_102]
  | mul_X p n hp => cases n <;> simp_all [polynomialInProof_102, Derivation.leibniz] <;> ring

theorem polynomialIdentity_162 (P : MvPolynomial (Option σ) ℤ) (k : ℕ) :
    polynomialInProof_102 y ((pderiv none)^[k] P) = Polynomial.derivative^[k] (polynomialInProof_102 y P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', polynomialIdentity_156, ih]

theorem pderivLeTotalDegree_3 {τ : Type} (i : τ) (P : MvPolynomial τ ℤ) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ P.totalDegree ∧
      supportCoeff ((pderiv i)^[k] P) ≤ P.totalDegree ^ k * supportCoeff P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(pderivEqZero _ i).trans ih.1, (supportCoeffLeTotalDegree _ i).trans ?_⟩
    calc _ ≤ P.totalDegree * (P.totalDegree ^ k * supportCoeff P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (k + 1) * supportCoeff P := by ring

theorem sizeBound_6 {X c k : ℕ} (hX : 2 ≤ X) (hc : 1 ≤ c) (hk : k ≤ c) :
    c ^ k * X ^ c ≤ X ^ (c * c) := by
  have h1 : c ≤ X ^ (c - 1) :=
    calc c ≤ 2 ^ (c - 1) := by
          have := Nat.lt_two_pow_self (n := c - 1)
          omega
      _ ≤ X ^ (c - 1) := Nat.pow_le_pow_left hX _
  have h2 : c * c = (c - 1) * c + c := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  calc c ^ k * X ^ c ≤ (X ^ (c - 1)) ^ c * X ^ c := by
        refine Nat.mul_le_mul_right _ ?_
        calc c ^ k ≤ c ^ c := Nat.pow_le_pow_right hc hk
          _ ≤ (X ^ (c - 1)) ^ c := Nat.pow_le_pow_left h1 c
    _ = X ^ (c * c) := by rw [← pow_mul, ← pow_add, h2]

theorem sizeIdentity_6 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

end CharZeroAlgebraicIndependent_12

open CharZeroAlgebraicIndependent_12 in
theorem sizeOneLeTwoPow : CharZeroAlgebraicIndependent_12 := by
  intro X L s K _ _ T f hT hX ⟨P, hP0, ⟨hdegImpl, hl1Impl⟩, hPf⟩
  set c := size L with hc
  have hc1 : 1 ≤ c := Nat.one_le_two_pow
  set q := polynomialInProof_102 T P with hq
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin s) ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.mp (hT.restrictScalars (K := ℚ) Int.cast_injective)
  have hq0Impl : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP0)
  have oneLeExpExp : q.IsRoot f := by rw [Polynomial.IsRoot, hq, polynomialEqAeval_22]; exact hPf
  set m := q.rootMultiplicity f with hMEqAdd
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq0Impl).mpr oneLeExpExp
  have hNeInProof : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [hMEqAdd, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f hq0Impl)
  have hmcImpl : m ≤ c := by
    have hMinpolyEqNatDegree : m ≤ q.natDegree := by
      by_contra h
      exact hNeInProof (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hMinpolyEqNatDegree.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans hdegImpl
  have heightLeFinrank : size (L + 1) = c * c := sizeIdentity_6 L
  have hcc : c ≤ c * c := Nat.le_mul_of_pos_left c hc1
  have hbound : ∀ k ≤ c, MatrixDerivationCondition X (size (L + 1)) ((pderiv none)^[k] P) := by
    intro k hk
    obtain ⟨h1, h2⟩ := pderivLeTotalDegree_3 none P k
    refine ⟨by omega, h2.trans ?_⟩
    rw [heightLeFinrank]
    calc P.totalDegree ^ k * supportCoeff P ≤ c ^ k * X ^ c :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hdegImpl k) hl1Impl
      _ ≤ X ^ (c * c) := sizeBound_6 hX hc1 hk
  refine ⟨(pderiv none)^[m - 1] P, hbound (m - 1) (by omega), fun o ↦ ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := pderivLeTotalDegree_3 none P (m - 1)
    refine ⟨(pderivEqZero _ o).trans (by omega), (supportCoeffLeTotalDegree _ o).trans ?_⟩
    rw [heightLeFinrank]
    calc _ ≤ c * (P.totalDegree ^ (m - 1) * supportCoeff P) := Nat.mul_le_mul (h1.trans hdegImpl) h2
      _ ≤ c * (c ^ (m - 1) * X ^ c) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hdegImpl _) hl1Impl)
      _ = c ^ m * X ^ c := by
          obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
          rw [hd, Nat.add_sub_cancel]
          ring
      _ ≤ X ^ (c * c) := sizeBound_6 hX hc1 hmcImpl
  · rw [← polynomialEqAeval_22, polynomialIdentity_162]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [← hq, ← hMEqAdd]; omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← polynomialEqAeval_22,
      polynomialIdentity_162, Nat.succ_eq_add_one,   hsucc]
    exact hNeInProof

end Arithmetic.V.SharpForm
