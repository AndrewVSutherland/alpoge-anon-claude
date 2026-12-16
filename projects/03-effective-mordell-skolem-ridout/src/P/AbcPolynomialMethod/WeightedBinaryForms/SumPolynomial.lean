module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial

namespace PrimePolynomialCondition_3

theorem powIdentity_1213 {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f (f^[n] x) :=
  Function.iterate_succ_apply' f n x

theorem powIdentity_438 {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f^[n] (f x) :=
  Function.iterate_succ_apply f n x

theorem powEqAntidiagonal {R : Type*} [CommRing R] (d : R → R) (haddImpl : ∀ x y, d (x + y) = d x + d y) (n : ℕ)
    (x y : R) : d^[n] (x + y) = d^[n] x + d^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powIdentity_1213, ih, haddImpl, powIdentity_1213, powIdentity_1213]

theorem powEqHasAntidiagonal_2 {R : Type*} [CommRing R] (d : R → R) (haddImpl : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (n : ℕ) (x y : R) :
    d^[n] (x * y) = ∑ ijImpl ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose ijImpl.1 • (d^[ijImpl.1] x * d^[ijImpl.2] y) := by
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → R), d (∑ i ∈ s, F i) = ∑ i ∈ s, d (F i) :=
    fun s F => map_sum (AddMonoidHom.mk' d haddImpl) F s
  have hsmulImpl : ∀ (k : ℕ) (z : R), d (k • z) = k • d z := fun k z => map_nsmul (AddMonoidHom.mk' d haddImpl) k z
  have hs : ∀ (k : ℕ) (z : R), d (d^[k] z) = d^[k + 1] z := fun k z => (powIdentity_1213 d k z).symm
  induction n with
  | zero => simp
  | succ n ih =>
    have key := Finset.sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => d^[i] x * d^[j] y) n
    rw [key, powIdentity_1213, ih, hsum]
    simp only [hsmulImpl, hmul, smul_add, Finset.sum_add_distrib, hs]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun ijImpl hij => by
      rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm]

theorem powIdentity_716 {R : Type*} [CommRing R] (d : R → R) (haddImpl : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (p : ℕ) (hp : p.Prime)
    (hc : ∀ k, 0 < k → k < p → ∀ z : R, p.choose k • z = 0) (x y : R) :
    d^[p] (x * y) = d^[p] x * y + x * d^[p] y := by
  rw [powEqHasAntidiagonal_2 d haddImpl hmul, Finset.sum_eq_add_of_mem (p, 0) (0, p) (by simp) (by simp)
    (by simp [hp.ne_zero])]
  · simp
  · rintro ⟨i, j⟩ hij hNeInProof
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [ne_eq, Prod.mk.injEq] at hNeInProof
    exact hc i (by omega) (by omega) _

section
variable (p : ℕ) [Fact p.Prime] (b : ℕ)

def sumPolynomialInProof_4 (f : submoduleBinaryPolynomial p) : submoduleBinaryPolynomial p := f.sum fun j q => Polynomial.monomial j (pderiv 0 q)

theorem sumPolynomialEqPderiv (f : submoduleBinaryPolynomial p) (n : ℕ) : (sumPolynomialInProof_4 p f).coeff n = pderiv 0 (f.coeff n) := by
  rw [sumPolynomialInProof_4, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem sumPolynomialIdentity_5 (f g : submoduleBinaryPolynomial p) : sumPolynomialInProof_4 p (f + g) = sumPolynomialInProof_4 p f + sumPolynomialInProof_4 p g := by
  ext n
  simp only [sumPolynomialEqPderiv, Polynomial.coeff_add, map_add]

theorem sumPolynomialIdentity_2 (f g : submoduleBinaryPolynomial p) :
    sumPolynomialInProof_4 p (f * g) = sumPolynomialInProof_4 p f * g + f * sumPolynomialInProof_4 p g := by
  refine Polynomial.ext fun n => ?_
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul, sumPolynomialEqPderiv, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  refine (add_comm _ _).trans ?_
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem sumPolynomialEqPolynomial_3 (q : intermediateFieldFrame p) : sumPolynomialInProof_4 p (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  ext n
  rw [sumPolynomialEqPderiv, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

theorem sumPolynomialEqZero : sumPolynomialInProof_4 p (Polynomial.X : submoduleBinaryPolynomial p) = 0 := by
  ext n
  rw [sumPolynomialEqPderiv, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

theorem sumPolynomialIdentity_3 (f : submoduleBinaryPolynomial p) : sumPolynomialInProof p b f =
    sumPolynomialInProof_4 p f - Polynomial.C (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f := rfl

theorem addIdentity_1064 (f g : submoduleBinaryPolynomial p) : sumPolynomialInProof p b (f + g) = sumPolynomialInProof p b f + sumPolynomialInProof p b g := by
  rw [sumPolynomialIdentity_3, sumPolynomialIdentity_3, sumPolynomialIdentity_3, sumPolynomialIdentity_5, Polynomial.derivative_add]
  ring

theorem mulEqAdd_158 (f g : submoduleBinaryPolynomial p) : sumPolynomialInProof p b (f * g) = sumPolynomialInProof p b f * g + f * sumPolynomialInProof p b g := by
  rw [sumPolynomialIdentity_3, sumPolynomialIdentity_3, sumPolynomialIdentity_3, sumPolynomialIdentity_2, Polynomial.derivative_mul]
  ring

theorem polynomialIdentity_87 (q : intermediateFieldFrame p) : sumPolynomialInProof p b (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  rw [sumPolynomialIdentity_3, sumPolynomialEqPolynomial_3, Polynomial.derivative_C, mul_zero, sub_zero]

theorem polynomialIdentity_195 : sumPolynomialInProof p b Polynomial.X = -Polynomial.C (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * X 0 ^ (p - 1)) := by
  rw [sumPolynomialIdentity_3, sumPolynomialEqZero, Polynomial.derivative_X, mul_one, zero_sub]

theorem polynomialIdentity_129 (n : ℕ) (q : intermediateFieldFrame p) :
    (sumPolynomialInProof p b)^[n] (Polynomial.C q) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[n] q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powIdentity_1213, ih, polynomialIdentity_87, powIdentity_1213]

theorem pderivIdentity_35 (c q : intermediateFieldFrame p) (hc : pderiv 0 c = 0) (n : ℕ) :
    (⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[n] (c * q) =
      c * (⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powIdentity_1213, ih, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
      powIdentity_1213]

theorem pderivEqPow_3 (m : ℕ) : pderiv 0 (X 0 ^ (m + 1) : intermediateFieldFrame p) = ((m : intermediateFieldFrame p) + 1) * X 0 ^ m := by
  simp [Derivation.leibniz_pow, pderiv_X_self, nsmul_eq_mul]

theorem pderivEqFactorial (m : ℕ) :
    (⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[m] (X 0 ^ m) = (m.factorial : intermediateFieldFrame p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [powIdentity_438, pderivEqPow_3, pderivIdentity_35 p _ _ (by simp), ih,
      Nat.factorial_succ]
    push_cast
    ring

theorem pderivEqZero_45 (i : Fin 2) : pderiv 0 (pderiv 0 (X i : intermediateFieldFrame p)) = 0 := by
  by_cases h : i = 0
  · subst h
    simp [pderiv_X_self]
  · simp [pderiv_X, Pi.single_apply, h]

theorem pderivEqZero_20 (q : intermediateFieldFrame p) (hq : pderiv 0 (pderiv 0 q) = 0) :
    (⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[p] q = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have h : ∀ n, (⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[n + 1 + 1] q = 0 := fun n => by
    rw [powIdentity_438, powIdentity_438, hq]
    exact Function.iterate_fixed (map_zero _) n
  have h2 := h (p - 2)
  rwa [show p - 2 + 1 + 1 = p by omega] at h2

theorem factorialIdentity_20 : (((p - 1).factorial : ℕ) : intermediateFieldFrame p) = -1 := by
  have hK : (((p - 1).factorial : ℕ) : intermediateFieldAlgebraicClosure p) = -1 := by
    rw [← map_natCast (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)), ZMod.wilsons_lemma, map_neg, map_one]
  have hC : (((p - 1).factorial : ℕ) : intermediateFieldFrame p) = C (((p - 1).factorial : ℕ) : intermediateFieldAlgebraicClosure p) := by simp
  rw [hC, hK, map_neg, map_one]

theorem valueEqZero_906 (k : ℕ) (hk : 0 < k) (hkp : k < p) (z : submoduleBinaryPolynomial p) : p.choose k • z = 0 := by
  have h0 : ((p.choose k : ℕ) : intermediateFieldAlgebraicClosure p) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)),
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr ((Fact.out : p.Prime).dvd_choose_self hk.ne' hkp), map_zero]
  have h1 : ((p.choose k : ℕ) : submoduleBinaryPolynomial p) = Polynomial.C (C ((p.choose k : ℕ) : intermediateFieldAlgebraicClosure p)) := by simp
  rw [nsmul_eq_mul, h1, h0, map_zero, map_zero, zero_mul]

theorem powIdentity_1084 (x y : submoduleBinaryPolynomial p) :
    (sumPolynomialInProof p b)^[p] (x + y) = (sumPolynomialInProof p b)^[p] x + (sumPolynomialInProof p b)^[p] y :=
  powEqAntidiagonal (sumPolynomialInProof p b) (addIdentity_1064 p b) p x y

theorem powIdentity_678 (x y : submoduleBinaryPolynomial p) :
    (sumPolynomialInProof p b)^[p] (x * y) = (sumPolynomialInProof p b)^[p] x * y + x * (sumPolynomialInProof p b)^[p] y :=
  powIdentity_716 (sumPolynomialInProof p b) (addIdentity_1064 p b) (mulEqAdd_158 p b) p Fact.out (valueEqZero_906 p) x y

theorem polynomialEqZero_36 (q : intermediateFieldFrame p) : (sumPolynomialInProof p b)^[p] (Polynomial.C q) = 0 := by
  induction q using MvPolynomial.induction_on
  next a => rw [polynomialIdentity_129, pderivEqZero_20 p _ (by simp), map_zero]
  next q1Impl q2Impl h1 h2 => rw [map_add Polynomial.C q1Impl q2Impl, powIdentity_1084, h1, h2, add_zero]
  next q i h =>
    rw [map_mul Polynomial.C q (X i), powIdentity_678, h, polynomialIdentity_129,
      pderivEqZero_20 p _ (pderivEqZero_45 p i), map_zero, zero_mul, mul_zero, add_zero]

theorem polynomialIdentity_194 : (sumPolynomialInProof p b)^[p] Polynomial.X = Polynomial.C (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := powIdentity_438 (sumPolynomialInProof p b) (p - 1) Polynomial.X
  rw [Nat.sub_add_cancel hp.le] at h
  have hc : pderiv 0 (-(C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p) : intermediateFieldFrame p) = 0 := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
  rw [h, polynomialIdentity_195, ← Polynomial.C_neg, polynomialIdentity_129, ← neg_mul, pderivIdentity_35 p _ _ hc,
    pderivEqFactorial, factorialIdentity_20, mul_neg_one, neg_neg]

theorem polynomialIdentity_115 (n : ℕ) : (sumPolynomialInProof p b)^[p] (Polynomial.X ^ n) =
    Polynomial.C (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p) * Polynomial.derivative (Polynomial.X ^ n : submoduleBinaryPolynomial p) := by
  induction n with
  | zero => rw [pow_zero, Polynomial.derivative_one, mul_zero, ← Polynomial.C_1, polynomialEqZero_36]
  | succ n ih =>
    rw [pow_succ, powIdentity_678, ih, polynomialIdentity_194, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring

end

end PrimePolynomialCondition_3

theorem polynomialInductionOn : PrimePolynomialCondition_3 := by
  intro p _ b f
  induction f using Polynomial.induction_on'
  next g h hg hh => rw [PrimePolynomialCondition_3.powIdentity_1084, hg, hh, Polynomial.derivative_add, mul_add]
  next n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, PrimePolynomialCondition_3.powIdentity_678, PrimePolynomialCondition_3.polynomialEqZero_36,
      PrimePolynomialCondition_3.polynomialIdentity_115, Polynomial.derivative_C_mul]
    ring

end Arithmetic.Roth.WittDerivationOperator
