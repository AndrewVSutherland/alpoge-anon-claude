module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition
public import P.AbcPolynomialMethod.ArtinHasseExponentials.SaturationNatDegreeSmulLe

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.VarPderivCTheory

section general
variable {A : Type*} [CommRing A] {T : Polynomial A →+ Polynomial A}

theorem powEqPolynomial_4 {p : ℕ} {c : A}
    (hPowEqPolynomial : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) (n : ℕ) (f : Polynomial A) :
    T^[p * n] f = Polynomial.C (c ^ n) * Polynomial.derivative^[n] f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hPowEqPolynomial, ih, Polynomial.iterate_derivative_C_mul,
      Function.iterate_succ_apply, pow_succ, Polynomial.C_mul, mul_assoc]

variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem linearIndependentGtPow_14 (h : ConstVarSaturationData T) {c : A} (hc : c ≠ 0)
    (hPowEqPolynomial : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra hDepPos_3
  obtain ⟨m, hm, hvImpl⟩ := inrBoundMembership (fun i => T^[i] f) hDepPos_3
  refine absurd (nLeM (v := fun i : Fin m => T^[i] f) (linearIndependentGtDerivative hf hp) fun i => ?_)
    (not_le.2 hm)
  refine xMemInrBound (pow_ne_zero (i : ℕ) hc) ?_
  rw [Polynomial.smul_eq_C_mul, ← powEqPolynomial_4 hPowEqPolynomial]
  exact powMemInrBound T h.smul hvImpl _

theorem matrixNeZero_90 (h : ConstVarSaturationData T) {c : A} (hc : c ≠ 0)
    (hPowEqPolynomial : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, hGLeM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1
    (linearIndependentGtPow_14 h hc hPowEqPolynomial hf hp) g ?_))
  rw [sumEqMonomial fun i => h.natDegreeBound_6 f i, hGLeM]
  simp

end general

section matrixMulVec
variable (p : ℕ) [Fact p.Prime]

theorem sumPolynomialEqPolynomial_2 (b : ℕ) (q : intermediateFieldFrame p) : sumPolynomialInProof p b (Polynomial.C q) = Polynomial.C (MvPolynomial.pderiv 0 q) := by
  simp [sumPolynomialInProof, Polynomial.sum_C_index]

theorem sumPolynomialEqPolynomial (b : ℕ) :
    sumPolynomialInProof p b Polynomial.X = Polynomial.C (-(MvPolynomial.C (b : intermediateFieldAlgebraicClosure p) * MvPolynomial.X 1 ^ p * MvPolynomial.X 0 ^ (p - 1))) := by
  simp [sumPolynomialInProof, Polynomial.sum_X_index]

def addMonoidHomMk_13 (isWeightedHomogeneous_35 : PrimeNatDegreeCondition) (b : ℕ) : submoduleBinaryPolynomial p →+ submoduleBinaryPolynomial p :=
  AddMonoidHom.mk' (sumPolynomialInProof p b) fun f g => (isWeightedHomogeneous_35 p 0 b 0 f g).2.2.2

theorem sumPolynomialConst (isWeightedHomogeneous_35 : PrimeNatDegreeCondition) (b : ℕ) : ConstVarSaturationData (addMonoidHomMk_13 p isWeightedHomogeneous_35 b) where
  mul f g := by
    change sumPolynomialInProof p b (f * g) = f * sumPolynomialInProof p b g + g * sumPolynomialInProof p b f
    rw [(isWeightedHomogeneous_35 p 0 b 0 f g).2.2.1]
    ring
  const q := ⟨_, sumPolynomialEqPolynomial_2 p b q⟩
  var := ⟨_, sumPolynomialEqPolynomial p b⟩

end matrixMulVec

theorem haveICharP_10 (iterateDerivativeCMul : PrimePolynomialCondition_3) (isWeightedHomogeneous_35 : PrimeNatDegreeCondition) : PrimeNatDegreeCondition_4 := by
  intro p _ b T Q hb0Impl hbpImpl hQ hT hPowEqPolynomial
  subst hT
  haveI : CharP (intermediateFieldAlgebraicClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)).injective p
  haveI : CharP (intermediateFieldFrame p) p := charP_of_injective_algebraMap (algebraMap (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p)).injective p
  have hb : (b : intermediateFieldAlgebraicClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (intermediateFieldAlgebraicClosure p) p]
    exact fun h => absurd (Nat.le_of_dvd hb0Impl h) (not_le.2 hbpImpl)
  have hc : (MvPolynomial.C (b : intermediateFieldAlgebraicClosure p) * MvPolynomial.X 1 ^ p : intermediateFieldFrame p) ≠ 0 :=
    mul_ne_zero (by rwa [Ne, MvPolynomial.C_eq_zero]) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  exact matrixNeZero_90 (sumPolynomialConst p isWeightedHomogeneous_35 b) hc (iterateDerivativeCMul p b) hQ hPowEqPolynomial

end Arithmetic.Roth.WittDerivationOperator
