module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.MvPolynomialDataCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable (p : ℕ)

def comapIffValuation (i j : Fin 2) : elimInr notAlgebraicIndependent := ⟨(i, (j : ℕ)), j.isLt⟩

def mvPolynomialInProof_232 (Φ : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ (expand p Φ - Φ ^ p).support, monomial m ((expand p Φ - Φ ^ p).coeff m / (p : ℤ))

def mvPolynomialInProof_15 (a b : ℕ) (x : Fin 2 → ℤ) : MvPolynomial (Fin 2) ℤ := C (x 1 ^ a) * X 0 ^ b - C (x 0 ^ b) * X 1 ^ a

def rangeFilter (a b w : ℕ) : ℕ := ((Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter fun q => a * q.1 + b * q.2 = w).card

variable [Fact p.Prime]

abbrev intermediateFieldAlgebraicClosure : Type := ResidueGeometry.PrimeFieldClosure p
abbrev intermediateFieldFrame : Type := MvPolynomial (Fin 2) (intermediateFieldAlgebraicClosure p)
abbrev submoduleBinaryPolynomial : Type := Polynomial (intermediateFieldFrame p)

def castRingHomInProof (Φ : MvPolynomial (Fin 2) ℤ) : intermediateFieldFrame p := map (Int.castRingHom (intermediateFieldAlgebraicClosure p)) Φ

def castRingHomMvPolynomial (Φ : MvPolynomial (Fin 2) ℤ) : intermediateFieldFrame p := map (Int.castRingHom (intermediateFieldAlgebraicClosure p)) (mvPolynomialInProof_232 p Φ)

def SquarefreeCondition (a b : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  Squarefree (castRingHomInProof p Φ) ∧ ((a = 1 ∧ b = 1) ∨ (¬ (X 0 : intermediateFieldFrame p) ∣ castRingHomInProof p Φ ∧ ¬ (X 1 : intermediateFieldFrame p) ∣ castRingHomInProof p Φ))

def lo : intermediateFieldFrame p →ₐ[intermediateFieldAlgebraicClosure p] idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent := rename fun i => comapIffValuation i 0

def arithmeticRoth (a b : ℕ) : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent :=
  C (b : intermediateFieldAlgebraicClosure p) * X (comapIffValuation 1 0) ^ p * X (comapIffValuation 0 1) - C (a : intermediateFieldAlgebraicClosure p) * X (comapIffValuation 0 0) ^ p * X (comapIffValuation 1 1)

def supIdentity (a b : ℕ) : submoduleBinaryPolynomial p →+* idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent := Polynomial.eval₂RingHom (lo p).toRingHom (arithmeticRoth p a b)

def evalIdentity_38 (a b : ℕ) (x : Fin 2 → ℤ) (f : submoduleBinaryPolynomial p) : intermediateFieldAlgebraicClosure p := ev (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent (wittVector_2 p (intermediateFieldAlgebraicClosure p) x) (supIdentity p a b f)

def sumPolynomialInProof (b : ℕ) (f : submoduleBinaryPolynomial p) : submoduleBinaryPolynomial p :=
  f.sum (fun j q => Polynomial.monomial j (pderiv 0 q)) -
    Polynomial.C (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f

def polynomialPderiv (b : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : submoduleBinaryPolynomial p :=
  Polynomial.C (pderiv 0 (castRingHomInProof p Ψ) ^ p) * Polynomial.X + Polynomial.C (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomMvPolynomial p Ψ)

def polynomialPderiv_2 (a : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : submoduleBinaryPolynomial p :=
  -(Polynomial.C (pderiv 1 (castRingHomInProof p Ψ) ^ p) * Polynomial.X) + Polynomial.C (C (a : intermediateFieldAlgebraicClosure p) * X 0 ^ p * castRingHomMvPolynomial p Ψ)

def ContainsSpecialLinearCardCondition_3 (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : intermediateFieldFrame p :=
  C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * pderiv 0 (castRingHomInProof p Ψ) + C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * pderiv 1 (castRingHomInProof p Ψ)

def polynomialAlgebraMap (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : submoduleBinaryPolynomial p :=
  Polynomial.C (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l)) * polynomialPderiv p b Ψ - Polynomial.C (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m)) * polynomialPderiv_2 p a Ψ

def CoeffIsWeightedHomogeneousCondition (a b E : ℕ) (f : submoduleBinaryPolynomial p) : Prop :=
  ∀ j, (f.coeff j).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (E - p * (a + b) * j) ∧
    (E < p * (a + b) * j → f.coeff j = 0)

def IsWeightedHomogeneousArithmetic (a b : ℕ) (h : intermediateFieldFrame p) (om : submoduleBinaryPolynomial p) (r : ℕ) (Q : submoduleBinaryPolynomial p) : Prop :=
  ∃ (s : intermediateFieldFrame p) (w n : ℕ) (c : ℕ → intermediateFieldFrame p), s.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w ∧ IsRelPrime s h ∧
    (∀ j, h ^ (r - p * j) ∣ c j) ∧ Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j

def PolynomialIsWeightedHomogeneous (a b : ℕ) (h : intermediateFieldFrame p) (om : submoduleBinaryPolynomial p) : Prop :=
  ∃ (u v g : intermediateFieldFrame p) (w : ℕ), om = Polynomial.C u * Polynomial.X + Polynomial.C v ∧
    u.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w ∧ IsRelPrime u h ∧ sumPolynomialInProof p b om = Polynomial.C (h ^ (p - 1) * g)

def pderivDivisibility (b T : ℕ) (Q : submoduleBinaryPolynomial p) : Matrix (Fin (T + 1)) (Fin (T + 1)) (intermediateFieldFrame p) := fun k j => ((sumPolynomialInProof p b)^[k] Q).coeff j

end

end Arithmetic.Roth.WittDerivationOperator
