module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.IsRelPrimeExpand

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def PrimeMvPolynomialCondition_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ), (wittVectorSubfield_4 p Φ).coeff 0 = lo p (castRingHomInProof p Φ)

def PrimeMvPolynomialCondition_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ),
  (wittVectorSubfield_4 p Φ).coeff 1 = lo p (pderiv 0 (castRingHomInProof p Φ)) ^ p * X (comapIffValuation 0 1) + lo p (pderiv 1 (castRingHomInProof p Φ)) ^ p * X (comapIffValuation 1 1) +
    lo p (castRingHomMvPolynomial p Φ)

def PrimeMvPolynomialCondition_26 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Ψ δ →
  supIdentity p a b (polynomialPderiv p b Ψ) = C (b : intermediateFieldAlgebraicClosure p) * X (comapIffValuation 1 0) ^ p * (wittVectorSubfield_4 p Ψ).coeff 1 -
          C (δ : intermediateFieldAlgebraicClosure p) * (wittVectorSubfield_4 p Ψ).coeff 0 ^ p * X (comapIffValuation 1 1) ∧
  supIdentity p a b (polynomialPderiv_2 p a Ψ) = C (a : intermediateFieldAlgebraicClosure p) * X (comapIffValuation 0 0) ^ p * (wittVectorSubfield_4 p Ψ).coeff 1 -
          C (δ : intermediateFieldAlgebraicClosure p) * (wittVectorSubfield_4 p Ψ).coeff 0 ^ p * X (comapIffValuation 0 1)

def PrimeEvalIdentityCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ) (f : intermediateFieldFrame p),
  evalIdentity_38 p a b x (Polynomial.C f) = eval (fun i => (x i : intermediateFieldAlgebraicClosure p)) f

def PrimeSupIdentityCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : submoduleBinaryPolynomial p), CoeffIsWeightedHomogeneousCondition p a b E Q →
  supIdentity p a b Q ∈ submoduleDep p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) ((E : ℝ) / p)

def PrimeSubmoduleDepCondition_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ω : Fin 2 → ℝ) (n : ℕ) (F : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent) (G A : ℕ → idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent)
  (w : ℝ) (g : ℕ → ℝ), F ∈ submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) ω w → (∀ j, G j ∈ submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) ω (g j)) →
  F = ∑ j ∈ Finset.range (n + 1), G j * A j →
  ∃ A' : ℕ → idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent, (∀ j, A' j ∈ submoduleDep p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) ω (w - g j)) ∧ F = ∑ j ∈ Finset.range (n + 1), G j * A' j

def PrimeMvPolynomialCondition_22 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  sumPolynomialInProof p b (polynomialPderiv p b Ψ) = -Polynomial.C (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomInProof p Ψ ^ (p - 1) * pderiv 0 (castRingHomInProof p Ψ)) ∧
  (IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Ψ δ → ∀ l m : ZMod p,
    ∃ g : intermediateFieldFrame p, sumPolynomialInProof p b (polynomialAlgebraMap p a b l m Ψ) = Polynomial.C (castRingHomInProof p Ψ ^ (p - 1) * g))

def PrimePolynomialCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (b : ℕ) (f : submoduleBinaryPolynomial p),
  (sumPolynomialInProof p b)^[p] f = Polynomial.C (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p) * Polynomial.derivative f

def PrimeNatDegreeCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (f g : submoduleBinaryPolynomial p),
  (CoeffIsWeightedHomogeneousCondition p a b E f → CoeffIsWeightedHomogeneousCondition p a b (E - a) (sumPolynomialInProof p b f)) ∧ (sumPolynomialInProof p b f).natDegree ≤ f.natDegree ∧
  sumPolynomialInProof p b (f * g) = sumPolynomialInProof p b f * g + f * sumPolynomialInProof p b g ∧ sumPolynomialInProof p b (f + g) = sumPolynomialInProof p b f + sumPolynomialInProof p b g

def PrimeCondition_28 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (h : intermediateFieldFrame p) (om Q : submoduleBinaryPolynomial p), PolynomialIsWeightedHomogeneous p a b h om → IsWeightedHomogeneousArithmetic p a b h om 0 Q

def PrimeCondition_21 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r : ℕ) (h : intermediateFieldFrame p) (om Q : submoduleBinaryPolynomial p),
  PolynomialIsWeightedHomogeneous p a b h om → IsWeightedHomogeneousArithmetic p a b h om r Q → IsWeightedHomogeneousArithmetic p a b h om (r - 1) (sumPolynomialInProof p b Q)

def PrimePolynomialCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r k : ℕ) (h g : intermediateFieldFrame p) (om Q : submoduleBinaryPolynomial p),
  IsWeightedHomogeneousArithmetic p a b h om r Q → IsWeightedHomogeneousArithmetic p a b h om (r + k) (Polynomial.C (h ^ k * g) * Q)

def PrimeMvPolynomialCondition_33 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ r : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m l' m' : ZMod p) (Q : submoduleBinaryPolynomial p),
  DataImpl a b δ Φ → SquarefreeCondition p a b Φ → δ + 2 < p →
  IsRelPrime (ContainsSpecialLinearCardCondition_3 p l m Φ) (castRingHomInProof p Φ) → (a = b ∨ l * m = 0) → IsRelPrime (ContainsSpecialLinearCardCondition_3 p l' m' Φ) (castRingHomInProof p Φ) → (a = b ∨ l' * m' = 0) →
  IsWeightedHomogeneousArithmetic p a b (castRingHomInProof p Φ) (polynomialAlgebraMap p a b l m Φ) r Q → IsWeightedHomogeneousArithmetic p a b (castRingHomInProof p Φ) (polynomialAlgebraMap p a b l' m' Φ) r Q

def PrimeMvPolynomialCondition_37 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m : ZMod p),
  IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ → IsRelPrime (ContainsSpecialLinearCardCondition_3 p l m Φ) (castRingHomInProof p Φ) → (a = b ∨ l * m = 0) →
  PolynomialIsWeightedHomogeneous p a b (castRingHomInProof p Φ) (polynomialAlgebraMap p a b l m Φ)

def PrimeCoprimeCondition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ), 0 < a → 0 < b → Nat.Coprime a b → a * b < p →
  ¬ (p : ℤ) ∣ x 0 * x 1 → PolynomialIsWeightedHomogeneous p a b (castRingHomInProof p (mvPolynomialInProof_15 a b x)) (polynomialPderiv p b (mvPolynomialInProof_15 a b x))

def PrimeMvPolynomialCondition_40 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  DataImpl a b δ Φ → SquarefreeCondition p a b Φ → δ < p → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ → IsRelPrime (castRingHomInProof p (mvPolynomialInProof_15 a b x)) (castRingHomInProof p Φ)

def PrimeCoprimeCondition_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E i : ℕ) (x : Fin 2 → ℤ) (Q : submoduleBinaryPolynomial p),
  0 < a → 0 < b → Nat.Coprime a b → a * b < p → ¬ (p : ℤ) ∣ x 0 * x 1 → CoeffIsWeightedHomogeneousCondition p a b E Q → i + 1 < p →
  IsWeightedHomogeneousArithmetic p a b (castRingHomInProof p (mvPolynomialInProof_15 a b x)) (polynomialPderiv p b (mvPolynomialInProof_15 a b x)) i Q →
  ¬ IsWeightedHomogeneousArithmetic p a b (castRingHomInProof p (mvPolynomialInProof_15 a b x)) (polynomialPderiv p b (mvPolynomialInProof_15 a b x)) (i + 1) Q →
  evalIdentity_38 p a b x ((sumPolynomialInProof p b)^[i] Q) ≠ 0


def PrimeNatDegreeCondition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (b T : ℕ) (Q : submoduleBinaryPolynomial p), 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p →
  (pderivDivisibility p b T Q).det ≠ 0

def PrimeNatDegreeCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b T r m : ℕ) (h : intermediateFieldFrame p) (om Q : submoduleBinaryPolynomial p),
  PolynomialIsWeightedHomogeneous p a b h om → Q.natDegree ≤ T → IsWeightedHomogeneousArithmetic p a b h om r Q →
  m + T * (T + 1) / 2 ≤ ∑ j ∈ Finset.range (T + 1), (r - p * j) → h ^ m ∣ (pderivDivisibility p b T Q).det

def PrimePderivDivisibilityCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T : ℕ) (Q : submoduleBinaryPolynomial p), CoeffIsWeightedHomogeneousCondition p a b E Q →
  ∃ w : ℕ, (pderivDivisibility p b T Q).det.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w ∧
    w ≤ ∑ j ∈ Finset.range (T + 1), (E - p * (a + b) * j)

def PrimeIsWeightedHomogeneousCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b w r : ℕ) (f : intermediateFieldFrame p) (h : Fin r → intermediateFieldFrame p) (δ m : Fin r → ℕ),
  0 < a → 0 < b → f ≠ 0 → f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w →
  (∀ s, (h s).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (δ s) ∧ h s ^ m s ∣ f) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) → ∑ s, δ s * m s ≤ w

def PrimeNatDegreeCondition_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T r : ℕ) (h : Fin r → intermediateFieldFrame p) (om : Fin r → submoduleBinaryPolynomial p) (δ i : Fin r → ℕ)
  (Q : submoduleBinaryPolynomial p), 0 < a → 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p → CoeffIsWeightedHomogeneousCondition p a b E Q →
  (∀ s, (h s).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (δ s) ∧ PolynomialIsWeightedHomogeneous p a b (h s) (om s) ∧ IsWeightedHomogeneousArithmetic p a b (h s) (om s) (i s) Q) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) →
  ∑ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1)) ≤
    (T + 1) * (2 * E - p * (a + b) * T)

def CoprimeRangeFilterCondition : Prop := ∀ a b w : ℕ, 0 < a → 0 < b → Nat.Coprime a b → w + 1 ≤ a * b * (rangeFilter a b w + 1)

def PrimeZModCondition_33 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ E T n : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ),
  0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ → δ < p → IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ → castRingHomInProof p Φ ≠ 0 →
  IsRelPrime (ContainsSpecialLinearCardCondition_3 p l m Φ) (castRingHomInProof p Φ) → (a = b ∨ l * m = 0) →
  ∑ j ∈ Finset.range (T + 1), p * (n - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then rangeFilter a b (E - p * (a + b) * j) else 0) →
  ∃ Q : submoduleBinaryPolynomial p, Q ≠ 0 ∧ CoeffIsWeightedHomogeneousCondition p a b E Q ∧ Q.natDegree ≤ T ∧ IsWeightedHomogeneousArithmetic p a b (castRingHomInProof p Φ) (polynomialAlgebraMap p a b l m Φ) (p * n) Q

def NumberFieldDepthCountPminData : Prop := ∀ a b δ ν p : ℕ, 0 < a → a ≤ b → Nat.Coprime a b → a + b < δ → a * b ∣ δ → 1 ≤ ν →
  (δ + ν + 2) ^ 5 < p → ∃ T E : ℕ, 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧
  ∑ j ∈ Finset.range (T + 1), p * (ν - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then rangeFilter a b (E - p * (a + b) * j) else 0) ∧
  ∀ T' i : ℕ, T' ≤ T →
    (δ : ℤ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((p * ν - p * j : ℕ) : ℤ) - T' * (T' + 1)) +
      (a * b : ℕ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((i - p * j : ℕ) : ℤ) - T' * (T' + 1)) ≤
      (T' + 1) * (2 * E - p * (a + b) * T') →
    i + 1 < p ∧ ((E + i * (δ - a) : ℕ) : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)

def PrimeZModCondition_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  DataImpl a b δ Φ → SquarefreeCondition p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p →
  IsRelPrime (ContainsSpecialLinearCardCondition_3 p l m Φ) (castRingHomInProof p Φ) → (a = b ∨ l * m = 0) → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : submoduleBinaryPolynomial p) (E T : ℕ), Q.natDegree ≤ T ∧ 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧ CoeffIsWeightedHomogeneousCondition p a b E Q ∧
    (E : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1) ∧
    IsWeightedHomogeneousArithmetic p a b (castRingHomInProof p Φ) (polynomialAlgebraMap p a b l m Φ) (p * ν) Q ∧ evalIdentity_38 p a b x Q ≠ 0

def PrimeIsUnitCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T isUnitInProof : ℕ) (u v : intermediateFieldFrame p) (Q : submoduleBinaryPolynomial p), Q.natDegree ≤ T →
  ∃ c : ℕ → intermediateFieldFrame p, Polynomial.C (u ^ T) * Q =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j ∧
    (CoeffIsWeightedHomogeneousCondition p a b E Q → u.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) isUnitInProof →
      v.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (isUnitInProof + p * (a + b)) →
      ∀ j, (c j).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (E + T * isUnitInProof - j * (isUnitInProof + p * (a + b))))

def PrimeIsRelPrimeCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r T : ℕ) (h u v : intermediateFieldFrame p) (c : ℕ → intermediateFieldFrame p) (Q : submoduleBinaryPolynomial p),
  IsRelPrime u h → IsWeightedHomogeneousArithmetic p a b h (Polynomial.C u * Polynomial.X + Polynomial.C v) r Q → Q.natDegree ≤ T →
  Polynomial.C (u ^ T) * Q =
    ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j →
  ∀ j ≤ T, h ^ (r - p * j) ∣ c j

def RangeCondition_2 : Prop := ∀ (R : Type) [CommRing R] (A B β γ : R) (ν T : ℕ) (e : ℕ → R), ∃ A' : ℕ → R,
  ∑ j ∈ Finset.range (T + 1), A ^ (ν - j) * e j * (β * B + γ * A) ^ j =
    ∑ j ∈ Finset.range (ν + 1), A ^ (ν - j) * B ^ j * A' j

def MatrixDetCondition_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b wf matrixInProof_104 K : ℕ) (f g : intermediateFieldFrame p) (i : Fin 2), 0 < a → 0 < b → Nat.Coprime a b →
  f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) wf → g.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) matrixInProof_104 → IsRelPrime f g →
  wf + matrixInProof_104 < Arithmetic.Roth.wt a b i * K + a + b → ∃ A B : intermediateFieldFrame p, X i ^ K = A * f + B * g

def PrimeMvPolynomialCondition_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), DataImpl a b δ Φ → SquarefreeCondition p a b Φ →
  δ + 2 < p → ∃ (l₁ m₁ l₂ m₂ : ZMod p) (w₁ w₂ : ℕ), w₁ < δ ∧ w₂ < δ ∧
    IsRelPrime (ContainsSpecialLinearCardCondition_3 p l₁ m₁ Φ) (castRingHomInProof p Φ) ∧ (a = b ∨ l₁ * m₁ = 0) ∧ (ContainsSpecialLinearCardCondition_3 p l₁ m₁ Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w₁ ∧
    IsRelPrime (ContainsSpecialLinearCardCondition_3 p l₂ m₂ Φ) (castRingHomInProof p Φ) ∧ (a = b ∨ l₂ * m₂ = 0) ∧ (ContainsSpecialLinearCardCondition_3 p l₂ m₂ Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w₂ ∧
    IsRelPrime (ContainsSpecialLinearCardCondition_3 p l₁ m₁ Φ) (ContainsSpecialLinearCardCondition_3 p l₂ m₂ Φ)

def PrimeMvPolynomialCondition_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν E T : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (Q : submoduleBinaryPolynomial p),
  DataImpl a b δ Φ → SquarefreeCondition p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p → Q.natDegree ≤ T → 2 * δ * T ≤ (δ + ν + 2) ^ 3 →
  CoeffIsWeightedHomogeneousCondition p a b E Q →
  (∀ l m : ZMod p, IsRelPrime (ContainsSpecialLinearCardCondition_3 p l m Φ) (castRingHomInProof p Φ) → (a = b ∨ l * m = 0) →
    IsWeightedHomogeneousArithmetic p a b (castRingHomInProof p Φ) (polynomialAlgebraMap p a b l m Φ) (p * ν) Q) →
  ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent), K ≤ (δ + ν + 2) ^ 3 ∧
    (∀ j, A j ∈ submoduleDep p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (arithmeticRoth_51 a b) ((E : ℝ) / p + arithmeticRoth_51 a b i * K - δ * ν)) ∧
    grpOver p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) (X i) ^ K * supIdentity p a b Q = ∑ j ∈ Finset.range (ν + 1),
      (wittVectorSubfield_4 p Φ).coeff 0 ^ (p * (ν - j)) * (wittVectorSubfield_4 p Φ).coeff 1 ^ j * A j

def MvPolynomialDataCondition_10 : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), DataImpl a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ intLogHeight D ≤ 8 * δ * (Real.log (max 1 (IsOpenIsConnectedCondition Φ)) + δ) ∧
    ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → δ < p → SquarefreeCondition p a b Φ


def MvPolynomialDataCondition_2 : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), DataImpl a b δ Φ → a * b ∣ δ

def PrimeCoprimeCondition_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ m w : ℕ) (h : intermediateFieldFrame p), 0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ →
  h ≠ 0 → h.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ →
  ∃ L : intermediateFieldFrame p →ₗ[intermediateFieldAlgebraicClosure p] (Fin (m * (δ / (a * b))) → intermediateFieldAlgebraicClosure p),
    ∀ f : intermediateFieldFrame p, f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w → L f = 0 → h ^ m ∣ f

end Arithmetic.Roth.WittDerivationOperator
