import P.AbcPolynomialMethod.FinalStage.PermEmpty

section

noncomputable section
namespace ExplicitBounds.SharpInequalityReduction
open MvPolynomial IntermediateField

abbrev mvPolynomialFractionRing_2 (s : ℕ) := MvPolynomial (Fin s) ℤ

abbrev fractionRingAlgebraicClosure (s : ℕ) := FractionRing (mvPolynomialFractionRing_2 s)

abbrev algebraicClosureIntegralClosure (s : ℕ) := AlgebraicClosure (fractionRingAlgebraicClosure s)

abbrev integralClosureIntermediateField (s : ℕ) := integralClosure (mvPolynomialFractionRing_2 s) (algebraicClosureIntegralClosure s)

abbrev intermediateFieldInProof_17 (s : ℕ) := IntermediateField (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s)

abbrev derivationInProof_4 {s : ℕ} : mvPolynomialFractionRing_2 s →+* integralClosureIntermediateField s := algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s)

def algebraMapMvPolynomial {s : ℕ} (K : intermediateFieldInProof_17 s) (i : Fin s) : K :=
  algebraMap (fractionRingAlgebraicClosure s) K (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (MvPolynomial.X i))

def DerivationMvPolynomialCondition (X b : ℕ) {s : ℕ} (y : integralClosureIntermediateField s) : Prop :=
  ∀ (χ : integralClosureIntermediateField s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (derivationInProof_4 (MvPolynomial.X i))‖ ≤ r) →
    ‖χ y‖ ≤ (X * r) ^ b

def ArithmeticSubmoduleMatrixCondition (X b : ℕ) {s : ℕ} {K : intermediateFieldInProof_17 s} (f : K) : Prop :=
  ∃ y z : integralClosureIntermediateField s, (y : algebraicClosureIntegralClosure s) ∈ K ∧ (z : algebraicClosureIntegralClosure s) ∈ K ∧ DerivationMvPolynomialCondition X b y ∧ DerivationMvPolynomialCondition X b z ∧
    z ≠ 0 ∧ (f : algebraicClosureIntegralClosure s) * z = y

structure IntermediateFieldDerivationCoordData {s : ℕ} (K : intermediateFieldInProof_17 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (algebraMapMvPolynomial K j) = if i = j then 1 else 0

def IntermediateFieldDerivationCoordData.mvPolynomialInProof_210 {s : ℕ} {K : intermediateFieldInProof_17 s} (𝒟 : IntermediateFieldDerivationCoordData K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

def MvPolynomialMaxCondition : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (MatrixDerivationCondition X a P → a ≤ b → MatrixDerivationCondition X b P) ∧ (MatrixDerivationCondition X b P → MatrixDerivationCondition X b (-P)) ∧
    (MatrixDerivationCondition X a P → MatrixDerivationCondition X b P' → MatrixDerivationCondition X (max a b + 1) (P + P')) ∧
    (MatrixDerivationCondition X a P → MatrixDerivationCondition X b P' → MatrixDerivationCondition X (a + b) (P * P')) ∧
    (∀ i, MatrixDerivationCondition X b P → MatrixDerivationCondition X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), MatrixDerivationCondition X a P → (∀ i, MatrixDerivationCondition X b (Q i)) →
      MatrixDerivationCondition X (a + a * b) (aeval Q P)

def MaxDerivationCondition : Prop :=
  ∀ (s X a b : ℕ) (y y' : integralClosureIntermediateField s), 2 ≤ X →
    (DerivationMvPolynomialCondition X a y → a ≤ b → DerivationMvPolynomialCondition X b y) ∧ (DerivationMvPolynomialCondition X b y → DerivationMvPolynomialCondition X b (-y)) ∧
    (DerivationMvPolynomialCondition X a y → DerivationMvPolynomialCondition X b y' → DerivationMvPolynomialCondition X (max a b + 1) (y + y')) ∧
    (DerivationMvPolynomialCondition X a y → DerivationMvPolynomialCondition X b y' → DerivationMvPolynomialCondition X (a + b) (y * y')) ∧
    (∀ P : mvPolynomialFractionRing_2 s, MatrixDerivationCondition X b P → DerivationMvPolynomialCondition X b (derivationInProof_4 P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → integralClosureIntermediateField s), MatrixDerivationCondition X a P →
      (∀ i, DerivationMvPolynomialCondition X b (v i)) → DerivationMvPolynomialCondition X (a + a * b) (aeval v P)) ∧
    ∀ (φ : algebraicClosureIntegralClosure s ≃ₐ[fractionRingAlgebraicClosure s] algebraicClosureIntegralClosure s) (hφ : IsIntegral (mvPolynomialFractionRing_2 s) (φ y)), DerivationMvPolynomialCondition X b y →
      DerivationMvPolynomialCondition X b (⟨φ y, hφ⟩ : integralClosureIntermediateField s)

def DerivationMvPolynomialCondition_3 : Prop :=
  ∀ (s : ℕ) (t : Fin s → ℂ), ∃ χ : integralClosureIntermediateField s →+* ℂ, ∀ i, χ (derivationInProof_4 (MvPolynomial.X i)) = t i

def PolynomialMonicCondition_3 : Prop :=
  ∀ (X b s : ℕ) (q : Polynomial (integralClosureIntermediateField s)) (y : integralClosureIntermediateField s), 2 ≤ X → q.Monic →
    (∀ k, DerivationMvPolynomialCondition X b (q.coeff k)) → q.IsRoot y → DerivationMvPolynomialCondition X (b + 1) y

def PolynomialMonicCondition_4 : Prop :=
  ∀ (s n : ℕ) (q : Polynomial (integralClosureIntermediateField s)) (χ : integralClosureIntermediateField s →+* ℂ) (c : Fin n → ℂ), q.Monic →
    q.map χ = ∏ i, (Polynomial.X - Polynomial.C (c i)) →
    ∃ y : Fin n → integralClosureIntermediateField s, q = ∏ i, (Polynomial.X - Polynomial.C (y i)) ∧ ∀ i, χ (y i) = c i

def PolynomialMonicCondition_2 : Prop :=
  ∀ (s : ℕ) (q : Polynomial (integralClosureIntermediateField s)) (χ : integralClosureIntermediateField s →+* ℂ) (c : ℂ), q.Monic → (q.map χ).IsRoot c →
    ∃ y, q.IsRoot y ∧ χ y = c

def DerivationTotalDegreeCondition : Prop :=
  ∀ (X b s : ℕ) (P : mvPolynomialFractionRing_2 s), 2 ≤ X → DerivationMvPolynomialCondition X b (derivationInProof_4 P) →
    P.totalDegree ≤ b ∧ (∀ a, (P.coeff a).natAbs ≤ X ^ b) ∧ MatrixDerivationCondition X (b + s * b) P

def ArithmeticSubmoduleMatrixCondition_19 : Prop := DerivationMvPolynomialCondition_3 → DerivationTotalDegreeCondition

def IntermediateFieldFiniteDimensional_5 : Prop :=
  ∀ (X b N s : ℕ) (K : intermediateFieldInProof_17 s) [FiniteDimensional (fractionRingAlgebraicClosure s) K] (y : integralClosureIntermediateField s)
    (hy : (y : algebraicClosureIntegralClosure s) ∈ K),
    2 ≤ X → Module.finrank (fractionRingAlgebraicClosure s) K ≤ N → DerivationMvPolynomialCondition X b y →
    NatDegreeCoeffCondition X ((s + 1) * (N * b + N)) (minpoly (mvPolynomialFractionRing_2 s) y) ∧
    (minpoly (mvPolynomialFractionRing_2 s) y).natDegree ≤ N ∧
    (∃ P : mvPolynomialFractionRing_2 s, algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) P = Algebra.trace (fractionRingAlgebraicClosure s) K ⟨y, hy⟩ ∧
      DerivationMvPolynomialCondition X (b + N) (derivationInProof_4 P)) ∧
    ∃ (P : mvPolynomialFractionRing_2 s) (y' : integralClosureIntermediateField s), (y' : algebraicClosureIntegralClosure s) ∈ K ∧ derivationInProof_4 P = y * y' ∧ (y ≠ 0 → P ≠ 0) ∧
      DerivationMvPolynomialCondition X (2 * (N * b + N)) (derivationInProof_4 P) ∧ DerivationMvPolynomialCondition X (2 * (N * b + N)) y'

def MinpolyNatDegreeCondition_3 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : integralClosureIntermediateField s), 2 ≤ X → s ≤ b → DerivationMvPolynomialCondition X b Θ → (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree ≤ b →
    ∃ ν : mvPolynomialFractionRing_2 s, ν ≠ 0 ∧ MatrixDerivationCondition X (G b) ν ∧
      (∃ e : Polynomial (mvPolynomialFractionRing_2 s),
        Polynomial.aeval Θ (minpoly (mvPolynomialFractionRing_2 s) Θ).derivative * Polynomial.aeval Θ e =
          derivationInProof_4 (ν ^ 2)) ∧
      ∀ y : integralClosureIntermediateField s, (y : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯ → DerivationMvPolynomialCondition X b y →
        ∃ e : Polynomial (mvPolynomialFractionRing_2 s), NatDegreeCoeffCondition X (G b) e ∧ derivationInProof_4 ν * y = Polynomial.aeval Θ e

def IntermediateFieldFiniteDimensional_7 : Prop :=
  ∀ (s : ℕ) (K : intermediateFieldInProof_17 s) [FiniteDimensional (fractionRingAlgebraicClosure s) K], Nonempty (IntermediateFieldDerivationCoordData K)

def DerivationMvPolynomialCondition_2 : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R)
    (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

def IntermediateFieldFiniteDimensional_6 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (K : intermediateFieldInProof_17 s) [FiniteDimensional (fractionRingAlgebraicClosure s) K] (𝒟 : IntermediateFieldDerivationCoordData K), 2 ≤ X → s ≤ b →
    Module.finrank (fractionRingAlgebraicClosure s) K ≤ b →
    (∀ f : K, ArithmeticSubmoduleMatrixCondition X b f → ArithmeticSubmoduleMatrixCondition X b f⁻¹ ∧ ∀ i, ArithmeticSubmoduleMatrixCondition X (G b) (𝒟.D i f)) ∧
    (∀ v : Fin s → K, (∀ a, ArithmeticSubmoduleMatrixCondition X b (v a)) → ArithmeticSubmoduleMatrixCondition X (G b) (𝒟.mvPolynomialInProof_210 v)) ∧
    ∀ (ι : Type) [Fintype ι] (v : ι → K) (P : MvPolynomial ι ℤ), Fintype.card ι ≤ b →
      (∀ i, ArithmeticSubmoduleMatrixCondition X b (v i)) → MatrixDerivationCondition X b P → ArithmeticSubmoduleMatrixCondition X (G b) (aeval v P)

def MinpolyNatDegreeCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : integralClosureIntermediateField s) (𝒟 : IntermediateFieldDerivationCoordData (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯)
    (v : Option (Fin s) → (fractionRingAlgebraicClosure s)⟮(Θ : algebraicClosureIntegralClosure s)⟯) (j : Fin s),
    2 ≤ X → s ≤ b → DerivationMvPolynomialCondition X b Θ → (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree ≤ b →
    (∀ o, ArithmeticSubmoduleMatrixCondition X b (v o)) → 𝒟.mvPolynomialInProof_210 (fun i => v (some i)) ≠ 0 →
    𝒟.mvPolynomialInProof_210 (Function.update (fun i => v (some i)) j (v none)) ≠ 0 →
    ∃ P, MatrixDerivationCondition X (G b) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0

def ArithmeticSubmoduleMatrixCondition_21 : Prop := MaxDerivationCondition → DerivationTotalDegreeCondition → IntermediateFieldFiniteDimensional_5

end ExplicitBounds.SharpInequalityReduction
