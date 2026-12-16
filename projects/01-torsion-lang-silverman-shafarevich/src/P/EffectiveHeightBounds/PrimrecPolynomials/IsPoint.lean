module
public import P.NumberFieldHouses.IdealNormBounds.CardCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

structure DependentEqnMvPolynomialDependent (ι : Type) [DecidableEq ι] where
  dependent : Finset ι
  eqn : dependent → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  hMatrixDivisibility : (Matrix.of fun i j : dependent => pderiv (j : ι) (eqn i)).det ∣ Δ

namespace DependentEqnMvPolynomialDependent

variable {ι : Type} [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι)

def IsPointInProof {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : Pt p ι S) : Prop :=
  (∀ i, aeval x (V.eqn i) = 0) ∧ IsUnit ((aeval x V.Δ).coeff 0)

def evalEqZero_4 (p : ℕ) [Fact p.Prime] : Pt p V.dependent (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => 2) :=
  fun i => aeval (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p)) (V.eqn i)

def subfieldInProof_11 (p : ℕ) [Fact p.Prime] : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => 2 :=
  grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) V.Δ)

end DependentEqnMvPolynomialDependent

def PrimeCharPCondition_116 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι), ∃ T C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        map (Int.castRingHom K) V.Δ ^ T * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def PrimeSubfieldCondition_36 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (k : ℕ), ∃ T k₁ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2),
      A ∈ submoduleDep p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p ι S), V.IsPointInProof x →
        ev (ResidueGeometry.PrimeFieldClosure p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ submoduleDep p _ _ 1 k₁) ∧
        V.subfieldInProof_11 p ^ T * A = ∑ i, ∑ j, B i j * (V.evalEqZero_4 p i).coeff j

def DependentCondition_3 : Prop := PrimeCharPCondition_116 → PrimeSubfieldCondition_36

def PrimeMaxCondition_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (k T k₁ : ℕ),
    ∃ (C₀ : ℝ) (p₀ : ℕ), ∀ a : ℕ, 0 < a → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], max p₀ k' < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)),
        P ∈ submoduleDep p _ _ 1 k → R ∈ submoduleDep p _ _ 1 k → P ∈ submoduleDep p _ _ τ γ → (∀ i j, B i j ∈ submoduleDep p _ _ 1 k₁) →
        V.subfieldInProof_11 p ^ T * (P - grpOver p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.evalEqZero_4 p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P ≠ 0 →
        ∃ P' ∈ null p (ResidueGeometry.PrimeFieldClosure p) 2 k' (V.evalEqZero_4 p) τ (fun _ => a * γ + C₀)
            (fun _ (_ : Unit) => grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) ^ a) 1,
          ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P' ≠ 0

def EvalEqnCondition : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (k : ℕ), 0 < k →
    ∀ η : ℝ, 0 < η → ∃ J₀ : ℝ, ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → (∀ l, intLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → intLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2),
          P ∈ submoduleDep p _ _ 1 k ∧ R ∈ submoduleDep p _ _ 1 k ∧ P ∈ submoduleDep p _ _ τ γ ∧
          ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p ι S), V.IsPointInProof x →
            ev (ResidueGeometry.PrimeFieldClosure p) _ x P = ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X u) * R)) →
      intLogHeight (z u) ≤ (γ + η) * J

def ArithmeticSubmoduleMatrixCondition_34 : Prop :=
  Arithmetic.WittVectorMethod.Core.CardCondition_11 → PrimeSubfieldCondition_36 → PrimeMaxCondition_2 → EvalEqnCondition

end Arithmetic.AbelianHeights
