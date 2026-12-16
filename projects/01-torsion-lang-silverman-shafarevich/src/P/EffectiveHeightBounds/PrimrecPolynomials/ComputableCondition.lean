module
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace DependentEqnMvPolynomialDependent

variable {ι : Type} [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι)

structure TowerDependentDegreeDependentData where
  towerImpl : ι
  zMembership_3 : towerImpl ∈ V.dependent
  degree : ℕ
  degree_pos : 0 < degree
  leading : MvPolynomial ι ℤ
  remainder : MvPolynomial ι ℤ
  hEqnEqLeading : V.eqn ⟨towerImpl, zMembership_3⟩ = leading * X towerImpl ^ degree + remainder
  hRemainderLtDegree : remainder.degreeOf towerImpl < degree
  hVarsEqTower : ∀ v ∈ (V.eqn ⟨towerImpl, zMembership_3⟩).vars, v ∉ V.dependent ∨ v = towerImpl
  hVNotMemDependent : ∀ v ∈ leading.vars, v ∉ V.dependent
  denominator : MvPolynomial ι ℤ
  hVNotMemDependent_2 : ∀ v ∈ denominator.vars, v ∉ V.dependent
  aevalDistinct_3 : ι → MvPolynomial ι ℤ
  dependentTower : ∀ x ∈ V.dependent, x ≠ towerImpl → ∀ v ∈ (aevalDistinct_3 x).vars,
    v ∉ V.dependent ∨ v = towerImpl
  hTowerDistinct : ∀ x : V.dependent, (x : ι) ≠ towerImpl →
    V.eqn x = denominator * X (x : ι) - aevalDistinct_3 x
  discriminant : MvPolynomial ι ℤ
  hVNotMemDependent_3 : ∀ v ∈ discriminant.vars, v ∉ V.dependent
  gcdAInProof : MvPolynomial ι ℤ
  gcdBGcdA : MvPolynomial ι ℤ
  normIdentity_2 : gcdAInProof * V.eqn ⟨towerImpl, zMembership_3⟩ +
    gcdBGcdA * pderiv towerImpl (V.eqn ⟨towerImpl, zMembership_3⟩) = discriminant
  hLeadingDivisibility : leading ∣ V.Δ
  hDenominatorDivisibility : denominator ∣ V.Δ
  hDiscriminantDivisibility : discriminant ∣ V.Δ

def DependentCondition : Prop := Nonempty V.TowerDependentDegreeDependentData

end DependentEqnMvPolynomialDependent

def dependentInProof_6 (s : ℕ) : ℕ := (s + 2) ^ 2

def dependentInProof_4 (s : ℕ) : ℕ := 8 * (s + 2) ^ 3

def MvPolynomialAevalCondition_23 (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (s : ℕ), V.DependentCondition →
    V.CardEqnCondition s → ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def ComputableCondition_91 : Prop :=
  ∃ T C : ℕ → ℕ, Computable T ∧ Computable C ∧ MvPolynomialAevalCondition_23 T C

def dependentInProof_7 (s : ℕ) : ℕ := 2 * (s + 1) ^ 4

def dependentInProof_5 (s k : ℕ) : ℕ := k * (dependentInProof_7 s + s + 1)

def dependentInProof_3 (s k : ℕ) : ℕ :=
  k + (dependentInProof_7 s + s + 1 + dependentInProof_5 s k + k) * k + k * s

def dependentInProof_2 (T : ℕ → ℕ) (s k : ℕ) : ℕ := k + T s * (dependentInProof_5 s k + 1)

def dependentInProof (T C : ℕ → ℕ) (s k : ℕ) : ℕ :=
  k + dependentInProof_3 s k + s + (dependentInProof_5 s k + 1) * (s * T s + C s)

def PrimeSubfieldCondition_23 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (s k : ℕ), V.DependentCondition →
    V.CardEqnCondition s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2), A ∈ submoduleDep p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p ι S), V.IsPointInProof x →
        ev (ResidueGeometry.PrimeFieldClosure p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ submoduleDep p _ _ 1 (k₁ s k)) ∧
        V.subfieldInProof_11 p ^ T s k * A = ∑ i, ∑ j, B i j * (V.evalEqZero_4 p i).coeff j

def ComputableCondition_40 : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    PrimeSubfieldCondition_23 T k₁ p₀

end Arithmetic.AbelianHeights
