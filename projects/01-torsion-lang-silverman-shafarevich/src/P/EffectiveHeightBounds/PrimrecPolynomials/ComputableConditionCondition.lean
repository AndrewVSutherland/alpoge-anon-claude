module
public import P.EffectiveHeightBounds.WittMinpolySplitting.PrimeMvPolynomialCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def DependentEqnMvPolynomialDependent.CardEqnCondition {ι : Type} [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ (∀ i, (V.eqn i).totalDegree ≤ s ∧ ∀ a, |(V.eqn i).coeff a| ≤ s) ∧
    V.Δ.totalDegree ≤ s ∧ ∀ a, |V.Δ.coeff a| ≤ s

def CardTotalDegreeCondition {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ Fintype.card κ ≤ s ∧ ∀ j, (ρ j).totalDegree ≤ s ∧ ∀ a, |(ρ j).coeff a| ≤ s

def PrimeCharPCondition_218 (T C p₀ : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (s : ℕ), V.DependentCardCondition →
    V.CardEqnCondition s → ∀ (p : ℕ) [Fact p.Prime], p₀ s < p →
    ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C s) ∧
        map (Int.castRingHom K) V.Δ ^ T s * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def ComputableCondition_141 : Prop :=
  ∃ T C p₀ : ℕ → ℕ, Computable T ∧ Computable C ∧ Computable p₀ ∧
    PrimeCharPCondition_218 T C p₀

def MvPolynomialIdealCondition_12 (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    CardTotalDegreeCondition ρ s →
    ∃ (V : Fin (m s) → DependentEqnMvPolynomialDependent ι), (∀ t, (V t).DependentCardCondition ∧ (V t).CardEqnCondition (s' s)) ∧
      (∀ t j, (V t).Δ * ρ j ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval x ((V t).eqn i) = 0) ∧ aeval x (V t).Δ ≠ 0

def ComputableCondition_125 : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ MvPolynomialIdealCondition_12 m s'

def PrimeSubfieldCondition_44 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (s k : ℕ), V.DependentCardCondition →
    V.CardEqnCondition s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2), A ∈ submoduleDep p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p ι S), V.IsPointInProof x →
        ev (ResidueGeometry.PrimeFieldClosure p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ submoduleDep p _ _ 1 (k₁ s k)) ∧
        V.subfieldInProof_11 p ^ T s k * A = ∑ i, ∑ j, B i j * (V.evalEqZero_4 p i).coeff j

def ComputableCondition_148 : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    PrimeSubfieldCondition_44 T k₁ p₀

def ComputableConditionCondition_24 : Prop := ComputableCondition_141 → ComputableCondition_148

end Arithmetic.AbelianHeights
