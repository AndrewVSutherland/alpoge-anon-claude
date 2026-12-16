module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialElimination
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)

def arithmeticInProof_41 (M g : ℕ) : ℕ := (M + 2) * (g + 1) ^ (M + 2)

def arithmeticInProof_13 (M g : ℕ) : ℕ := (g + M + 3) ^ (4 * (M + 2) ^ 3)

def arithmeticInProof_182 (M g : ℕ) : ℕ := arithmeticInProof_13 (M + 1) (arithmeticInProof_13 M g)

def InfiniteIsDomainCondition : Prop := ∀ (K A ι : Type) [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A] [Finite ι]
  (z : ι → A), Algebra.adjoin K (Set.range z) = ⊤ → ∃ (n : ℕ) (ψ : Fin n → A), AlgebraicIndependent K ψ ∧
    (∀ i, ψ i ∈ Submodule.span K (Set.range z)) ∧ Algebra.IsIntegral (Algebra.adjoin K (Set.range ψ)) A

def PrimeCharPCondition_16 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (g : ℕ) (f : Option ι → MvPolynomial ι K), 0 < g →
  (∀ o, (f o).totalDegree ≤ g) → ∃ W : MvPolynomial (Option ι) K, W ≠ 0 ∧
    W.totalDegree ≤ (card ι + 1) * g ^ card ι ∧ aeval f W = 0

def InfiniteMvPolynomialCondition : Prop := ∀ (K ι κ : Type) [Field K] [Infinite K] [Fintype ι] [Fintype κ] (g : ℕ)
  (f : κ → MvPolynomial ι K), (∀ i, (f i).totalDegree ≤ g) → (∀ y : ι → AlgebraicClosure K, ∃ i, aeval y (f i) ≠ 0) →
    ∃ h : κ → MvPolynomial ι K, (∀ i, (h i).totalDegree ≤ arithmeticInProof_41 (card ι) g) ∧ ∑ i, h i * f i = 1

def AevalElimCondition {γ ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω) : Prop :=
  ∃ y : ι → Ω, ∀ i, aeval (Sum.elim c y) (Y i) = 0

def CharZeroIsAlgClosedCondition_29 : Prop := ∀ (γ ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω), card ι ≤ M → (∀ i, Bounded g (Y i)) →
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), Bounded (arithmeticInProof_13 M g - 1) μ ∧ aeval c μ ≠ 0 ∧
      (∀ r ∈ R, Bounded (arithmeticInProof_13 M g) r ∧ aeval c r = 0) ∧
      ∀ (Ω' : Type) [Field Ω'] [CharZero Ω'] [IsAlgClosed Ω'] (c' : γ → Ω'), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        (AevalElimCondition Y c' ↔ AevalElimCondition Y c)

def EtaleCoordinatesDerivationCondition_2 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [NumberField F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, Bounded g (Y i)) →
  AevalElimCondition Y (algebraMap F (AlgebraicClosure F) ∘ c) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (y : ι → E), Module.finrank F E ≤ arithmeticInProof_13 M g ^ M ∧ (∀ l, ht (y l) ≤ arithmeticInProof_13 M g ^ 3 * (1 + ∑ j, ht (c j))) ∧
      ∀ i, aeval (Sum.elim (algebraMap F E ∘ c) y) (Y i) = 0

def HeightTransferImpl : Prop := ∀ (σ γ ι κ κ' : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Fintype κ'] (M g : ℕ)
  (V : κ' → MvPolynomial (σ ⊕ γ) ℤ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card γ ≤ M → card ι ≤ M →
  (∀ i, Bounded g (V i)) → (∀ i, Bounded g (Y i)) →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : σ → Ω) (c : γ → Ω), AlgebraicIndependent ℚ t →
    (∀ i, aeval (Sum.elim t c) (V i) = 0) → AevalElimCondition Y c) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : σ → Ω) (c : γ → Ω), (∀ i, aeval (Sum.elim t c) (V i) = 0) →
    Exceptional (arithmeticInProof_182 M g) t ∨ AevalElimCondition Y c

def LiftConditionHeightTransferCondition : Prop := InfiniteIsDomainCondition → PrimeCharPCondition_16 → InfiniteMvPolynomialCondition
def LiftConditionHeightTransferCondition_2 : Prop := InfiniteMvPolynomialCondition → CharZeroIsAlgClosedCondition_29
def LiftCondition_19 : Prop := CharZeroIsAlgClosedCondition_29 → EtaleCoordinatesDerivationCondition_2
def HeightTransferCondition : Prop := CharZeroIsAlgClosedCondition_29 → HeightTransferImpl

end Arithmetic.PolynomialElimination
