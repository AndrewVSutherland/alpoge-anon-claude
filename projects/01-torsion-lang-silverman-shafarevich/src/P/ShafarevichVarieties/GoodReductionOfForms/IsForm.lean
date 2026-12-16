import P.ShafarevichVarieties.GeneralTypeCase.Smooth
import P.ShafarevichVarieties.GoodReductionOfForms.ArithmeticAction

noncomputable section

open MvPolynomial IntermediateField ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase

namespace ProjectiveVarieties.CompactnessTopTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ}

def IsTranscendenceBasisMatrixCondition (O : ValuationSubring K) (u : Fin n → K) (i : Fin n) (D : Fin n → Derivation k K K) : Prop :=
  IsTranscendenceBasis k u ∧ (Matrix.of fun a b => D a (u b)) = 1 ∧ (∀ a, O.valuation a < 1 ↔ a / u i ∈ O) ∧
    ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1

variable (k) in
def DerivationUnivCondition (μ : ValuationSubring K → ℕ) (z : Fin n → K) (π : (Fin m → Fin n) → K) : Prop :=
  ∀ O u i (D : Fin n → Derivation k K K), IsTranscendenceBasisMatrixCondition O u i D → ∀ (I : Fin m → Fin n) (c : ℕ),
    c = (Finset.univ.filter fun s => I s = i).card → (∑ J, π J * ∏ s, D (I s) (z (J s))) * u i ^ (c - c ⌈/⌉ μ O) ∈ O

variable (k) in
def IsFormImpl (μ : ValuationSubring K → ℕ) (z : Fin n → K) (M : ℕ) (g : K) : Prop :=
  ∀ O u i (D : Fin n → Derivation k K K), IsTranscendenceBasisMatrixCondition O u i D →
    g * (Matrix.of fun a b => D a (z b)).det ^ M * u i ^ (M - M ⌈/⌉ μ O) ∈ O

def AlgebraicClosureValuationSubring : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra (AlgebraicClosure ℚ) k] [Algebra k K] (n m q : ℕ)
  (z : Fin n → K) (y : Fin q → K) (μ : ValuationSubring K → ℕ) (π : (Fin m → Fin n) → K),
  (⊤ : IntermediateField (AlgebraicClosure ℚ) k).FG → adjoin k (Set.range y) = ⊤ → IsTranscendenceBasis k z →
  (∀ O, (∀ i, y i ∈ O) → μ O = 1) → {O | ¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0}.Finite → π ≠ 0 → DerivationUnivCondition k μ z π →
  (∀ a, DerivationUnivCondition k μ z (z a • π)) → ∃ M > 0, ∃ g ≠ 0, IsFormImpl k μ z M g ∧ ∀ a, IsFormImpl k μ z M (g * z a)

def Base : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (A : Subalgebra ℚ K) [IsFractionRing A K]
  (I : Ideal (MvPolynomial (Fin N) A)), A.FG → SmoothCase.IsSmooth n I →
  (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) →
  (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField (I.map (map (algebraMap A K))) x →
    GT.GeneralType K R) → ∃ (p M : ℕ) (τ : Fin p → K) (f : K) (χ : MvPolynomial (Fin (n + 1)) K),
    AlgebraicIndependent ℚ τ ∧ f ≠ 0 ∧ χ ≠ 0 ∧ (∀ α, χ.coeff α ∈ adjoin ℚ (Set.range τ)) ∧
    (∃ (R : Type) (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
      IsFunctionField (I.map (map (algebraMap A (AlgebraicClosure K)))) x ∧ adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧
        aeval t (map (algebraMap K (AlgebraicClosure K)) χ) = 0) ∧
    ∀ O : ValuationSubring K, (∀ c : ℚ, (c : K) ∈ O) → ∃ ρ, SmoothHypersurfaces.Frame ℚ O {z | (A : Set K) ⊆ O → O.valuation z = 1} τ ρ ∧
      f * ρ ^ M ∈ O ∧ ∀ a, f * τ a * ρ ^ M ∈ O

def CharZeroIntermediateFieldCondition_2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → LowStepFtopData a b fun N d r => (2 * r) ^ G (N + d + a + b)

end ProjectiveVarieties.CompactnessTopTheory
