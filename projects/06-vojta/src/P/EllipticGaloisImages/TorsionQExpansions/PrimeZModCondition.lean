module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.TorsionQExpansions.RealCondition

@[expose] public section

namespace Corollaries.GenElimCondition

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

def PrimeZModCondition_2 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    periodPair_2 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = periodPair_2 k p v τ

def PrimeZModCondition : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ subringInProof_6 p) ∧
      SummableExpCondition p p (fun τ => corollariesInProof_2 k p * periodPair_2 k p v τ) β

def PrimeZModCondition_5 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → IsUnit s → σ (zModStdAddChar p) = zModStdAddChar p ^ s.val →
    SummableExpCondition p p (fun τ => corollariesInProof_2 k p * periodPair_2 k p v τ) β →
    SummableExpCondition p p (fun τ => corollariesInProof_2 k p * periodPair_2 k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def PrimeZModCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (τ : ℍ),
    periodPair_2 0 p v τ ^ 2 = (modularFormDiscriminant τ - 1728) * periodPair_2 1 p v τ ∧
      periodPair_2 0 p v τ ^ 3 = modularFormDiscriminant τ * (modularFormDiscriminant τ - 1728) * periodPair_2 2 p v τ

def PrimeZModCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, periodPairWeierstrassP p a τ ≠ periodPairWeierstrassP p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ subringInProof_6 p ∧ β' n ∈ subringInProof_6 p) ∧
      SummableExpCondition p A (fun τ => p ^ m * periodPair_9 p a b τ) β ∧
      SummableExpCondition p A (fun τ => p ^ m / periodPair_9 p a b τ) β'

def PrimeMatrixCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 37 ≤ p → μ.card ≤ 6 → DetDetIdentityCondition μ →
    IsUnit M'.det →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def PrimeMvPolynomialCondition_6 : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact (1 < p)], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), mvPolynomialZMod_2 k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (mvPolynomialZMod_2 k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ subringInProof_6 p, β n = l * c) ∧
      SummableExpCondition p A (fun τ => (mvPolynomialZMod_2 k p l (g • τ)).coeff m) β

def PrimeZModCondition_13 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    periodPairWeierstrassP p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * periodPairWeierstrassP p v τ

def PrimeZModCondition_7 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      SummableExpCondition p p (fun τ => corollariesInProof_2 0 p * periodPair_2 0 p ![s, -1] τ) β →
      SummableExpCondition p p (fun τ => corollariesInProof_2 0 p * periodPair_2 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (zModStdAddChar p ^ s.val - zModStdAddChar p ^ s'.val)

end Corollaries.GenElimCondition
