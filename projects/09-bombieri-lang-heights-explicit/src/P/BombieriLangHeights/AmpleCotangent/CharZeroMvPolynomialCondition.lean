module
public import P.BombieriLangHeights.AmpleCotangent.ArithmeticAmpleCotangentCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

open MvPolynomial

def MvPolynomialMvPolynomialCondition_6 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : MvPolynomialPosHomogeneousTrueData ρ) (n : ℕ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b : Fin (r + 1)) (a : Fin s.N),
    (mvPolynomialInProof_242 s z y b a).IsHomogeneous s.m

def MvPolynomialCardCondition_12 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : MvPolynomialPosHomogeneousTrueData ρ), s.TangentAevalCondition g → ∀ (L : Type) [Field L] [Algebra F L] (n : ℕ) (z : Fin (r + 1) → L)
    (y : Fin n → Fin (r + 1) → L) (b : Fin (r + 1)) (t : Fin n → L), (∀ j, Tangent ρ z (y j)) → aeval z g ≠ 0 →
    z b ≠ 0 → matrixCons_2 z y ≠ 0 → (∀ a, aeval (Sum.elim z (∑ j, t j • y j)) (s.σ a b) = 0) → t = 0

def MvPolynomialMvPolynomialCondition_11 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : MvPolynomialPosHomogeneousTrueData ρ), s.TangentAevalCondition g → ∀ (n : ℕ) (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
    mvPolynomialInProof_677 r j * rename Sum.inl g * denInProof n b * matrixCons_2 (denInProof n) wittVector_54 I ∈
      (idealMvPolynomial_22 s n b).radical

def ArithmeticAmpleCotangentCondition_6 : Prop := MvPolynomialCardCondition_12 → MvPolynomialMvPolynomialCondition_11

def NumberFieldFinrankCondition_33 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : MvPolynomialPosHomogeneousTrueData ρ) (n : ℕ), 0 < n →
    (∀ (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
      mvPolynomialInProof_677 r j * rename Sum.inl g * denInProof n b * matrixCons_2 (denInProof n) wittVector_54 I ∈
        (idealMvPolynomial_22 s n b).radical) →
    ∃ N₀ : ℕ, ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, Tangent ρ z (y j)) →
      eval z g ≠ 0 → z b ≠ 0 → matrixCons_2 z y ≠ 0 → ∀ q : MvPolynomial (Fin n) F, q.IsHomogeneous N₀ →
        q ∈ Ideal.span (Set.range (mvPolynomialInProof_242 s z y b))

def CenterInvariantCondition : Prop := IdealMvPolynomialCondition_48 → NumberFieldFinrankCondition_33

def CharZeroMvPolynomialCondition_58 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : MvPolynomialPosHomogeneousTrueData ρ) (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (G : Matrix (Fin n) (Fin n) F)
    (c : Fin n → F) (b : Fin (r + 1)), (∀ j, Tangent ρ z (y j)) →
    (∀ a, mvPolynomialInProof_242 s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (mvPolynomialInProof_242 s z y b a)) ∧
      ∀ p, mvPolynomialInProof_84 z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (mvPolynomialInProof_84 z y p)

end Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory
