module
public import P.BombieriLangHeights.AmpleCotangent.Subst

@[expose] public section

noncomputable section

namespace Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

open MvPolynomial

def MvPolynomialIsHomogeneousCondition_56 : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (z : Fin (r + 1) → K) (y : Fin n → Fin (r + 1) → K),
    (∀ p, (mvPolynomialInProof_84 z y p).IsHomogeneous 1) ∧
      (matrixCons_2 z y ≠ 0 → ∀ j, (X j : MvPolynomial (Fin n) K) ∈ Submodule.span K (Set.range (mvPolynomialInProof_84 z y)))

def MatrixMatrixConsCondition : Prop :=
  ∀ (K : Type) [CommRing K] (κ : Type) (n : ℕ) (z : κ → K) (y : Fin n → κ → K) (G : Matrix (Fin n) (Fin n) K)
    (c : Fin n → K) (I : Fin (n + 1) → κ),
    matrixCons_2 z (fun j => ∑ k, G j k • y k + c j • z) I = G.det * matrixCons_2 z y I

def MvPolynomialIsHomogeneousCondition_40 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (α π : Type) (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K)
    (m N₀ : ℕ), 0 < m → (∀ e, (ω e).IsHomogeneous m) → (∀ p, (l p).IsHomogeneous 1) →
    (∀ j, (X j : MvPolynomial (Fin n) K) ∈ Submodule.span K (Set.range l)) →
    (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N₀ → q ∈ Ideal.span (Set.range ω)) →
    ∀ (a : ℕ) (q : MvPolynomial (Fin n) K), q.IsHomogeneous (N₀ + a * m) →
      q ∈ Submodule.span K (Set.range fun AB : (Fin a → α) × (Fin N₀ → π) => mvPolynomialInProof_145 ω l AB.1 AB.2)

def IdealMvPolynomialCondition_48 : Prop :=
  ∀ (K : Type) [Field K] (n k : ℕ) (J : Ideal (MvPolynomial (Fin n) K)), 0 < n → (∀ j, X j ^ k ∈ J) →
    ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous (n * k) → q ∈ J

def MvPolynomialIsHomogeneousCondition_64 : Prop :=
  ∀ (K : Type) [Field K] (n N D : ℕ) (τ : Fin D → Fin n → ℤ), MvPolynomialIsHomogeneousCondition_52 K τ N →
    ∀ (β : Type) (e : β → MvPolynomial (Fin n) K), (∀ b, (e b).IsHomogeneous N) →
      (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N → q ∈ Submodule.span K (Set.range e)) →
      ∃ selImpl : Fin D → β, (matrixInProof_326 τ (e ∘ selImpl)).det ≠ 0

def CharZeroCondition_13 : Prop :=
  ∀ n N : ℕ, ∃ (D : ℕ) (τ : Fin D → Fin n → ℤ), ∀ (K : Type) [Field K] [CharZero K], MvPolynomialIsHomogeneousCondition_52 K τ N

def FinrankHomogeneousSubmoduleCondition_2 : Prop :=
  ∀ (K : Type) [Field K] (n N D : ℕ) (τ : Fin D → Fin n → ℤ), MvPolynomialIsHomogeneousCondition_52 K τ N →
    Module.finrank K (homogeneousSubmodule (Fin n) K N) = D ∧
      ∀ (G : Matrix (Fin n) (Fin n) K) (e : Fin D → MvPolynomial (Fin n) K), (∀ k, (e k).IsHomogeneous N) →
        (matrixInProof_326 τ fun k => subst G (e k)).det = LinearMap.det (mvPolynomialToSumCoordinateRing G N) * (matrixInProof_326 τ e).det

def MatrixMvPolynomialToSumCoordinate : Prop :=
  ∀ (K : Type) [Field K] (n N : ℕ) (G H : Matrix (Fin n) (Fin n) K),
    mvPolynomialToSumCoordinateRing (G * H) N = (mvPolynomialToSumCoordinateRing H N).comp (mvPolynomialToSumCoordinateRing G N)

def LinearMapDetCondition : Prop :=
  ∀ (K : Type) [Field K] (n N : ℕ) (d : Fin n → K),
    LinearMap.det (mvPolynomialToSumCoordinateRing (Matrix.diagonal d) N) ^ n =
      (∏ i, d i) ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))

def CharZeroLinearMapCondition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (i j : Fin n) (c : K), i ≠ j →
    LinearMap.det (mvPolynomialToSumCoordinateRing (Matrix.transvection i j c) N) = 1

def MatrixHomogeneousSubmoduleCondition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (G : Matrix (Fin n) (Fin n) K),
    LinearMap.det (mvPolynomialToSumCoordinateRing G N) ^ n = G.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))

def ArithmeticAmpleCotangentCondition_2 : Prop := MatrixMvPolynomialToSumCoordinate → LinearMapDetCondition → CharZeroLinearMapCondition → MatrixHomogeneousSubmoduleCondition

end Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory
