import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated

noncomputable section

namespace Arithmetic.TangentFormHeights.IsAlgClosedCharZeroCondition

open NumberField Height MvPolynomial Module

def matrixZMod_5 {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (p : Fin 3 × Fin 3) :
    MvPolynomial (Fin 3) F :=
  pderiv p.1 G * (if p.1 ∈ Λ then X p.1 else 1) * X p.2 ^ (Λ.erase p.1).card

def MvPolynomialIsHomogeneousCondition_66 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z : Fin 3 → F) (q : ℕ)
    (y : Fin q → Fin 3 → F), G.IsHomogeneous N → AlgebraicClosureAevalCondition Λ G → eval z G = 0 →
    (∀ j, EqnCondition (fun _ : Unit => G) z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → Fin 3 → F) →
    q ≤ 1

def MvPolynomialIsHomogeneousCondition_65 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F),
    G.IsHomogeneous N → AlgebraicClosureAevalCondition Λ G → eval z G = 0 → EqnCondition (fun _ : Unit => G) z y →
    LinearIndependent F ![z, y] → ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • fun i => eval z (pderiv i G)

def CharZeroMvPolynomialCondition_57 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [CharZero F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → AlgebraicClosureAevalCondition Λ G → (∀ p, (matrixZMod_5 Λ G p).IsHomogeneous (N - 1 + Λ.card)) ∧
      ∀ t : Fin 3 → AlgebraicClosure F, (∀ p, aeval t (matrixZMod_5 Λ G p) = 0) → t = 0

def NumberFieldMvPolynomialCondition_117 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F) (c : F),
    c ≠ 0 → (∀ l ∈ Λ, z l ≠ 0) → crossProduct z y = c • (fun i => eval z (pderiv i G)) →
    logHeight (fun p => eval z (matrixZMod_5 Λ G p)) ≤ logHeightMatrix (Λ : Set (Fin 3)) z (fun _ : Fin 1 => y)

def NumberFieldMvPolynomialCondition_116 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → coeffHeightImpl (matrixZMod_5 Λ G) ≤ coeffHeightImpl (fun _ : Unit => G) + finrank ℚ F * Real.log N

def ArithmeticCondition_393 : Prop :=
  NumberFieldMvPolynomialCondition_94 → MvPolynomialIsHomogeneousCondition_66 → MvPolynomialIsHomogeneousCondition_65 → CharZeroMvPolynomialCondition_57 → NumberFieldMvPolynomialCondition_117 → NumberFieldMvPolynomialCondition_116 → NumberFieldMvPolynomialCondition_53

end Arithmetic.TangentFormHeights.IsAlgClosedCharZeroCondition
