module
public import P.DiophantineApplications.CrossRatioHeights.Choice

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

namespace MvPolynomialIsHomogeneousAlgebraic_2

variable {F : Type} [Field F] {δ : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ)

def aevalEqZero_4 (e : Fin 2) (a : ℕ) : F := (f.form e).coeff (Finsupp.single 0 a + Finsupp.single 1 (δ - a))

def formInProof_10 (p : Fin 2 × Fin (δ + 1)) : F := f.aevalEqZero_4 p.1 p.2

def withTopInProof : Matrix (Fin 2 × Fin δ) (Fin 2 × Fin δ) F := fun r c =>
  if (r.2 : ℕ) ≤ (c.2 : ℕ) + δ * (c.1 : ℕ) ∧ (c.2 : ℕ) + δ * (c.1 : ℕ) ≤ δ + r.2 then
    f.aevalEqZero_4 r.1 (δ + r.2 - ((c.2 : ℕ) + δ * (c.1 : ℕ)))
  else 0

def mvPolynomialInProof_447 : F := f.withTopInProof.det

def mvPolynomialInProof_90 : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (mvPolynomialInProof_90 i) (f.form e)

def mvPolynomialInProof_610 (j : ℕ) (a : Fin j → Fin δ) : MvPolynomial (Fin 2) F :=
  ∏ i : Fin j, f.mvPolynomialInProof_90 i 0 ^ (a i : ℕ) * f.mvPolynomialInProof_90 i 1 ^ (δ - 1 - a i)

def MvPolynomialSubtypeCondition (v : AbsoluteValue F ℝ) : Prop :=
  IsNonarchimedean v ∧ v f.mvPolynomialInProof_447 = (⨆ p, v (f.formInProof_10 p)) ^ (2 * δ)

end MvPolynomialIsHomogeneousAlgebraic_2

def supportCoeff_32 {F : Type} [Field F] {σ : Type} (P : MvPolynomial σ F) (v : AbsoluteValue F ℝ) : ℝ :=
  ⨆ s : P.support, v (P.coeff s)

end Arithmetic.PreperiodicPoints
