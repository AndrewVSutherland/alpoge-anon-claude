import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated

noncomputable section

namespace Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData

open NumberField Height MvPolynomial Module

def univImage (q D : ℕ) : Finset (Fin q →₀ ℕ) :=
  (Finset.Nat.antidiagonalTuple q D).map Finsupp.equivFunOnFinite.symm.toEmbedding

def UnivImageDegreeCondition : Prop :=
  ∀ q D : ℕ, (∀ μ : Fin q →₀ ℕ, μ ∈ univImage q D ↔ μ.degree = D) ∧ (0 < q → (univImage q D).card ≤ (D + 1) ^ (q - 1))

def CharZeroMvPolynomialCondition_49 : Prop :=
  InfiniteMvPolynomialCondition → ∀ (q m : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (f : ι → MvPolynomial (Fin q) F),
    0 < q → (∀ a, (f a).IsHomogeneous m) →
    (∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous (factorialInProof_4 q m) →
      g ∈ Submodule.span F (Set.range fun p : univImage q (factorialInProof_4 q m - m) × ι => monomial p.1.1 1 * f p.2)

def MvPolynomialIsHomogeneousCondition_73 : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F), (∀ b, (e b).IsHomogeneous D) →
    (∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) →
    ∃ selImpl : univImage q D → β, (Matrix.of fun μ ν : univImage q D => (e (selImpl μ)).coeff ν).det ≠ 0

def MvPolynomialSelCondition : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F) (selImpl : univImage q D → β),
    (∀ b, (e b).IsHomogeneous D) → ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D →
      C (Matrix.of fun μ ν : univImage q D => (e (selImpl μ)).coeff ν).det * g =
        ∑ μ, C (Matrix.vecMul (fun ν : univImage q D => g.coeff ν)
          (Matrix.of fun μ ν : univImage q D => (e (selImpl μ)).coeff ν).adjugate μ) * e (selImpl μ)

def NumberFieldMatrixCondition_57 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S κ : Type) [Fintype S] [DecidableEq S] [Fintype κ] (M : Matrix S S F)
    (c : κ → F), (∀ i j, M i j = 0 ∨ ∃ k, M i j = c k) → M.det ≠ 0 →
    logHeight (fun p : S × S => M.adjugate p.1 p.2) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) * logHeight c + 2 * finrank ℚ F * (Fintype.card S : ℝ) ^ 2

def UnivGcdCondition_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q D : ℕ) (x : Fin q → F),
    logHeight (fun μ : univImage q D => eval x (monomial μ.1 (1 : F))) ≤ D * logHeight x

def ArithmeticCondition_549 : Prop :=
  InfiniteMvPolynomialCondition → UnivImageDegreeCondition → CharZeroMvPolynomialCondition_49 → MvPolynomialIsHomogeneousCondition_73 → MvPolynomialSelCondition → NumberFieldMatrixCondition_57 → UnivGcdCondition_11 →
    NumberFieldMvPolynomialCondition_94

end Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData
