module
public import P.DiophantineApplications.AbcStatementSettings.InsertAeval

@[expose] public section

namespace Arithmetic.V.BoundedDegreeImpl

open AbcStatement MvPolynomial

def PairSubalgebraCondition_2 : Prop :=
  ∀ (P : Pair) (A : Subalgebra ℚ P.K), A.FG →
    ∃ g : MvPolynomial (Fin (P.M + 1)) ℚ, aeval P.x g ≠ 0 ∧ A ≤ P.localizationAwayMap g

def PairMvPolynomialCondition_6 : Prop :=
  ∀ (P : Pair) (g h : MvPolynomial (Fin (P.M + 1)) ℚ), aeval P.x (g * h) ≠ 0 → P.localizationAwayMap g ≤ P.localizationAwayMap (g * h)

def PairMvPolynomialCondition_5 : Prop :=
  ∀ (P : Pair) (g : MvPolynomial (Fin (P.M + 1)) ℚ) (F : Type) [Field F] [CharZero F] (φ ψ : P.localizationAwayMap g →ₐ[ℚ] F),
    (∀ i, φ ⟨P.x i, P.subsetAdjoinMemInsertOfMemMem g i⟩ = ψ ⟨P.x i, P.subsetAdjoinMemInsertOfMemMem g i⟩) → φ = ψ

def PairErrCondition_3 : Prop :=
  ∀ (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) (U V : P.SubalgebraPairData f), U.A ≤ V.A →
    ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.NumberFieldFinrankCondition_43 m k U d ε err → P.NumberFieldFinrankCondition_43 m k V d ε err

def PairAlgebraicIndependentCondition_7 : Prop :=
  ∀ (P : Pair) (r : Fin P.n → P.K), AlgebraicIndependent ℚ r →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range r)) P.K

def PairIsAlgebraicCondition_2 : Prop :=
  ∀ (P : Pair) {N : ℕ} (f : Fin (N + 1) → P.K), f 0 ≠ 0 →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i : Fin N => f i.succ / f 0)) P.K →
    ∃ (g : MvPolynomial (Fin (P.M + 1)) ℚ) (D : ℕ) (a : Fin (P.M + 1) → Fin (D + 1) → MvPolynomial (Fin N) ℚ),
      aeval P.x g ≠ 0 ∧ (∀ i, f i ∈ P.localizationAwayMap g) ∧ (f 0)⁻¹ ∈ P.localizationAwayMap g ∧
      (∀ i e, (a i e).totalDegree ≤ D) ∧
      (∀ i, (aeval (fun j : Fin N => f j.succ / f 0) (a i (Fin.last D)))⁻¹ ∈ P.localizationAwayMap g) ∧
      (∀ i, aeval (fun j : Fin N => f j.succ / f 0) (a i (Fin.last D)) ≠ 0) ∧
      ∀ i, ∑ e : Fin (D + 1), aeval (fun j : Fin N => f j.succ / f 0) (a i e) * P.x i ^ (e : ℕ) = 0

end Arithmetic.V.BoundedDegreeImpl
