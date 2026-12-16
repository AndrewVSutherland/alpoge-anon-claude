import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.FinrankBound

namespace AlgebraicNumberSetting

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def PadicAlgClCondition (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def OverSpecGrpGaloisData.PadicAlgClCondition_2 (A : OverSpecGrpGaloisData F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) : Prop :=
  ∀ ψ ∈ submoduleMatrix_2 (Set.range i), PadicAlgClCondition e 1 ψ → ∀ P : A.MvPolynomialAevalCondition i, P ^ N = 1 → MatrixAlgCondition ψ P P

end

def NumberFieldPrimeCondition_15 : Prop :=
  ∀ (M : snocLast) [NumberField M] (A : OverSpecGrpGaloisData M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : AlgebraicNumbers →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p → A.PadicAlgClCondition_2 (algebraMap M AlgebraicNumbers) e N

end AlgebraicNumberSetting
