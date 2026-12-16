import P.NumberFieldHouses.EffectiveCurveHeights.DefsLam

noncomputable section
namespace ExplicitBounds.CurveHeights
open Arithmetic Arithmetic.D
open NumberField Polynomial

def NumberFieldSquarefreeCondition_2 (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
      (m = a * N ∨ m + 1 = a * N) →
    ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl a N G α β lam ∧
        supportCoeff_3 G + AbcStatement.ht α + AbcStatement.ht β + hP lam ≤ cS N m * (1 + hU f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def NumberFieldMvPolynomialCondition_58 (countableMvPolynomial : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F, Smooth N G →
    ∃ (G' : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl 1 N G' α β lam ∧
      supportCoeff_3 G' + AbcStatement.ht α + AbcStatement.ht β + hP lam ≤ countableMvPolynomial N * (1 + hP G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        AbcStatement.ht (P j / P i) ≤ countableMvPolynomial N * (1 + hP G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcStatement.ht (P j / P i) ≤
            countableMvPolynomial N * (1 + hP G + AbcStatement.ht t)

end ExplicitBounds.CurveHeights
