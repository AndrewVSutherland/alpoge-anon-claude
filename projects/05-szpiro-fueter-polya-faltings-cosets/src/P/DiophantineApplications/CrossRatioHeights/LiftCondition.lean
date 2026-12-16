module
public import P.DiophantineApplications.CrossRatioHeights.EncardCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open MvPolynomial

variable {F : Type} [Field F]

private theorem aevalEqAlgebraMap_69 (x : Fin 2 → F) (p : MvPolynomial (Fin 2) F) :
    aeval (algebraMap F (AlgebraicClosure F) ∘ x) p = algebraMap F (AlgebraicClosure F) (eval x p) := by
  rw [aeval_algebraMap_apply, ← coe_aeval_eq_eval]
  rfl

private theorem MvPolynomialIsHomogeneousAlgebraic_2.xEqZero_60 {δ : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (x : Fin 2 → F)
    (hx : f.lift x = 0) : x = 0 := by
  have hzeroImpl := f.coprime (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [aevalEqAlgebraMap_69]
    have he : f.lift x e = 0 := by rw [hx]; rfl
    simp only [MvPolynomialIsHomogeneousAlgebraic_2.lift] at he
    rw [he, map_zero]
  funext e
  have he := congrFun hzeroImpl e
  simpa using he

theorem liftCondition_99 : LiftCondition_113 := fun _ _ _ f x hx hlift => hx (f.xEqZero_60 x hlift)

end Arithmetic.PreperiodicPoints
