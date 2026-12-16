import P.CurvesOverFunctionFields.LieDerivativeTraces.DerivationFrame

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F) {P : PlaceImpl k F} {z : F}

noncomputable def toFunProdGt_2 (co : PlaceValuationIdentityCondition_4) (hz : P.valuationIdentity z = 1) (n i : ℤ) : F →ₗ[k] k where
  toFun := prodGt X n z P i
  map_add' f g := by simp only [prodGt, add_div, (co k F X P z hz).1]
  map_smul' c f := by simp only [prodGt, smul_div_assoc, (co k F X P z hz).2.1, RingHom.id_apply, smul_eq_mul]

theorem prodGtIdentity (co : PlaceValuationIdentityCondition_4) (hz : P.valuationIdentity z = 1) (n i : ℤ) (q : F) : toFunProdGt_2 X co hz n i q = prodGt X n z P i q := rfl

theorem mulIffProdGt (co : PlaceValuationIdentityCondition_4) (hz : P.valuationIdentity z = 1) (n i : ℤ) (q : F) :
    P.oneLeFinrank (i - n * X.K P) q ↔ ∀ l < i, prodGt X n z P l q = 0 :=
  ((co k F X P z hz).2.2.2.2.2.2.2.2.1 n i q).trans ((co k F X P z hz).2.2.2.2.1 _ _)

theorem addLeAddRightLe (cl : CardInjectiveSupportMonomialPrimes) (n : ℤ) {E E' : EqnLocallyOpensToBaseData k F} (h : E ≤ E') : X.R n E ≤ X.R n E' :=
  withZeroExpLeExpLe cl.placeCondition (add_le_add_right h _)

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
