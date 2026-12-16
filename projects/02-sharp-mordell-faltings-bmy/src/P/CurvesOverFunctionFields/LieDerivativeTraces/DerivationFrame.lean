import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

@[simp] theorem valuationIdentityEqMul (f h : F) : valuationIdentity_11 X f h = f * X.D h := rfl

theorem valuationIdentity_68 {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) (f : F) :
    RedAlgebraMapMapAlgebraMapOnFunData d (a + valuationIdentity_11 X f) := fun c => by simp [ha c]

theorem liftIdentity_8 {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) (u : k) :
    RedAlgebraMapMapAlgebraMapOnFunData (u • d) (algebraMap k F u • a) := fun c => by
  rw [Derivation.smul_apply, ha c, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

theorem finsuppIdentity_20 {α : Type} (D : Finset α) (m : ℤ) (P : α) :
    (∑ x ∈ D, Finsupp.single x m) P = if P ∈ D then m else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

variable [IrreducibleSubmoduleCondition k F]

theorem coeffIff_2 (cl : CardInjectiveSupportMonomialPrimes) {n : ℤ} {E : EqnLocallyOpensToBaseData k F} {q : F} :
    q ∈ X.R n E ↔ ∀ P : PlaceImpl k F, P.oneLeFinrank (-E P - n * X.K P) q := by
  rw [Frame.R, cl.placeCondition]
  refine forall_congr' fun P => ?_
  rw [show -((n • X.K + E) P) = -E P - n * X.K P by simp; ring]

theorem algebraMapInProof_22 (cl : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl k F} {n : ℤ} {f : F} (c : k) (h : P.oneLeFinrank n f) : P.oneLeFinrank n (c • f) := by
  simpa [Algebra.smul_def] using P.algebraMapInProof_3 cl.unfoldVAdd (P.algebraMapInProof_4 cl.ratFunc c) h

theorem ValuationConditionCondition.add (cl : CardInjectiveSupportMonomialPrimes) {a a' : Derivation ℤ F F} {D : Finset (PlaceImpl k F)} {z : PlaceImpl k F → F} {N : ℕ}
    (h : ValuationConditionCondition a D z N) (h' : ValuationConditionCondition a' D z N) : ValuationConditionCondition (a + a') D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, cl.addValuationWithTop k F P _ _ _ (h.1 P hP).2 (h'.1 P hP).2⟩,
    fun P hP => cl.addValuationWithTop k F P _ _ _ (h.2 P hP) (h'.2 P hP)⟩

theorem ValuationConditionCondition.smul (cl : CardInjectiveSupportMonomialPrimes) {a : Derivation ℤ F F} {D : Finset (PlaceImpl k F)} {z : PlaceImpl k F → F} {N : ℕ}
    (h : ValuationConditionCondition a D z N) (u : k) : ValuationConditionCondition (algebraMap k F u • a) D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, by simpa [Algebra.smul_def] using algebraMapInProof_22 cl u (h.1 P hP).2⟩,
    fun P hP => by simpa [Algebra.smul_def] using algebraMapInProof_22 cl u (h.2 P hP)⟩

theorem addIffMul (co : PlaceValuationIdentityCondition_4) {P : PlaceImpl k F} {z : F} (hz : P.valuationIdentity z = 1) (i : ℤ) (w : F) :
    P.oneLeFinrank (i + X.K P) w ↔ P.oneLeFinrank i (w * X.D z) := by
  simpa using (co k F X P z hz).2.2.2.2.2.2.2.2.1 (-1) i w

theorem valuationIdentityIffFinsupp (cl : CardInjectiveSupportMonomialPrimes) (co : PlaceValuationIdentityCondition_4) {D : Finset (PlaceImpl k F)} {z : PlaceImpl k F → F} {N : ℕ}
    (hz : ∀ P ∈ D, P.valuationIdentity (z P) = 1) (w : F) :
    ValuationConditionCondition (valuationIdentity_11 X w) D z N ↔ w ∈ X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) := by
  rw [coeffIff_2 cl]
  simp only [finsuppIdentity_20, ValuationConditionCondition, valuationIdentityEqMul]
  refine ⟨fun h P => ?_, fun h => ⟨fun P hP => ⟨hz P hP, ?_⟩, fun P hP => ?_⟩⟩
  · split_ifs with hP
    · simpa using (addIffMul co (hz P hP) _ w).2 (h.1 P hP).2
    · simpa using (addIffMul co (P.evalIdentity_6 cl.ratFunc_3) _ w).2 (h.2 P hP)
  · exact (addIffMul co (hz P hP) _ w).1 (by simpa [hP] using h P)
  · exact (addIffMul co (P.evalIdentity_6 cl.ratFunc_3) _ w).1 (by simpa [hP] using h P)

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
