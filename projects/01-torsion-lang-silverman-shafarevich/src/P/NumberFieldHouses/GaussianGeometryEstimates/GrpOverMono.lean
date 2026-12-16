import P.NumberFieldHouses.GaussianGeometryEstimates.ArithmeticAllDegreesFormCondition

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework

namespace PrimesSubCondition_15

theorem relIdentity_58 {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X) (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.relIdentity X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W), T.relIdentity Y W,
    sup_comm X W, T.relIdentity_9 (le_sup_right : W ≤ Y ⊔ W) X]

end PrimesSubCondition_15

theorem grpOverMono : PrimesSubCondition_15 := by
  intro A ℓ a U U' ha
  have hY : A.B.grpOver ℓ (U ⊓ U') ≤ A.B.grpOver ℓ U := (A.B.grpOver ℓ).mono inf_le_left
  have hY' : A.B.grpOver ℓ (U ⊓ U') ≤ A.B.grpOver ℓ U' := (A.B.grpOver ℓ).mono inf_le_right
  have split := PrimesSubCondition_15.relIdentity_58 hY (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natDegreeNeEval_2 ℓ).T.o)
  rw [A.B.hADistinct ℓ a U ha, A.B.hADistinct ℓ a _ ha] at split
  have finite : (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U)
      (A.B.grpOver ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natDegreeNeEval_2 ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _))] at real
  calc A.B.relToReal_2 ℓ a U U'
      ≤ ((A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U)
          (A.B.grpOver ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natDegreeNeEval_2 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.natDegreeNeEval_2 ℓ).T.relBound _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * RealValuedLattice.rel U U' := by
        rw [RealValuedLattice.rel, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, mul_sub]
        linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
