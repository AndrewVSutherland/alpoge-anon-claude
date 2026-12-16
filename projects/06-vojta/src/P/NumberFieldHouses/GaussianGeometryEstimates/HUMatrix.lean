import P.NumberFieldHouses.GaussianGeometryEstimates.ArithmeticAllDegreesFormCondition

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework Arithmetic.AllDegreesForm

namespace PrimesSubCondition_18

private theorem relIdentity_58 {T : ClosedSubmoduleSystem} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.relIdentity B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _), T.relIdentity, sup_comm B,
    T.relIdentity_9 le_sup_right]

private theorem eNNRealLeRel_3 {T : ClosedSubmoduleSystem} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := relIdentity_58 le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.rel_eq_zero_of_le le_sup_left
  simpa only [zero, add_zero] using AddNeTopToRealLeAddTheory.relBound_23 B S S' (S' ⊔ W)

end PrimesSubCondition_18

open PrimesSubCondition_18 in
theorem hUMatrix (h : SubSummableCondition) : PrimesSubCondition_18 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.grpOver ℓ U' ≤ A.B.grpOver ℓ (U ⊔ U') := (A.B.grpOver ℓ).monotone le_sup_right
  have hGrpOverIdentity_13 : A.B.grpOver ℓ U ≤ A.B.grpOver ℓ (U ⊔ U') := (A.B.grpOver ℓ).monotone le_sup_left
  have key := eNNRealLeRel_3 (S := A.B.grpOver ℓ U) le hc (FiniteMassSubmoduleSystem.valueNonneg_5 U') (A.B.hADistinct ℓ a (U ⊔ U') ha)
    (A.B.hADistinct ℓ a U' ha)
  have hRelNeHU : T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.grpOver ℓ U ⊔ A.B.grpOver ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have hRelDistinct : T.rel (A.B.grpOver ℓ U) (A.B.grpOver ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.relBound_3 hGrpOverIdentity_13 _).trans (T.relBound _ le_sup_right))
    exact (A.B.hADistinct ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨hRelDistinct, hRelNeHU⟩),
    ENNReal.toReal_add hRelDistinct hRelNeHU] at key
  rw [RealValuedLattice.relEqSub_2, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]
  exact key

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
