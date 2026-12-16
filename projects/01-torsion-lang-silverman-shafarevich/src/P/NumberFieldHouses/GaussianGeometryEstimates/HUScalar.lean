import P.NumberFieldHouses.GaussianGeometryEstimates.ArithmeticAllDegreesFormCondition

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSubCondition_14
variable {T : ClosedSubmoduleSystem}

theorem relBound_14 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.relBound_2 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf, add_comm]
  exact add_le_add (T.relBound_7 X Y Y') le_rfl

theorem relBound_35 {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (cNePow : T.rel B W + T.rel (S ⊓ S') W = T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.relIdentity_5 (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.relIdentity, T.relIdentity, ← sup_sup_distrib_right, T.relIdentity,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.relIdentity, ← cNePow, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.relBound_3 le W)
  have triImpl := T.relBound_2 B (S ⊔ S') W
  rw [key, add_comm] at triImpl
  exact (ENNReal.add_le_add_iff_right fin).1 triImpl

end PrimesSubCondition_14

open PrimesSubCondition_14 in
theorem hUScalar (hb : PrimesSubCondition_11) (h : SubSummableCondition) : PrimesSubCondition_14 := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.hADistinct ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * FiniteMassSubmoduleSystem.rank S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (FiniteMassSubmoduleSystem.valueNonneg_5 S)
  have cNePow : (A.B.pl ℓ).T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ U ⊓ A.B.grpOver ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, FiniteMassSubmoduleSystem.rank_sup_add_rank_inf]
  have hSubRel : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.grpOver ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top) ((A.B.pl ℓ).T.relBound _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.relBound_2 (A.B.grpOver ℓ V)
      ((A.B.grpOver ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.grpOver ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (relBound_14 _ _ _) (relBound_35 ((A.B.grpOver ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) cNePow)))
  rw [← hb A ℓ U U'] at bound
  unfold NumberFieldPrimesPlaceDegData.relToReal_2 NumberFieldPrimesPlaceDegData.relGrpOver_2
  rw [← ENNReal.toReal_add (hSubRel _ _) (hSubRel _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hSubRel _ _, hSubRel _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hSubRel _ _, hSubRel _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
