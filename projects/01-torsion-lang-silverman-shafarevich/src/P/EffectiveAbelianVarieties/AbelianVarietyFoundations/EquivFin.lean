import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.Ext
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.IntermediateFieldAlgebraicClosure
import P.EffectiveAbelianVarieties.CoordinateChartHeights.ValuationCondition2
import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldCondition
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Additive in
open Arithmetic.AbelianHeights.AbelianVariety (sectionValue) in
theorem CanonicalHeights.P.equivFinInProof_2 (top : Arithmetic.AbelianHeights.MatrixSiegelCondition_4) (mem : Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies) : CanonicalHeights.GroundNumberFieldCondition_28 := by
  intro K _ A
  refine ⟨?_, (mem K A).2.imp fun _ h => h.1⟩
  let X : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨n, hn⟩ := (ExplicitAbelianVarieties.grpProper_2 K X).1
  obtain ⟨H, R, -, -, h⟩ := ExplicitAbelianVarieties.bGt_8 (.inr top) (Module.finrank ℚ K + GaloisIsCommMonObjOfIsProperOfTheory.dim X)
  obtain ⟨m, -, d, -, c, -⟩ := h (n + (Module.finrank ℚ K + (NumberField.discr K).natAbs)) K X (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    ⟨(Nat.le_add_right _ _).trans (Nat.le_add_left _ _), (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)⟩ fun w E o => hn w E ((Nat.le_add_right _ _).trans_lt o)
  refine ⟨m, ⟨⟨c.domain, c.ratio, c.cover, c.matrixIdentityEqOne, c.inf_eq, fun R _ e P i j k a b => c.ratio_mul R (toMul P).left i j k a b, fun R _ e P Q j a b o => ?_⟩⟩⟩
  refine Additive.toMul.injective (Over.OverMorphism.ext (canonicalHeightsCommRingCat.ext (c.affine j) a b fun s => ?_))
  obtain ⟨p, hp⟩ := c.generate j s
  have e1 : sectionValue (toMul P).left _ s = sectionValue (toMul Q).left _ s :=
    (hp R e (toMul P) a).trans ((congrArg (p.eval₂ e ·) (_root_.funext o)).trans (hp R e (toMul Q) b).symm)
  unfold sectionValue at e1
  exact (dite_eq_left a).symm.trans (e1.trans (dite_eq_left b))
