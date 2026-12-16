import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerCondition
import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

noncomputable section
namespace Arithmetic.V.SharpForm
open AlgebraicGeometry Arithmetic.CompleteVarieties Arithmetic.V.SchemeSetting

namespace NumberFieldPointCondition_3
variable {k : Type} [Field k] {V : Variety k} {F : Type} [Field F] [Algebra k F]

def localRingInProof_4 (P : V.Point F) : localRingImpl P.pt →+* F :=
  P.eval.comp (RingEquiv.ofLeftInverse
    (Function.leftInverse_invFun (injectiveAlgebraMap_3 P.pt))).symm.toRingHom

theorem localRingEqEval (P : V.Point F) (a : V.X.presheaf.stalk P.pt)
    (h : algebraMap _ V.K a ∈ localRingImpl P.pt) : localRingInProof_4 P ⟨_, h⟩ = P.eval a := by
  change P.eval (Function.invFun _ (algebraMap _ V.K a)) = P.eval a
  rw [Function.leftInverse_invFun (injectiveAlgebraMap_3 P.pt) a]

def arithmeticPoint_3 (P : V.Point F) : Arithmetic.V.PointImpl V.K F := ⟨localRingImpl P.pt, localRingInProof_4 P⟩

theorem arithmeticPointEqValue (P : V.Point F) : (arithmeticPoint_3 P).val = P.value := by
  funext y
  rw [Arithmetic.V.PointImpl.val]
  split_ifs with hy
  · obtain ⟨a, rfl⟩ := hy
    rw [Variety.Point.valueEqEval]
    exact localRingEqEval P a _
  · exact (Function.extend_apply' (g := P.eval) (e' := (0 : V.K → F)) _ hy).symm

theorem arithmeticPoint_4 (P : V.Point F) : EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData (arithmeticPoint_3 P) := by
  intro f _ hf
  rw [arithmeticPointEqValue] at hf
  exact (P.valueIff.1 hf).2.2

theorem subfieldEqTop_3 (x : V.X) : Subfield.closure (localRingImpl x : Set V.K) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := V.X.presheaf.stalk x) f
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨b, rfl⟩)

end NumberFieldPointCondition_3

theorem arithmeticPointIff : NumberFieldPointCondition_3 := by
  intro k _ _ V F _ _ P
  exact ⟨NumberFieldPointCondition_3.arithmeticPoint_3 P, NumberFieldPointCondition_3.arithmeticPointEqValue P, fun _ => Iff.rfl,
    NumberFieldPointCondition_3.arithmeticPoint_4 P, NumberFieldPointCondition_3.subfieldEqTop_3 P.pt⟩

end Arithmetic.V.SharpForm
