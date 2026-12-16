module
public import P.VarietiesOverNumberFields.RegularFunctions.PointConditionCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory Arithmetic.V.SchemeSetting

namespace PointCondition_4
variable {k : Type} [Field k] {V : SchemeToBaseSpecToBaseData k} {F : Type} [Field F] [Algebra k F]

private theorem algebraMapIdentity_128 (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial]
  rfl

private def toPointImpl (P : V.PointImpl F) : (toBaseDim_2 V).Point F where
  pt := P.pt
  eval := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  isLocalHom := ⟨fun a ha => by
    have h : IsLocalRing.residue (V.X.presheaf.stalk P.pt) a ≠ 0 := fun h₀ => by
      have h₁ : (V.X.residue P.pt).hom a = 0 := h₀
      exact ha.ne_zero (show P.iso ((V.X.residue P.pt).hom a) = 0 by rw [h₁, map_zero])
    exact (IsLocalRing.residue_ne_zero_iff_isUnit a).1 h⟩
  eval_const c a h := by
    obtain rfl : a = V.X.presheaf.germ ⊤ P.pt trivial (V.const c) :=
      injectiveAlgebraMap_3 (X := V.X) P.pt (h.trans (algebraMapIdentity_128 P.pt c).symm)
    exact P.toBaseInProof c

private theorem presheafStalk_8 (P : V.PointImpl F) {ι E : Type} [AddCommGroup E] [Module V.K E]
    {e : E} {f : ι → V.K} (he : e ≠ 0)
    (hf : ∀ i, f i = 0 ∨ Variety.IsUnitAt (V := toBaseDim_2 V) P.pt (f i)) {w : E}
    {a : ι → V.X.presheaf.stalk P.pt} (hw : w ≠ 0)
    (hfaImpl : ∀ i, f i • e = algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) • w)
    (ha : ∃ i, IsUnit (a i)) :
    ∃ v : V.K, Variety.IsUnitAt (V := toBaseDim_2 V) P.pt v ∧
      ∀ i, algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) = f i * v := by
  obtain ⟨i₀, hi₀⟩ := ha
  have hα : Variety.IsUnitAt (V := toBaseDim_2 V) P.pt
      (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀)) :=
    (Variety.algebraMapIffIsUnit (V := toBaseDim_2 V) (x := P.pt)).2 hi₀
  set u := (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀))⁻¹ * f i₀ with starProjectionInProof
  have hwu : w = u • e := by
    rw [starProjectionInProof, mul_smul, hfaImpl i₀, smul_smul, inv_mul_cancel₀ hα.1, one_smul]
  have hu : u ≠ 0 := fun h => hw (by rw [hwu, h, zero_smul])
  have hf₀ : f i₀ ≠ 0 := fun h => hu (by rw [starProjectionInProof, h, mul_zero])
  have hunit : Variety.IsUnitAt (V := toBaseDim_2 V) P.pt (f i₀) := (hf i₀).resolve_left hf₀
  refine ⟨u⁻¹, ?_, fun i => ?_⟩
  · rw [starProjectionInProof, mul_inv, inv_inv]
    exact hα.mul hunit.fderivIdentity
  · have h : f i • e = (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) * u) • e := by
      rw [hfaImpl i, hwu, smul_smul]
    rw [smul_left_injective V.K he h, mul_inv_cancel_right₀ hu]

end PointCondition_4

open PointCondition_4 in
theorem pointCondition : PointCondition_4 := by
  intro k _ V F _ _ P
  refine ⟨toPointImpl P, rfl, ?_⟩
  intro ι E _ _ e f z he hf ⟨w, a, hw, hfaImpl, ha, hz⟩
  obtain ⟨v, hvImpl, hav⟩ := presheafStalk_8 P he hf hw hfaImpl ha
  refine ⟨(toPointImpl P).value v, ((toPointImpl P).valueIff).2 hvImpl, funext fun i => ?_⟩
  have hreg : RegAt P.pt (f i) :=
    (hf i).elim (fun h => h ▸ ⟨0, map_zero _⟩) (fun h => h.2.1)
  have hvalImpl : (toPointImpl P).value (f i * v) = (toPointImpl P).eval (a i) := by
    rw [← hav i]
    exact (toPointImpl P).valueEqEval (a i)
  calc z i = (toPointImpl P).eval (a i) := hz i
    _ = (toPointImpl P).value (f i * v) := hvalImpl.symm
    _ = (toPointImpl P).value (f i) * (toPointImpl P).value v := Variety.Point.mulDistinct _ hreg hvImpl.2.1
    _ = ((toPointImpl P).value v • ((toPointImpl P).value ∘ f)) i := mul_comm _ _

end Arithmetic.CompleteVarieties
