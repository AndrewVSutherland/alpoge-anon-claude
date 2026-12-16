import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace boundOneLeAbs

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K)

abbrev specInProof : Spec (.of ↥(existsCharZeroIsAlgClosed_2 R φ ⊔ existsCharZeroIsAlgClosed_2 R φ⁻¹)) ⟶ Spec (.of (existsCharZeroIsAlgClosed_2 R φ)) :=
  spec (Subalgebra.inclusion (le_sup_left (a := existsCharZeroIsAlgClosed_2 R φ) (b := existsCharZeroIsAlgClosed_2 R φ⁻¹))).toRingHom

abbrev specInProof_3 : Spec (.of ↥(existsCharZeroIsAlgClosed_2 R φ ⊔ existsCharZeroIsAlgClosed_2 R φ⁻¹)) ⟶ Spec (.of (existsCharZeroIsAlgClosed_2 R φ⁻¹)) :=
  spec (Subalgebra.inclusion (le_sup_right (a := existsCharZeroIsAlgClosed_2 R φ) (b := existsCharZeroIsAlgClosed_2 R φ⁻¹))).toRingHom

theorem specSubalgebra_5 (A B : Subalgebra R K) :
    spec (Subalgebra.inclusion (le_sup_left (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R A) =
    spec (Subalgebra.inclusion (le_sup_right (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R B) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl


theorem specIdentity_5 : specInProof R φ ≫ spec (algebraMap R (existsCharZeroIsAlgClosed_2 R φ)) =
    specInProof_3 R φ ≫ spec (algebraMap R (existsCharZeroIsAlgClosed_2 R φ⁻¹)) :=
  specSubalgebra_5 R _ _

theorem fieldEquivMatrixCondition [IsOpenImmersion (specInProof R φ)] [IsOpenImmersion (specInProof_3 R φ)] : Nonempty (ArithmeticOrderCarrier R φ) := by
  have ha : IsOpenImmersion (pushout.inl (specInProof R φ) (specInProof_3 R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (specInProof R φ) (specInProof_3 R φ)) WalkingSpan.left))
  have hb : IsOpenImmersion (pushout.inr (specInProof R φ) (specInProof_3 R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (specInProof R φ) (specInProof_3 R φ)) WalkingSpan.right))
  refine ⟨{
    X := pushout (specInProof R φ) (specInProof_3 R φ)
    t := pushout.desc (spec (algebraMap R (existsCharZeroIsAlgClosed_2 R φ))) (spec (algebraMap R (existsCharZeroIsAlgClosed_2 R φ⁻¹)))
      (specIdentity_5 R φ)
    a := pushout.inl (specInProof R φ) (specInProof_3 R φ)
    b := pushout.inr (specInProof R φ) (specInProof_3 R φ)
    isOpenImmersion := ha
    isOpenImmersion_2 := hb
    cover := ?_
    wittVectorSingleLe := pushout.inl_desc _ _ _
    hSpecIdentity := pushout.inr_desc _ _ _
    meet := ?_ }⟩
  · change Set.range (colimit.ι (span (specInProof R φ) (specInProof_3 R φ)) WalkingSpan.left) ∪
      Set.range (colimit.ι (span (specInProof R φ) (specInProof_3 R φ)) WalkingSpan.right) = Set.univ
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, xiImpl, rfl⟩ :=
      Scheme.IsLocallyDirected.ι_jointly_surjective (span (specInProof R φ) (specInProof_3 R φ)) x
    rcases i with _ | _ | _
    · refine Or.inl ⟨specInProof R φ xiImpl, ?_⟩
      rw [← Scheme.Hom.comp_apply]
      exact congrArg (fun h ↦ h xiImpl) (colimit.w (span (specInProof R φ) (specInProof_3 R φ))
        (WidePushoutShape.Hom.init WalkingPair.left))
    · exact Or.inl ⟨xiImpl, rfl⟩
    · exact Or.inr ⟨xiImpl, rfl⟩
  · refine IsOpenImmersion.isPullback (specInProof R φ) (specInProof_3 R φ) _ _ pushout.condition.symm ?_
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage,
      Scheme.Hom.mem_opensRange, Scheme.Hom.mem_opensRange]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, singleMembership, fj, z, rfl, rfl⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (span (specInProof R φ) (specInProof_3 R φ)) (i := WalkingSpan.left) (j := WalkingSpan.right)).mp hy
      rcases k with _ | _ | _
      · change WidePushoutShape.Hom _ _ at singleMembership fj
        cases singleMembership; cases fj; exact ⟨z, rfl⟩
      · change WidePushoutShape.Hom _ _ at fj
        cases fj
      · change WidePushoutShape.Hom _ _ at singleMembership
        cases singleMembership
    · rintro ⟨y, rfl⟩
      refine ⟨specInProof R φ y, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pushout.condition]

end boundOneLeAbs

theorem boundOneLeAbs : ArithmeticCondition_37 := by
  intro lamInProof_101 R K _ _ _ φ hφ
  obtain ⟨-, h1, h2⟩ := lamInProof_101 R K φ hφ
  open Arithmetic.SmoothCurve.boundOneLeAbs in exact fieldEquivMatrixCondition R φ

end Arithmetic.SmoothCurve
