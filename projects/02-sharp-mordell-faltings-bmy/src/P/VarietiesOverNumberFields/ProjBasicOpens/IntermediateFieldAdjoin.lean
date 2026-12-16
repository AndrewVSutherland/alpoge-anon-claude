module
public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma sEqTop {F : Type} [Field F] [NumberField F] (x : F)
    (S : Subfield (IntermediateField.adjoin ℚ {x}))
    (hS : (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
      IntermediateField.adjoin ℚ {x}) ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨y, hy⟩ -
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hS
  | algebraMap c =>
    change algebraMap ℚ (IntermediateField.adjoin ℚ {x}) c ∈ S
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S c
  | add z w _ _ hz hw => exact S.add_mem hz hw
  | inv z _ hz => exact S.inv_mem hz
  | mul z w _ _ hz hw => exact S.mul_mem hz hw

theorem intermediateFieldAdjoin_17 : ArithmeticSchemeSettingCondition_9 := by
  intro aevalEqEvalEval F _ _ x
  obtain ⟨e, he⟩ := aevalEqEvalEval 0
  let ξ : IntermediateField.adjoin ℚ {x} :=
    ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  let φ : Γ(schemeInProof_2, opensInProof_2 0) →+* IntermediateField.adjoin ℚ {x} :=
    (Polynomial.aeval ξ).toRingHom.comp e.toRingHom
  have hU : IsAffineOpen (opensInProof_2 0) :=
    Proj.isAffineOpen_basicOpen _ _ (mvPolynomialMembership_5 0) one_pos
  let f : Spec (CommRingCat.of (IntermediateField.adjoin ℚ {x})) ⟶ schemeInProof_2 :=
    Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  let pt := f (IsLocalRing.closedPoint (CommRingCat.of (IntermediateField.adjoin ℚ {x})))
  let ψ : schemeInProof_2.residueField pt ⟶ _ :=
    schemeInProof_2.descResidueField (Scheme.stalkClosedPointTo f)
  have hptImpl : pt ∈ opensInProof_2 0 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  have h1 : schemeInProof_2.presheaf.germ (opensInProof_2 0) pt hptImpl ≫
      schemeInProof_2.residue pt ≫ ψ = CommRingCat.ofHom φ := by
    rw [Scheme.residue_descResidueField]
    change schemeInProof_2.presheaf.germ (opensInProof_2 0) pt hptImpl ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) = _
    rw [Scheme.stalkClosedPointTo_comp]
    erw [Scheme.Hom.germ_stalkMap_assoc]
    rw [IsAffineOpen.fromSpec_app_self, Category.assoc]
    erw [TopCat.Presheaf.germ_res_assoc, Scheme.germ_stalkClosedPointTo_Spec]
    rw [Iso.inv_hom_id_assoc]
  have key : ∀ σ, ψ.hom ((schemeInProof_2.residue pt).hom
      (schemeInProof_2.presheaf.germ (opensInProof_2 0) pt hptImpl σ)) = φ σ := fun σ =>
    congrArg (fun g => CommRingCat.Hom.hom g σ) h1
  have hgen : φ (e.symm Polynomial.X) = ξ := by
    change Polynomial.aeval ξ (e (e.symm Polynomial.X)) = ξ
    rw [e.apply_symm_apply, Polynomial.aeval_X]
  have hsurj : Function.Surjective ψ.hom := by
    intro y
    have hS := sEqTop x ψ.hom.fieldRange
      ⟨_, (key (e.symm Polynomial.X)).trans hgen⟩
    exact (hS ▸ Subfield.mem_top y : y ∈ ψ.hom.fieldRange)
  refine ⟨⟨pt, RingEquiv.ofBijective ψ.hom ⟨ψ.hom.injective, hsurj⟩, fun c => ?_⟩,
    schemeInProof_2.presheaf.germ (opensInProof_2 0) pt hptImpl (e.symm Polynomial.X), ?_, ?_⟩
  · exact congrArg (fun g : ℚ →+* IntermediateField.adjoin ℚ {x} => g c)
      (Subsingleton.elim (ψ.hom.comp ((schemeInProof_2.residue pt).hom.comp
        ((schemeInProof_2.presheaf.germ ⊤ pt trivial).hom.comp toBaseDim.const)))
        (algebraMap ℚ _))
  · refine (he pt hptImpl).trans ?_
    change functionFieldInProof_5 (0 + 1) / functionFieldInProof_5 0 = functionFieldInProof_5 1
    simp [functionFieldInProof_5]
  · exact (key _).trans hgen

end Arithmetic.V.SchemeSetting
