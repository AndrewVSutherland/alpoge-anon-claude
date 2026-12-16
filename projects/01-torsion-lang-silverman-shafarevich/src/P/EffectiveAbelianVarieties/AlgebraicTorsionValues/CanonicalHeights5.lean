import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.ToIntSubmoduleSym
set_option autoImplicit false

open CanonicalHeights AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero in
theorem CanonicalHeights.P.canonicalHeights_26 (canonicalHeights_35 : CanonicalHeights.MatrixCondition_26) (canonicalHeights_18 : CanonicalHeights.SubringMonomialCondition) (sub : CanonicalHeights.GeneralTypeIsAlgebraicCondition) : CanonicalHeights.AddSubgroupSubmoduleCondition_4 := by
  intro g I G _ _ e Λ u H ϑ x f W ρ I' _ H' z Γ b s d st singleMembership q
  have mvPolynomialBound_2 : EvenAevalIdentityValuationData e Λ u H x := ⟨ϑ, f.aevalMemSubmodule_2, f.ne, f.val⟩
  obtain ⟨sumSubtypeAddSumSubtype, t, n, -⟩ := s.ex
  exact ImNsmulToLinAlgEquivSelfTheory.rangeEqIdeal (R := fun K a => ∃ (J : Type) (_ : Fintype J) (y : G → J → Q), EvenAevalIdentityValuationData e Λ u K y ∧ a = subringMonomial (ht ∘ y)) f.base f.aevalMemSubmodule_2.wIdentity_2 t.wIdentity_2
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => v.trans (((canonicalHeights_35.2 g G e Λ u f.base J J' _ _ y y' p p').2.1 rfl).trans v'.symm))
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => ⟨_, inferInstance, _, (canonicalHeights_35.2 g G e Λ u f.base J J' _ _ y y' p p').1,
      (congrArg₂ _ v v').trans (funext fun a => ((canonicalHeights_35.2 g G e Λ u f.base J J' _ _ y y' p p').2.2 a).symm)⟩)
    ⟨I, inferInstance, x, mvPolynomialBound_2, rfl⟩ ⟨I', inferInstance, z, s, rfl⟩ (canonicalHeights_18 g G e Λ u f.base I H x mvPolynomialBound_2).1.2
    (fun N m => (canonicalHeights_35.1 g I G e Λ u H ϑ x f g I G e Λ u H ϑ x f rfl N m).imp fun k w => ⟨w.1, I, inferInstance, x ∘ k, w.2, ImNsmulToLinAlgEquivSelfTheory.subringMonomialIdentity _ k⟩)
    (ImNsmulToLinAlgEquivSelfTheory.subringMatrix_4 b.weierstrassPIdentity b.form fun _ a _ c => ImNsmulToLinAlgEquivSelfTheory.int t (n 0) a c) st singleMembership q
    fun U m m0 r w => sub g G e Λ u f.base I H ϑ x U m f.aevalMemSubmodule_2 f.ne f.val f.inj m0 r fun c k p v => d c k p fun a o => v a (w a o)
