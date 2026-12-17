import P.FaltingsHeightBounds.SemiabelianReduction.Spec

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace isFunctionFieldField

open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

def addMonoidAlgebra_4 (k K : Type) [Field k] [Field K] [Algebra k K] (r : ℕ) :
    AddMonoidAlgebra K (Fin r → ℤ) ≃ₐc[K] K ⊗[k] AddMonoidAlgebra k (Fin r → ℤ) := by
  let A := AddMonoidAlgebra k (Fin r → ℤ)
  let ψ : AddMonoidAlgebra K (Fin r → ℤ) ≃ₐ[K] K ⊗[k] A :=
    (AddMonoidAlgebra.scalarTensorEquiv k K).symm
  have hψ : ∀ m, ψ.toAlgHom (AddMonoidAlgebra.single m 1) =
      (1 : K) ⊗ₜ AddMonoidAlgebra.single m 1 :=
    fun m => AddMonoidAlgebra.scalarTensorEquiv_symm_single m 1
  refine BialgEquiv.ofAlgEquiv ψ ?_ ?_
  · apply AddMonoidAlgebra.algHom_ext
    · intro m
      rw [AlgHom.comp_apply, hψ]
      simp only [Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul]
      erw [AddMonoidAlgebra.counit_single, AddMonoidAlgebra.counit_single]
      simp
    · exact Subsingleton.elim _ _
  · apply AddMonoidAlgebra.algHom_ext
    · intro m
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hψ]
      simp only [Bialgebra.comulAlgHom_apply, TensorProduct.comul_tmul]
      erw [AddMonoidAlgebra.comul_single, AddMonoidAlgebra.comul_single]
      simp [hψ]
    · exact Subsingleton.elim _ _
def baseChangeAlgebraMap_3 (k K : Type) [Field k] [Field K] [Algebra k K] (r : ℕ) :
    baseChangeImpl (algebraMap k K) (splitTorus k r) ≅ splitTorus K r := by
  let A := AddMonoidAlgebra k (Fin r → ℤ)
  let e1 := (pullbackSymmetry _ _ ≪≫ pullbackSpecIso' k K A).asOver (Spec (.of K))
  haveI : IsMonHom e1.hom := inferInstanceAs
    (IsMonHom ((pullbackSymmetry _ _ ≪≫ pullbackSpecIso' k K A).hom.asOver (Spec (.of K))))
  let M1Impl := Mon.mkIso' e1
  let M2 := (bialgSpec (.of K)).mapIso (CommBialgCat.isoMk (addMonoidAlgebra_4 k K r)).op
  exact (Grp.fullyFaithfulForget₂Mon _).preimageIso (M1Impl ≪≫ M2)

abbrev valuationIdentity_4 (k : Type) [Field k] : AbelianVariety k where
  toOver := 𝟙_ (Over (Spec (.of k)))
  grp := inferInstance
  proper := inferInstanceAs (IsProper (𝟙 _))
  integral := by
    refine ⟨fun K _ y Z fst snd h => ?_⟩
    have h' : IsPullback fst snd (𝟙 _) y := h
    have : IsIso snd := h'.isIso_snd_of_isIso
    have : Nonempty Z := ⟨(inv snd).base (Classical.arbitrary _)⟩
    exact isIntegral_of_isOpenImmersion snd

theorem overSpec_16 (k : Type) [Field k] (r : ℕ) : IsTorus (splitTorus k r) :=
  ⟨r, ⟨baseChangeAlgebraMap_3 k (AlgebraicClosure k) r⟩⟩

theorem overSpec_13 (k : Type) [Field k] (r : ℕ) : IsSemiabelian (splitTorus k r) := by
  refine ⟨splitTorus k r, valuationIdentity_4 k, 𝟙 _, Grp.homMk (toUnit (splitTorus k r).X),
    overSpec_16 k r, ?_, ?_⟩
  · refine ⟨fun y => ?_⟩
    have : Nonempty (PrimeSpectrum (AddMonoidAlgebra k (Fin r → ℤ))) := inferInstance
    obtain ⟨x⟩ := this
    have : Subsingleton (PrimeSpectrum k) := inferInstance
    exact ⟨x, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩
  · have h : η[(valuationIdentity_4 k).toOver] = 𝟙 _ := toUnit_unique _ _
    have : IsIso η[(valuationIdentity_4 k).toOver] := by rw [h]; infer_instance
    have : IsIso (𝟙 (splitTorus k r) : splitTorus k r ⟶ splitTorus k r).hom.hom := by
      change IsIso (𝟙 _); infer_instance
    exact IsPullback.of_horiz_isIso ⟨toUnit_unique _ _⟩

theorem toOverInProof_3 (k : Type) [Field k] (B : AbelianVariety k) :
    IsSemiabelian (.mk B.toOver) := by
  refine ⟨splitTorus k 0, B, Grp.homMk (toUnit (splitTorus k 0).X ≫ η[B.toOver]), 𝟙 _,
    overSpec_16 k 0, ?_, ?_⟩
  · change AlgebraicGeometry.Surjective (𝟙 _)
    infer_instance
  · have hb : Bijective (algebraMap k (AddMonoidAlgebra k (Fin 0 → ℤ))) := by
      refine ⟨(algebraMap k _).injective, fun x => ⟨x.coeff 0, ?_⟩⟩
      ext1
      refine Finsupp.ext fun m => ?_
      obtain rfl : m = 0 := Subsingleton.elim _ _
      simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coeff_single]
    let e : k ≃+* AddMonoidAlgebra k (Fin 0 → ℤ) := RingEquiv.ofBijective _ hb
    have h1 : IsIso ((Over.forget _).map (toUnit (splitTorus k 0).X)) := by
      change IsIso (Spec.map e.toCommRingCatIso.hom)
      infer_instance
    have : IsIso (toUnit (splitTorus k 0).X) := isIso_of_reflects_iso _ (Over.forget _)
    have : IsIso (𝟙 (Grp.mk B.toOver) : Grp.mk B.toOver ⟶ Grp.mk B.toOver).hom.hom := by
      change IsIso (𝟙 _); infer_instance
    exact IsPullback.of_vert_isIso ⟨by simp⟩

end isFunctionFieldField

theorem isFunctionFieldField : SplitToriAbelianSemiabelian := by
  intro k _
  exact ⟨isFunctionFieldField.overSpec_13 k, isFunctionFieldField.toOverInProof_3 k⟩

end Arithmetic.AbelianHeights.Semiabelian
