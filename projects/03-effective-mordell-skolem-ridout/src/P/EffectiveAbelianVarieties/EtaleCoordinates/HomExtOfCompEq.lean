import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.OpensDimCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.AllData
import P.EffectiveAbelianVarieties.EtaleCoordinates.PullbackAssoc
import P.EffectiveAbelianVarieties.EtaleCoordinates.LEqZero
import P.EffectiveAbelianVarieties.ComplexUniformization.RingAutAlgebraicNumbers
import P.EffectiveAbelianVarieties.ComplexUniformization.ElimBound

namespace AllData

open AlgebraicNumberSetting CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
namespace ZXCondition

variable {K : snocLast}

theorem isReducedTensorProduct_2 (L : Type) [Field L] [Algebra K L] : IsReduced (TensorProduct K L AlgebraicNumbers) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (specMapImpl (algebraMap K AlgebraicNumbers)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := isReducedTensorProduct_2 (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L AlgebraicNumbers).hom

instance : Flat (specMapImpl (algebraMap K AlgebraicNumbers)) := inferInstance

instance : Surjective (specMapImpl (algebraMap K AlgebraicNumbers)) := inferInstance

theorem algebraicNumbersIdentity_3 {Ω : Type} [Field Ω] {e e' : AlgebraicNumbers →+* Ω}
    (h : e.comp (algebraMap K AlgebraicNumbers) = e'.comp (algebraMap K AlgebraicNumbers)) :
    ∃ g : DualCondition K, e.comp (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) = e' := by
  let _ : Algebra AlgebraicNumbers Ω := e.toAlgebra
  let φ : AlgebraicNumbers →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' AlgebraicNumbers).toRingEquiv, fun z hz => (φ.restrictNormal' AlgebraicNumbers).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes AlgebraicNumbers x⟩

variable {A B : OverSpecGrpGaloisData K} {φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B}

theorem xIdentityIdentity_7 (h : AlgSmulPointsData φ) (g : DualCondition K) : R1Impl.mapDomainEqDegree A g ≫ R1Impl.xIdentity_2 h.alg = R1Impl.xIdentity_2 h.alg :=
  R1Impl.mvPolynomialIdentity_66 ((R1Impl.xIdentityEqPullback_2 h.alg rfl).trans (R1Impl.xIdentityEqPullback h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, R1Impl.ringHomEqXIdentity_2 h.alg rfl, R1Impl.ringHomEqXIdentity, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem tagIdentity_2 (h : AlgSmulPointsData φ) {Ω : Type} [Field Ω] {a b : Spec (.of Ω) ⟶ R1Impl.grpOver A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) : a ≫ R1Impl.xIdentity_2 h.alg = b ≫ R1Impl.xIdentity_2 h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change specMapImpl e₁ = _ at h₁
  change specMapImpl e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := algebraicNumbersIdentity_3 (K := K) (e := e₁) (e' := e₂) (by
    have : specMapImpl (e₁.comp (algebraMap K AlgebraicNumbers)) = specMapImpl (e₂.comp (algebraMap K AlgebraicNumbers)) := by
      rw [← MvPolynomialAlgebraicNumbers.specMapIdentity_2, ← MvPolynomialAlgebraicNumbers.specMapIdentity_2, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ R1Impl.mapDomainEqDegree A g := pullback.hom_ext
    (by rw [R1Impl.mapDomainEqDegree, Category.assoc, pullback.lift_fst, e])
    (by rw [R1Impl.mapDomainEqDegree, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      MvPolynomialAlgebraicNumbers.specMapIdentity_2])
  rw [this, Category.assoc, xIdentityIdentity_7 h]

theorem hom_ext_of_comp_eq {u v : A.X ⟶ B.X} (h : ∀ P : MatrixMvPolynomialMatrixZeroLocus A, P.hom ≫ u = P.hom ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (specMapImpl (algebraMap K AlgebraicNumbers)))]
  refine R1Impl.mvPolynomialIdentity_66 (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [R1Impl.pullbackEqXIdentity_assoc, R1Impl.pullbackEqXIdentity_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem existsPullbackSpecMap (h : AlgSmulPointsData φ) : ∃ f : A.X ⟶ B.X, ∀ P, (φ P).hom = P.hom ≫ f := by
  let p := pullback.fst A.X.hom (specMapImpl (algebraMap K AlgebraicNumbers))
  have : IsLocallyNoetherian (R1Impl.grpOver A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom (specMapImpl (algebraMap K AlgebraicNumbers)))
  have k : pullback.fst p p ≫ R1Impl.xIdentity_2 h.alg = pullback.snd p p ≫ R1Impl.xIdentity_2 h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact tagIdentity_2 h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, R1Impl.xIdentityEqPullback, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (R1Impl.xIdentity_2 h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = R1Impl.xIdentity_2 h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by rw [← cancel_epi p, reassoc_of% hf, R1Impl.xIdentityEqPullback, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).xIdentity_2 = P.xIdentity_2 ≫ f
  rw [← R1Impl.ringHomEqXIdentity h.alg, ← hf, R1Impl.pullbackEqXIdentity_assoc]

end ZXCondition

end AllData
