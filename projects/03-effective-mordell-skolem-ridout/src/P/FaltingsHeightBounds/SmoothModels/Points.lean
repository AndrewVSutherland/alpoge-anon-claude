import P.FaltingsHeightBounds.SmoothModels.ArithmeticAbelianHeightsCondition
import P.FaltingsHeightBounds.SmoothModels.SmoothModelAbelianVariety
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.SumIdentity
import P.EffectiveAbelianVarieties.AnalyticCones.FinInf

noncomputable section

namespace Arithmetic.AbelianHeights.Dual.NumberFieldAbelianVarietyCondition_11

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField MonObj

variable {K : Type} [Field K]

theorem geometricallyIntegral (A B : Over (Spec (.of K))) [IsProper A.hom] [GeometricallyIntegral A.hom]
    [IsProper B.hom] [GeometricallyIntegral B.hom] : GeometricallyIntegral (A ⊗ B).hom := by
  change GeometricallyIntegral (pullback.fst A.hom B.hom ≫ A.hom)
  refine ⟨fun L _ x Z p q h => ?_⟩
  have : IsIntegral (pullback A.hom x) := GeometricallyIntegral.geometrically_isIntegral (f := A.hom) x
    (pullback.fst A.hom x) (pullback.snd A.hom x) (IsPullback.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback A.hom x) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.hom x)
  exact IsIntegral.of_isIso ((pullbackRightPullbackFstIso A.hom x (pullback.fst A.hom B.hom)).hom ≫ h.isoPullback.inv)

abbrev inlMemInr (A B : AbelianVariety K) : AbelianVariety K where
  toOver := A.toOver ⊗ B.toOver
  grp := inferInstance
  proper := inferInstanceAs (IsProper (pullback.fst A.toOver.hom B.toOver.hom ≫ A.toOver.hom))
  integral := geometricallyIntegral _ _

def pointsInProof_11 (A B : AbelianVariety K) {R : Type} [CommRing R] (i : K →+* R) :
    (inlMemInr A B).points i ≃+ A.points i × B.points i where
  toFun P := (Additive.ofMul (Additive.toMul P ≫ fst _ _), Additive.ofMul (Additive.toMul P ≫ snd _ _))
  invFun P := Additive.ofMul (lift (Additive.toMul P.1) (Additive.toMul P.2))
  left_inv P := congrArg Additive.ofMul (lift_comp_fst_snd (Additive.toMul P))
  right_inv P := Prod.ext (congrArg Additive.ofMul (lift_fst _ _)) (congrArg Additive.ofMul (lift_snd _ _))
  map_add' P Q := Prod.ext
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (fst _ _)))
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (snd _ _)))

private theorem cardNsmulAddMonoidHom {G H₁ H₂ : Type} [AddCommGroup G] [AddCommGroup H₁] [AddCommGroup H₂]
    (e : G ≃+ H₁ × H₂) (n : ℕ) : Nat.card (nsmulAddMonoidHom (α := G) n).ker =
      Nat.card (nsmulAddMonoidHom (α := H₁) n).ker * Nat.card (nsmulAddMonoidHom (α := H₂) n).ker := by
  have mem : ∀ {H : Type} [AddCommGroup H] (y : H), y ∈ (nsmulAddMonoidHom (α := H) n).ker ↔ n • y = 0 :=
    fun y => by rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  have key (x : G) : n • x = 0 ↔ n • e x = 0 := by rw [← map_nsmul, AddEquivClass.map_eq_zero_iff]
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun x => (⟨(e x).1, (mem _).2 (congrArg Prod.fst ((key x).1 ((mem _).1 x.2)))⟩,
        ⟨(e x).2, (mem _).2 (congrArg Prod.snd ((key x).1 ((mem _).1 x.2)))⟩)
      invFun := fun y => ⟨e.symm (y.1.1, y.2.1), (mem _).2 ((key _).2 (by
        rw [AddEquiv.apply_symm_apply]
        exact Prod.ext ((mem _).1 y.1.2) ((mem _).1 y.2.2)))⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => by ext <;> simp }

private def toOverGrp_3 (A : AbelianVariety K) : AlgebraicNumberSetting.OverSpecGrpGaloisData K := ⟨A.toOver, A.grp, A.proper, A.integral⟩

theorem dimIdentity_10 {K : GaloisIsCommMonObjOfIsProperOfTheory.snocLast} (A B : AbelianVariety K) : (inlMemInr A B).dim = A.dim + B.dim := by
  have T := AllData.isAlgebraicAlgebraicNumbers ChartsAndUniformization.finInf
  let i := algebraMap K (AlgebraicClosure ℚ)
  have hA : Nat.card (nsmulAddMonoidHom (α := A.points i) 2).ker = 2 ^ (2 * A.dim) :=
    T K (toOverGrp_3 A) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hB : Nat.card (nsmulAddMonoidHom (α := B.points i) 2).ker = 2 ^ (2 * B.dim) :=
    T K (toOverGrp_3 B) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hC : Nat.card (nsmulAddMonoidHom (α := (inlMemInr A B).points i) 2).ker = 2 ^ (2 * (inlMemInr A B).dim) :=
    T K (toOverGrp_3 (inlMemInr A B)) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have e : 2 ^ (2 * (inlMemInr A B).dim) = 2 ^ (2 * (A.dim + B.dim)) := by
    rw [← hC, cardNsmulAddMonoidHom (pointsInProof_11 A B i), hA, hB, ← pow_add, mul_add]
  have := Nat.pow_right_injective (le_refl 2) e
  omega

theorem smoothSeparated [NumberField K] {A B : AbelianVariety K} (hA : SmoothModelIsProperCondition_2 A)
    (hB : SmoothModelIsProperCondition_2 B) : SmoothModelIsProperCondition_2 (inlMemInr A B) := by
  obtain ⟨smoothModel_2, pAImpl⟩ := hA
  obtain ⟨smoothModel_3, pB⟩ := hB
  have := smoothModel_2.smooth
  have := smoothModel_3.smooth
  have := smoothModel_2.separated
  have := smoothModel_3.separated
  have := smoothModel_2.quasiCompact
  have := smoothModel_3.quasiCompact
  have hToOverEqSpecIdentity : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = smoothModel_2.generic ≫ smoothModel_2.hom :=
    smoothModel_2.isPullback.w.symm
  have hToOverEqSpecIdentity_2 : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = smoothModel_3.generic ≫ smoothModel_3.hom :=
    smoothModel_3.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ smoothModel_3.generic) (pullback.fst A.toOver.hom B.toOver.hom)
      smoothModel_3.hom (smoothModel_2.generic ≫ smoothModel_2.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz smoothModel_3.isPullback
    rwa [hToOverEqSpecIdentity] at this
  have top : IsPullback (pullback.map _ _ _ _ smoothModel_2.generic smoothModel_3.generic _ hToOverEqSpecIdentity hToOverEqSpecIdentity_2)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst smoothModel_2.hom smoothModel_3.hom) smoothModel_2.generic :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ smoothModel_2.generic smoothModel_3.generic _ hToOverEqSpecIdentity hToOverEqSpecIdentity_2 ≫ pullback.snd smoothModel_2.hom smoothModel_3.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ smoothModel_3.generic from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback smoothModel_2.hom smoothModel_3.hom).flip
  exact ⟨{ left := pullback smoothModel_2.hom smoothModel_3.hom
           hom := pullback.fst smoothModel_2.hom smoothModel_3.hom ≫ smoothModel_2.hom
           smooth := inferInstance
           separated := inferInstance
           quasiCompact := inferInstance
           generic := pullback.map _ _ _ _ smoothModel_2.generic smoothModel_3.generic _ hToOverEqSpecIdentity hToOverEqSpecIdentity_2
           isPullback := top.paste_vert smoothModel_2.isPullback }, inferInstanceAs (IsProper (pullback.fst smoothModel_2.hom smoothModel_3.hom ≫ smoothModel_2.hom))⟩

theorem neronEqZero : (Neron.abelianVariety_5 K).dim = 0 := by
  change ((topologicalKrullDim (PrimeSpectrum K)).unbotD 0).toNat = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  rfl

end NumberFieldAbelianVarietyCondition_11

open CategoryTheory AlgebraicGeometry NumberField in
theorem neronAbelianVariety : NumberFieldAbelianVarietyCondition_11 := fun K _ =>
  ⟨⟨Neron.abelianVariety_5 K, NumberFieldAbelianVarietyCondition_11.neronEqZero, Neron.smoothModelAbelianVariety K (𝓞 K),
    inferInstanceAs (IsProper (𝟙 (Spec (.of (𝓞 K)))))⟩,
    fun A B hA hB => ⟨NumberFieldAbelianVarietyCondition_11.inlMemInr A B, NumberFieldAbelianVarietyCondition_11.dimIdentity_10 A B, NumberFieldAbelianVarietyCondition_11.smoothSeparated hA hB⟩⟩

end Arithmetic.AbelianHeights.Dual
