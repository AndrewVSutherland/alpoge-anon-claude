import P.EffectiveFaltingsCosets.GroupSchemeLogForms.EtaleCoordinates
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SpecOver

namespace AbelianSetting.GrpOverSpecDomainData

open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace GroundAbelianVarietyCondition_4

variable {K : Ground} (t : ℕ)

abbrev AbelianizationFreeGroupCarrier : Type := Abelianization (FreeGroup (Fin t))

abbrev overSpec_5 (K : Ground) : Over (Spec (.of K)) :=
  (Spec (.of (MonoidAlgebra K (AbelianizationFreeGroupCarrier t)))).asOver (Spec (.of K))

def additiveInProof (R : Type) [CommRing R] : (Fin t → Rˣ) ≃* (AbelianizationFreeGroupCarrier t →* R) where
  toFun u := (Units.coeHom R).comp (Abelianization.lift (FreeGroup.lift u))
  invFun φ j := φ.toHomUnits (Abelianization.of (FreeGroup.of j))
  left_inv u := funext fun j => Units.ext (by simp)
  right_inv φ := by
    ext
    simp
  map_mul' u v := by
    ext
    simp

def monoidAlgebraInProof_3 {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) : MonoidAlgebra K (AbelianizationFreeGroupCarrier t) →+* R :=
  MonoidAlgebra.liftNCRingHom i (additiveInProof t R u) fun _ _ => Commute.all _ _

theorem monoidAlgebraIdentity {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ) :
    monoidAlgebraInProof_3 t (f.comp i) (fun j => Units.map (f : R →* S) (u j)) = f.comp (monoidAlgebraInProof_3 t i u) := by
  refine MonoidAlgebra.ringHom_ext (fun a => ?_) fun m => ?_
  · simp [monoidAlgebraInProof_3]
  · have h : additiveInProof t S (fun j => Units.map (f : R →* S) (u j)) = (f : R →* S).comp (additiveInProof t R u) := by
      ext
      simp [additiveInProof]
    simp [monoidAlgebraInProof_3, h]

def toAffinePoint_23 {R : Type} [CommRing R] (i : K →+* R) : (Fin t → Rˣ) ≃* (Over.mk (specMap i) ⟶ overSpec_5 t K) :=
  letI := i.toAlgebra
  (additiveInProof t R).trans ((MonoidAlgebra.liftMulEquiv (R := K) (M := AbelianizationFreeGroupCarrier t) (A := R)).trans Spec.mapMulEquiv)

theorem specIdentity_36 {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) :
    (toAffinePoint_23 t i u).left = Spec.map (CommRingCat.ofHom (monoidAlgebraInProof_3 t i u)) := by
  letI := i.toAlgebra
  have h : (toAffinePoint_23 t i u).left = Spec.map (CommRingCat.ofHom
      (MonoidAlgebra.lift K R (AbelianizationFreeGroupCarrier t) (additiveInProof t R u)).toRingHom) := rfl
  rw [h]
  congr 2

section Product

variable {Y M N : Over (Spec (.of K))} [MonObj M] [MonObj N]

def toFunInvFun_16 : (Y ⟶ M ⊗ N) ≃* (Y ⟶ M) × (Y ⟶ N) where
  toFun P := (P ≫ fst M N, P ≫ snd M N)
  invFun Q := lift Q.1 Q.2
  left_inv P := by simp
  right_inv Q := by simp
  map_mul' P Q := Prod.ext (MonObj.mul_comp _ _ _) (MonObj.mul_comp _ _ _)

end Product

variable (A : AbelianVariety K)

def infinitePlaceEqZero : GrpOverSpecDomainData K where
  toGrp := A.toGrp ⊗ Grp.mk (overSpec_5 t K)
  comm := inferInstanceAs (IsCommMonObj (A.X ⊗ overSpec_5 t K))
  base := A
  proj := fst _ _
  t := t
  submoduleLeSum i := toFunInvFun_16.symm.toMonoidHom.comp ((MonoidHom.inr _ _).comp (toAffinePoint_23 t i).toMonoidHom)
  carrierInProof_12 {R S} _ _ i f u := by
    let h : Over.mk (specMap (f.comp i)) ⟶ Over.mk (specMap i) := Over.homMk (specMap f)
      (Spec.map_comp (CommRingCat.ofHom i) (CommRingCat.ofHom f)).symm
    have hτ : h ≫ toAffinePoint_23 t i u = toAffinePoint_23 t (f.comp i) fun j => Units.map (f : R →* S) (u j) := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, specIdentity_36, specIdentity_36, monoidAlgebraIdentity]
      exact (Spec.map_comp (CommRingCat.ofHom (monoidAlgebraInProof_3 t i u)) (CommRingCat.ofHom f)).symm
    have key : h ≫ lift (1 : Over.mk (specMap i) ⟶ A.X) (toAffinePoint_23 t i u) =
        lift (1 : Over.mk (specMap (f.comp i)) ⟶ A.X) (toAffinePoint_23 t (f.comp i) fun j => Units.map (f : R →* S) (u j)) := by
      rw [comp_lift, MonObj.comp_one, hτ]
    have := congrArg CommaMorphism.left key
    exact this.symm
  hInjectiveIdentity i _ _ hab := (toAffinePoint_23 t i).injective (congrArg Prod.snd (toFunInvFun_16.symm.injective hab))
  exact i P := by
    constructor
    · intro hP
      refine ⟨(toAffinePoint_23 t i).symm (P ≫ snd _ _), ?_⟩
      apply toFunInvFun_16.injective
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MonoidHom.inr_apply,
        MulEquiv.apply_symm_apply]
      exact Prod.ext hP.symm rfl
    · rintro ⟨u, rfl⟩
      exact congrArg Prod.fst (toFunInvFun_16.apply_symm_apply ((1 : _ ⟶ A.X), toAffinePoint_23 t i u))
  subschemeEqLimits x := ⟨⊤, (⊤ : A.X.left.Opens).ι ≫ (lift (𝟙 A.X) (toUnit A.X ≫ η[overSpec_5 t K])).left, trivial, by
    change _ ≫ _ ≫ (fst A.X (overSpec_5 t K)).left = _
    rw [← Over.comp_left, lift_fst, Over.id_left, Category.comp_id]⟩

end GroundAbelianVarietyCondition_4

open GroundAbelianVarietyCondition_4 in
theorem monoidAlgebraInProof_2 : GroundAbelianVarietyCondition_4 := fun _ A t => ⟨infinitePlaceEqZero t A, rfl, rfl⟩

end

end AbelianSetting.GrpOverSpecDomainData
