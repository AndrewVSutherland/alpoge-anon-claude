import P.FaltingsHeightBounds.SemiabelianReduction.Spec

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace AbelianVarietySmoothModelCondition_4

open scoped Obj
open CartesianMonoidalCategory MonoidalCategory

lemma isSchemeTheoreticallyDominantSpec {R k : Type} [CommRing R] [Field k] [Algebra R k] (h : Injective (algebraMap R k)) :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R k))) := by
  set g := CommRingCat.ofHom (algebraMap R k)
  have h1 : (Spec.map g).appTop = (Scheme.ΓSpecIso _).hom ≫ g ≫ (Scheme.ΓSpecIso _).inv := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h2 : Injective (Spec.map g).appTop := by
    rw [h1]
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).1.comp
      (h.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1)
  constructor
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
    ← RingHom.injective_iff_ker_eq_bot]
  exact h2

lemma ext {S W : Scheme.{0}} {X Y : Over S} [IsSeparated Y.hom] (u v : X ⟶ Y) (j : W ⟶ X.left)
    [IsSchemeTheoreticallyDominant j] (h : j ≫ u.left = j ≫ v.left) : u = v := by
  let j' : Over.mk (j ≫ X.hom) ⟶ X := Over.homMk j
  let l := equalizer.lift j' (by ext; exact h)
  have hl : l.left ≫ (equalizer.ι u v).left = j := by
    rw [← Over.comp_left, equalizer.lift_ι]; rfl
  have hkerImpl : (equalizer.ι u v).left.ker = ⊥ :=
    le_bot_iff.mp ((Scheme.Hom.le_ker_comp l.left _).trans (by rw [hl, j.ker_eq_bot]))
  have := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hkerImpl
  have : IsIso ((Over.forget S).map (equalizer.ι u v)) := this
  have : IsIso (equalizer.ι u v) := isIso_of_reflects_iso _ (Over.forget S)
  rw [← cancel_epi (equalizer.ι u v)]
  exact equalizer.condition u v

lemma overIdentity_3 {S T : Scheme.{0}} (f : T ⟶ S) (G : Over S) [GrpObj G]
    (h : IsCommMonObj ((Over.pullback f).obj G)) :
    (Over.pullback f).map (GrpObj.commutator G) = (Over.pullback f).map (toUnit _ ≫ η) := by
  rw [← cancel_epi (Functor.Monoidal.μIso (Over.pullback f) G G).hom]
  have := isCommMonObj_iff_commutator_eq_toUnit_η.mp h
  dsimp [GrpObj.commutator] at this ⊢
  simpa only [Functor.map_mul, one_eq_one, comp_one, Functor.map_one, Functor.map_inv',
    comp_mul, GrpObj.comp_inv, Functor.Monoidal.μ_fst, Functor.Monoidal.μ_snd]

lemma powEqObj {C D : Type*} [Category C] [Category D] [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (G : C) [MonObj G] (n : ℕ) :
    F.map (𝟙 G ^ n) = 𝟙 (F.obj G) ^ n := by
  simpa using (F.homMonoidHom (X := G) (M := G)).map_pow (𝟙 G) n

lemma flatInProof_15 {S : Scheme.{0}} (G : Over S) [Smooth G.hom] : Flat (G ⊗ G).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

end AbelianVarietySmoothModelCondition_4

theorem lawSpec : ArithmeticAbelianHeightsCondition_140 := by
  intro _ k R _ _ _ A 𝒩 law hinj ⟨φ, hφ⟩
  let f := Spec.map (CommRingCat.ofHom (algebraMap R k))
  let F := Over.pullback f
  let G : Over (Spec (.of R)) := Over.mk 𝒩.hom
  let H := (baseChangeImpl (algebraMap R k) (.mk G)).X
  let ψ : A.toOver.left ⟶ pullback 𝒩.hom f := φ.hom.hom.left
  have e : ψ = 𝒩.isPullback.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [IsPullback.isoPullback_hom_fst]; exact hφ
    · rw [IsPullback.isoPullback_hom_snd]; exact Over.w φ.hom.hom
  have : IsIso φ.hom.hom.left := by change IsIso ψ; rw [e]; infer_instance
  have : IsIso ((Over.forget _).map φ.hom.hom) := this
  have : IsIso φ.hom.hom := isIso_of_reflects_iso _ (Over.forget _)
  have key : ∀ (X : Over (Spec (.of k))) (a b : X ⟶ H), a * b = b * a := by
    intro X a b
    obtain ⟨a, rfl⟩ : ∃ a', a = a' ≫ φ.hom.hom := ⟨a ≫ inv φ.hom.hom, by simp⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' ≫ φ.hom.hom := ⟨b ≫ inv φ.hom.hom, by simp⟩
    rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm a b]
  have hH : IsCommMonObj H := (isCommMonObj_iff_isMulCommutative H).mpr fun X ↦ ⟨⟨key X⟩⟩
  have hfst : ∀ {X Y : Over (Spec (.of R))} (u : X ⟶ Y),
      (F.map u).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ u.left := by
    intro X Y u
    simp only [F, Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [isCommMonObj_iff_commutator_eq_toUnit_η]
    have hF := AbelianVarietySmoothModelCondition_4.overIdentity_3 f G hH
    have : IsSchemeTheoreticallyDominant f := AbelianVarietySmoothModelCondition_4.isSchemeTheoreticallyDominantSpec hinj
    have : Smooth G.hom := 𝒩.smooth
    have : IsSeparated G.hom := 𝒩.separated
    have := AbelianVarietySmoothModelCondition_4.flatInProof_15 G
    refine AbelianVarietySmoothModelCondition_4.ext _ _ (pullback.fst (MonoidalCategory.tensorObj G G).hom f) ?_
    rw [← hfst, ← hfst, hF]
  · have hpowImpl : F.map (𝟙 G ^ n) = (𝟙 H ^ n : H ⟶ H) := AbelianVarietySmoothModelCondition_4.powEqObj F G n
    have hk : (φ.hom.hom : A.toOver ⟶ H) ≫ F.map (𝟙 G ^ n) = (𝟙 A.toOver ^ n) ≫ φ.hom.hom := by
      have h3 := MonObj.comp_pow (𝟙 H) n (φ.hom.hom : A.toOver ⟶ H)
      have h4 := MonObj.pow_comp (𝟙 A.toOver) n (φ.hom.hom : A.toOver ⟶ H)
      rw [Category.comp_id] at h3
      rw [Category.id_comp] at h4
      rw [hpowImpl]
      exact h3.trans h4.symm
    have h5 : φ.hom.hom.left ≫ (F.map (𝟙 G ^ n)).left = (𝟙 A.toOver ^ n).left ≫ φ.hom.hom.left := by
      exact congrArg Over.Hom.left hk
    have h6Impl := hfst (𝟙 G ^ n)
    rw [← hφ]
    exact (Category.assoc _ _ _).trans ((congrArg (φ.hom.hom.left ≫ ·) h6Impl.symm).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst G.hom f) h5)).trans
        (Category.assoc _ _ _)))

end Arithmetic.AbelianHeights.Semiabelian
