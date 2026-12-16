import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



open CategoryTheory AlgebraicGeometry NodalFamily
theorem isAffineOpenIsPushout {Φ : NodalFamily} {E : Type} [Field E] (φ : Φ.ModelValuationSubringFieldAdjoinData E) (P : Φ.cardCharZero)
    (hV : ⊤ ≤ φ.t ⁻¹ᵁ P.V) :
    IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    IsPushout (Φ.π.appLE P.V P.U P.le) (φ.t.appLE P.V ⊤ hV)
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl) (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top) := by
  have H := Scheme.Hom.isPullback_resLE φ.isPullback (US := P.V) (UT := ⊤) (UX := P.U) hV P.le
    (UY := φ.i ⁻¹ᵁ P.U) (by simp)
  have : IsAffine P.U := P.affine
  have : IsAffine P.V := P.isAffineOpen
  have : IsAffine (⊤ : (Spec (.of E)).Opens) := isAffineOpen_top _
  refine ⟨IsAffine.of_isPullback H, ?_⟩
  have : IsAffine (φ.i ⁻¹ᵁ P.U) := IsAffine.of_isPullback H
  refine (isPushout_appTop_of_isPullback H).of_iso P.V.topIso P.U.topIso
    (⊤ : (Spec (.of E)).Opens).topIso
    (φ.i ⁻¹ᵁ P.U).topIso ?_ ?_ ?_ ?_
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm

theorem presheafGerm_2 (Y : Scheme.{0}) [IsIntegral Y] (W : Y.Opens)
    (h : genericPoint Y ∈ W)
    (s : Γ(Y, W)) : SchemeStalkClosedPointToCondition (specFunctionField Y) s (Y.presheaf.germ W (genericPoint Y) h s) := by
  have e : specFunctionField Y = Spec.map (𝟙 _) ≫ Y.fromSpecStalk (genericPoint Y) := by simp [specFunctionField]
  unfold SchemeStalkClosedPointToCondition
  rw [e]
  have h' : (Spec.map (𝟙 (Y.presheaf.stalk (genericPoint Y))) ≫ Y.fromSpecStalk (genericPoint Y))
      (IsLocalRing.closedPoint _) ∈ W := by simpa using h
  refine ⟨h', ?_⟩
  have := ConcreteCategory.congr_hom
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
      (𝟙 (Y.presheaf.stalk (genericPoint Y))) W h') s
  rw [CategoryTheory.comp_apply] at this
  exact this

theorem schemeSpecIso_4 {T : Scheme.{0}} {L : Type} [Field L] (t : Spec (.of L) ⟶ T)
    (V : T.Opens) (hV : ⊤ ≤ t ⁻¹ᵁ V) (g : Γ(T, V)) :
    SchemeStalkClosedPointToCondition t g ((Scheme.ΓSpecIso (.of L)).hom (t.appLE V ⊤ hV g)) := by
  have h : comapAlgebraMap t ∈ V := hV trivial
  refine ⟨h, ?_⟩
  have := ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo t V h) g
  rw [CategoryTheory.comp_apply] at this
  refine this.trans ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Scheme.Hom.appLE, CategoryTheory.comp_apply]
  rfl

theorem algebraMapEqPresheaf_5 {F : Type} [Field F] (C : SmoothCurve F) (W : C.X.Opens)
    (h : genericPoint C.X ∈ W) (s : Γ(Spec (.of F), ⊤)) :
    algebraMap F C.field ((Scheme.ΓSpecIso (.of F)).hom s) =
      C.X.presheaf.germ W _ h (C.hom.appLE ⊤ W le_top s) := by
  show SmoothCurve.constants C.hom _ = _
  simp [SmoothCurve.constants, Scheme.Hom.appLE, Scheme.Hom.appTop]
  erw [TopCat.Presheaf.germ_res_apply]
  rfl

theorem genericPointIdentity (Y : Scheme.{0}) [IsIntegral Y] :
    comapAlgebraMap (specFunctionField Y) = genericPoint Y :=
  Scheme.fromSpecStalk_closedPoint

theorem genericPointIdentity_7 {Φ : NodalFamily} {E : Type} [Field E] (φ : Φ.ModelValuationSubringFieldAdjoinData E) :
    comapAlgebraMap φ.q = φ.i (genericPoint φ.C.X) := by
  show φ.i (comapAlgebraMap (specFunctionField φ.C.X)) = _
  rw [genericPointIdentity]

theorem topBound_19 {Φ : NodalFamily} {E : Type} [Field E] (φ : Φ.ModelValuationSubringFieldAdjoinData E) (P : Φ.cardCharZero)
    (h : comapAlgebraMap φ.q ∈ P.U) : ⊤ ≤ φ.t ⁻¹ᵁ P.V := by
  intro x _
  have hx : x = φ.C.hom (genericPoint φ.C.X) := Subsingleton.elim _ _
  have hw : Φ.π (φ.i (genericPoint φ.C.X)) = φ.t (φ.C.hom (genericPoint φ.C.X)) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, φ.isPullback.w]
  show φ.t x ∈ P.V
  rw [hx, ← hw]
  exact P.le (genericPointIdentity_7 φ ▸ h)

theorem presheafGerm_3 (dualInProof_4 : DerivationValuationCondition) (integralInProof_17 : SchemeOpensCondition) {Φ : NodalFamily}
    {E : Type} [Field E] (φ : Φ.ModelValuationSubringFieldAdjoinData E) (P : Φ.cardCharZero) (h : comapAlgebraMap φ.q ∈ P.U)
    (hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U) (b : P.B) :
    Value φ.q (P.ι b) (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) := by
  have hu : comapAlgebraMap (specFunctionField φ.C.X) ∈ φ.i ⁻¹ᵁ P.U := by
    rw [genericPointIdentity]; exact hg
  have hs := ((integralInProof_17 φ.C.X (φ.i ⁻¹ᵁ P.U) φ.C.field).1 (specFunctionField φ.C.X)).2.2 Φ.X φ.i P.U
    le_rfl b
    (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) hu
  exact ((dualInProof_4 Φ.X φ.C.field φ.q).2.1 P.U P.mem b _ h).2
    (hs.1 (presheafGerm_2 _ _ hg _))

theorem dualGenericPoint : TangentProCondition := by
  intro _ _ dualInProof_4 integralInProof_17 _ _ Φ E _ _ φ P
  refine ⟨fun h => ?_, fun t ρ hr => ?_⟩
  · have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
      show φ.i _ ∈ P.U
      rw [← genericPointIdentity_7]
      exact h
    have htop := topBound_19 φ P h
    refine ⟨(φ.t.appLE P.V ⊤ htop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom,
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl ≫ φ.C.X.presheaf.germ _ _ hg).hom, h, fun g => ?_,
      fun b => ?_⟩
    · exact schemeSpecIso_4 φ.t P.V htop g
    · exact presheafGerm_3 dualInProof_4 integralInProof_17 φ P h hg b
  obtain ⟨h, ht, hρ⟩ := hr
  have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
    show φ.i _ ∈ P.U
    rw [← genericPointIdentity_7]
    exact h
  have htop := topBound_19 φ P h
  obtain ⟨haff, hpo⟩ := isAffineOpenIsPushout φ P htop
  let subalgebraInProof_8 := φ.C.X.presheaf.germ (φ.i ⁻¹ᵁ P.U) _ hg
  have SubDegCondition : ∀ b, ρ b = subalgebraInProof_8 (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b) := by
    intro b
    obtain ⟨⟨ψ, hψ, -⟩, -⟩ := dualInProof_4 Φ.X φ.C.field φ.q
    obtain ⟨h1, e1⟩ := (hψ _ _).1 (hρ b)
    obtain ⟨h2, e2⟩ := (hψ _ _).1 (presheafGerm_3 dualInProof_4 integralInProof_17 φ P h hg b)
    exact e1.symm.trans e2
  have matrixFromBlocks : ∀ g, t g = (Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop g) := by
    intro g
    obtain ⟨h1, e1⟩ := ht g
    obtain ⟨h2, e2⟩ := schemeSpecIso_4 φ.t P.V htop g
    exact e1.symm.trans e2
  have countInProof : ∀ c : E, algebraMap E φ.C.field c =
      subalgebraInProof_8 (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top ((Scheme.ΓSpecIso (.of E)).inv c)) := by
    intro c
    rw [← algebraMapEqPresheaf_5 φ.C _ hg]
    simp
  have hw : ∀ a, φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl (Φ.π.appLE P.V P.U P.le a) =
      φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top (φ.t.appLE P.V ⊤ htop a) := by
    intro a
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, hpo.w]
  have hgen1 : ρ.comp (algebraMap P.A P.B) = (algebraMap E φ.C.field).comp t := by
    refine RingHom.ext fun a => ?_
    refine (SubDegCondition (Φ.π.appLE P.V P.U P.le a)).trans ((congrArg subalgebraInProof_8 (hw a)).trans ?_)
    show _ = algebraMap E φ.C.field (t a)
    rw [matrixFromBlocks a, countInProof]
    simp
  have hsub : ∀ x ∈ Algebra.adjoin E (Set.range ρ), x ∈ Set.range subalgebraInProof_8 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact ⟨_, (SubDegCondition b).symm⟩
    | algebraMap r => exact ⟨_, (countInProof r).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
  let Wa := Algebra.adjoin E (Set.range ρ)
  let powEqMul_2 : Γ(Φ.X, P.U) ⟶ CommRingCat.of Wa :=
    CommRingCat.ofHom (ρ.codRestrict Wa fun b => Algebra.subset_adjoin ⟨b, rfl⟩)
  let vIdentity_4 : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of Wa :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E Wa)
  have kw : Φ.π.appLE P.V P.U P.le ≫ powEqMul_2 = φ.t.appLE P.V ⊤ htop ≫ vIdentity_4 := by
    ext a
    show ρ (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E φ.C.field ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun hgen1 a).trans (congrArg (algebraMap E φ.C.field) (matrixFromBlocks a))
  have hvalImpl : ∀ a, subalgebraInProof_8 a = ((hpo.desc powEqMul_2 vIdentity_4 kw) a : Wa) := by
    have : hpo.desc powEqMul_2 vIdentity_4 kw ≫ CommRingCat.ofHom Wa.val.toRingHom = subalgebraInProof_8 := by
      apply hpo.hom_ext
      · rw [hpo.inl_desc_assoc]
        ext b
        exact SubDegCondition b
      · rw [hpo.inr_desc_assoc]
        ext s
        exact algebraMapEqPresheaf_5 φ.C _ hg s
    intro a
    rw [← this]
    rfl
  have hsecImpl : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = specialisesLeLogHeight (φ.i ⁻¹ᵁ P.U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := hsub x hx
      exact ⟨hg, a, rfl⟩
    · rintro ⟨h', a, rfl⟩
      show subalgebraInProof_8 a ∈ _
      rw [hvalImpl a]
      exact ((hpo.desc powEqMul_2 vIdentity_4 kw) a).2
  have hIntermediateFieldEqTop_7 : IntermediateField.adjoin E (Set.range ρ) = ⊤ := by
    have : Nonempty (φ.i ⁻¹ᵁ P.U) := ⟨⟨_, hg⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen φ.C.X _ haff
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Γ(φ.C.X, φ.i ⁻¹ᵁ P.U)) x
    have mem : ∀ c : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U),
        algebraMap _ φ.C.field c ∈ IntermediateField.adjoin E (Set.range ρ) := by
      intro c
      apply IntermediateField.algebra_adjoin_le_adjoin
      show subalgebraInProof_8 c ∈ _
      rw [hvalImpl c]
      exact ((hpo.desc powEqMul_2 vIdentity_4 kw) c).2
    exact div_mem (mem a) (mem b)
  refine ⟨⟨hgen1, hIntermediateFieldEqTop_7⟩, haff, hsecImpl, fun R _ _ ν hν => ?_⟩
  let commRingCatOfHom : Γ(Φ.X, P.U) ⟶ CommRingCat.of R := CommRingCat.ofHom ν
  let specCommRingCat_10 : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of R :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E R)
  have hAppLEIdentity : Φ.π.appLE P.V P.U P.le ≫ commRingCatOfHom = φ.t.appLE P.V ⊤ htop ≫ specCommRingCat_10 := by
    ext a
    show ν (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E R ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun hν a).trans (congrArg (algebraMap E R) (matrixFromBlocks a))
  let d := hpo.desc commRingCatOfHom specCommRingCat_10 hAppLEIdentity
  have hinj : Function.Injective subalgebraInProof_8 := germ_injective_of_isIntegral _ _ hg
  let e : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U) ≃+* subalgebraInProof_8.hom.range := RingEquiv.ofBijective subalgebraInProof_8.hom.rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), subalgebraInProof_8.hom.rangeRestrict_surjective⟩
  let incl : Wa →+* subalgebraInProof_8.hom.range :=
    Wa.val.toRingHom.codRestrict _ fun w => RingHom.mem_range.2 (hsub w.1 w.2)
  let valueNeZero_2 : Wa →+* R := d.hom.comp (e.symm.toRingHom.comp incl)
  have he : ∀ a (w : Wa), subalgebraInProof_8 a = w → e.symm (incl w) = a := by
    intro a w haw
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    exact haw.symm
  refine ⟨{ valueNeZero_2 with commutes' := fun c => ?_ }, fun a => ?_⟩
  · show d (e.symm (incl (algebraMap E Wa c))) = algebraMap E R c
    rw [he _ (algebraMap E Wa c) (countInProof c).symm]
    have := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (.of E)).inv c)) (hpo.inr_desc commRingCatOfHom specCommRingCat_10 hAppLEIdentity)
    exact this.trans (by simp [specCommRingCat_10])
  · show d (e.symm (incl ⟨ρ a, _⟩)) = ν a
    rw [he _ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ (SubDegCondition a).symm]
    have := congrArg (fun m => m.hom a) (hpo.inl_desc commRingCatOfHom specCommRingCat_10 hAppLEIdentity)
    exact this

end Arithmetic.SmoothCurve.NodalFamilyLemmas
