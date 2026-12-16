import P.FunctionFieldValuations.ProperModelCharts.DescendProjectiveData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.StalkSpecializesFromSpecStalkTheory
open CategoryTheory AlgebraicGeometry SmoothCurve

variable {F : Type} [Field F] (M : IrredInlCondition F)

def supIdentity : M.X.presheaf.stalk (genericPoint M.X) ⟶ .of F := CommRingCat.ofHom M.ι

def mvPolynomialEqAeval : Spec (.of F) ⟶ M.X :=
  Spec.map (supIdentity M) ≫ M.X.fromSpecStalk (genericPoint M.X)

def detLog (y : M.X) : M.X.presheaf.stalk y ⟶ .of F :=
  M.X.presheaf.stalkSpecializes ((genericPoint_spec M.X).specializes trivial) ≫
    supIdentity M

theorem detLogEqAlgebraMap (y : M.X) (a : M.X.presheaf.stalk y) : detLog M y a = M.ι (algebraMap _ _ a) := rfl

theorem specIdentity_46 (y : M.X) : Spec.map (detLog M y) ≫ M.X.fromSpecStalk y = mvPolynomialEqAeval M := by
  rw [detLog, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, mvPolynomialEqAeval]

theorem genMembership_2 {y : M.X} {x : F} : x ∈ M.idealMvPowerSeries y ↔ ∃ a, detLog M y a = x := by
  simp [IrredInlCondition.idealMvPowerSeries, localRing, ← detLogEqAlgebraMap]

theorem injectiveDetLog (y : M.X) : Function.Injective (detLog M y) :=
  M.ι.injective.comp (IsFractionRing.injective (M.X.presheaf.stalk y) M.X.functionField)

def ev {U : M.X.Opens} (h : genericPoint M.X ∈ U) : Γ(M.X, U) ⟶ .of F :=
  M.X.presheaf.germ U _ h ≫ supIdentity M

theorem aevalIdentity_82 {U : M.X.Opens} (hU : IsAffineOpen U) (h : genericPoint M.X ∈ U) :
    Spec.map (ev M h) ≫ hU.fromSpec = mvPolynomialEqAeval M := by
  rw [ev, Spec.map_comp, Category.assoc, mvPolynomialEqAeval, ← hU.fromSpecStalk_eq_fromSpecStalk h]
  rfl

theorem vMemLinearMap_2 {U : M.X.Opens} (h : genericPoint M.X ∈ U) : M.ι '' specialisesLeLogHeight U = (ev M h).hom.range := by
  ext x
  constructor
  · rintro ⟨_, ⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨h, a, rfl⟩, rfl⟩

theorem injectiveInProof_241 {U : M.X.Opens} (h : genericPoint M.X ∈ U) : Function.Injective (ev M h) :=
  M.ι.injective.comp (germ_injective_of_isIntegral M.X _ h)

theorem singleIdentity_31 (p : Spec (.of F)) : mvPolynomialEqAeval M p = genericPoint M.X := by
  rw [mvPolynomialEqAeval, Scheme.Hom.comp_apply]
  convert Scheme.fromSpecStalk_closedPoint (X := M.X) (x := genericPoint M.X)
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum M.X.functionField) _ _)

instance : IsDominant (mvPolynomialEqAeval M) := by
  refine ⟨Dense.mono (s₁ := {genericPoint M.X}) ?_ ?_⟩
  · rintro _ rfl
    exact ⟨IsLocalRing.closedPoint F, singleIdentity_31 M _⟩
  · rw [dense_iff_closure_eq]
    exact (genericPoint_spec M.X).def

instance : M.X.IsSeparated := ⟨by
  rw [← Limits.terminal.comp_from M.b]
  infer_instance⟩

theorem presheafIffSpec {F' : Type} [Field F'] (i : F →+* F') (M' : IrredInlCondition F') (π : M'.X ⟶ M.X) (y : M'.X) :
    (∀ a : M.X.presheaf.stalk (π y), M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))) ↔
      mvPolynomialEqAeval M' ≫ π = Spec.map (CommRingCat.ofHom i) ≫ mvPolynomialEqAeval M := by
  rw [← specIdentity_46 M' y, ← specIdentity_46 M (π y), Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff]
  constructor
  · intro h
    ext a
    exact h a
  · intro h a
    exact congrArg (fun f => f.hom a) h

def SubmoduleMvPolynomialCondition (W : ValuationSubring F) (y : M.X) : Prop := DominatesImpl W (M.idealMvPowerSeries y : Set F)

theorem degBoundInProof_8 (y : M.X) : ∃ W, SubmoduleMvPolynomialCondition M W y := by
  let A : LocalSubring F := .range (detLog M y).hom
  obtain ⟨W, hW⟩ := A.exists_le_valuationSubring
  obtain ⟨h, hl⟩ := LocalSubring.le_def.1 hW
  have e : ∀ x, x ∈ M.idealMvPowerSeries y ↔ x ∈ A.toSubring := fun x => by
    rw [genMembership_2]; rfl
  refine ⟨W, fun x hx => h ((e x).1 hx), fun f hf h1 => ?_⟩
  have hu : IsUnit (Subring.inclusion h ⟨f, (e f).1 hf⟩) := (W.valuation_eq_one_iff ⟨f, h ((e f).1 hf)⟩).2 h1
  obtain ⟨u, hu⟩ := (hl.1 _ hu).exists_right_inv
  have : f * u = 1 := congrArg Subtype.val hu
  rw [← eq_inv_of_mul_eq_one_right this]
  exact (e _).2 u.2

theorem comapEqOne_2 {K : Type} [Field K] (W : ValuationSubring F) (i : K →+* F) {f : K}
    (h : (W.comap i).valuation f = 1) : W.valuation (i f) = 1 := by
  have pairIdentity : f ≠ 0 := fun e => by simp [e] at h
  have h1 : f ∈ W.comap i := ((W.comap i).valuation_le_one_iff f).1 h.le
  have h2 : f⁻¹ ∈ W.comap i := ((W.comap i).valuation_le_one_iff _).1 (by simp [h])
  have h3 := (W.valuation_le_one_iff _).2 h1
  have h4 := (W.valuation_le_one_iff (i f⁻¹)).2 h2
  rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using pairIdentity)] at h4
  exact le_antisymm h3 h4

theorem yMemU {W : ValuationSubring F} {y : M.X} (h : SubmoduleMvPolynomialCondition M W y) {U : M.X.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint M.X ∈ U) (hA : M.ι '' specialisesLeLogHeight U ⊆ W) : y ∈ U := by
  have d : DominatesImpl (W.comap M.ι) (localRing y) := by
    refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun f hf h1 => ?_⟩
    obtain ⟨g, hg, e⟩ := h.2 _ ⟨f, hf, rfl⟩ (comapEqOne_2 W _ h1)
    rwa [M.ι.injective (e.trans (map_inv₀ _ _).symm)] at hg
  obtain ⟨h1, -, h2⟩ := constantsMembershipAddSubgroup ℚ M.X M.b U hη
  have hs : specialisesLeLogHeight U ⊆ W.comap M.ι := fun x hx => hA ⟨x, hx, rfl⟩
  obtain ⟨x, hx, derivationRatFunc_2⟩ := (h2 hU).2 _ hs
  exact ((existsMaxImageUniv ℚ M.X M.b (W.comap M.ι) fun a => hs (h1 a)).unique derivationRatFunc_2 d) ▸ hx

theorem SubmoduleMvPolynomialCondition.zModIff {M : IrredInlCondition F} {W : ValuationSubring F} {y : M.X} (h : SubmoduleMvPolynomialCondition M W y) {U : M.X.Opens} {A : Subring F}
    (hU : M.CommGroupTopologicalSpaceOpenData U A) (hA : A ≤ W.toSubring) : y ∈ U := yMemU M h hU.1 hU.2.1 (hU.2.2.1 ▸ hA)

theorem rangeInProof {U : M.X.Opens} (hU : IsAffineOpen U) (h : genericPoint M.X ∈ U) : M.CommGroupTopologicalSpaceOpenData U (ev M h).hom.range := by
  refine ⟨hU, h, vMemLinearMap_2 M h, fun y => ⟨fun hy x hx => ?_, fun hy => ?_⟩⟩
  · have hx' : x ∈ M.ι '' specialisesLeLogHeight U := by rw [vMemLinearMap_2 M h]; exact hx
    obtain ⟨g, hg, rfl⟩ := hx'
    exact ⟨g, ((constantsMembershipAddSubgroup ℚ M.X M.b U h).2.1 g).1 hg y hy, rfl⟩
  · obtain ⟨W, hW⟩ := degBoundInProof_8 M y
    refine yMemU M hW hU h ?_
    rw [vMemLinearMap_2 M h]
    exact fun x hx => hW.1 (hy hx)

theorem exists_iso {X : Scheme.{0}} {B : CommRingCat.{0}} (a : Spec B ⟶ X) [IsOpenImmersion a] :
    ∃ e : Γ(X, a.opensRange) ⟶ B, Function.Bijective e ∧ Spec.map e ≫ (isAffineOpen_opensRange a).fromSpec = a := by
  let j := IsOpenImmersion.isoOfRangeEq a (isAffineOpen_opensRange a).fromSpec
    (by rw [IsAffineOpen.range_fromSpec]; rfl)
  obtain ⟨e, he⟩ := Spec.map_surjective j.hom
  have : IsIso (Spec.map e) := he ▸ inferInstance
  refine ⟨e, ?_, by rw [he]; exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  have : IsIso e := isIso_SpecMap_iff.1 this |> fun h => (ConcreteCategory.isIso_iff_bijective e).2 h
  exact ConcreteCategory.bijective_of_isIso e

theorem opensRangeRange {P : Scheme.{0}} (c : M.X ⟶ P) [IsClosedImmersion c] {B : CommRingCat.{0}} (a : Spec B ⟶ P)
    [IsOpenImmersion a] (φ : B ⟶ .of F) (h : Spec.map φ ≫ a = mvPolynomialEqAeval M ≫ c) :
    M.CommGroupTopologicalSpaceOpenData (c ⁻¹ᵁ a.opensRange) φ.hom.range := by
  have hV := isAffineOpen_opensRange a
  have hU : IsAffineOpen (c ⁻¹ᵁ a.opensRange) := hV.preimage c
  have hη : genericPoint M.X ∈ c ⁻¹ᵁ a.opensRange := by
    obtain ⟨p⟩ : Nonempty (Spec (.of F)) := inferInstance
    refine ⟨Spec.map φ p, ?_⟩
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, singleIdentity_31]
  obtain ⟨e, he, ha⟩ := exists_iso a
  have key : c.app a.opensRange ≫ ev M hη = e ≫ φ := by
    apply Spec.map_injective
    rw [← cancel_mono hV.fromSpec, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, ha, h,
      c.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec c hV hU, ← Category.assoc, aevalIdentity_82]
  convert rangeInProof M hU hη using 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := he.2 b
    exact ⟨_, congrArg (fun f => f.hom b) key⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := c.app_surjective _ hV b
    exact ⟨_, congrArg (fun f => f.hom b) key.symm⟩

theorem isOpenImmersionEqSpec {U : M.X.Opens} {A : Subring F} (h : M.CommGroupTopologicalSpaceOpenData U A) : ∃ χ : Spec (.of A) ⟶ M.X,
    IsOpenImmersion χ ∧ Set.range χ = U ∧ Spec.map (CommRingCat.ofHom A.subtype) ≫ χ = mvPolynomialEqAeval M := by
  obtain ⟨hU, hη, hA, -⟩ := h
  rw [vMemLinearMap_2 M hη] at hA
  have hA := SetLike.coe_injective hA
  subst hA
  let e : Γ(M.X, U) ≅ .of (ev M hη).hom.range := (RingEquiv.ofBijective (ev M hη).hom.rangeRestrict
    ⟨fun a b h => injectiveInProof_241 M hη (congrArg Subtype.val h), (ev M hη).hom.rangeRestrict_surjective⟩).toCommRingCatIso
  refine ⟨Spec.map e.hom ≫ hU.fromSpec, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, (Spec.map e.hom).surjective.range_comp, hU.range_fromSpec]
  · rw [← Category.assoc, ← Spec.map_comp, ← aevalIdentity_82 M hU hη]
    rfl

end Arithmetic.FunctionFieldValuations.StalkSpecializesFromSpecStalkTheory
