import P.ExplicitAbelianVarieties.ThetaHeightBounds.SizeBound
import P.ExplicitAbelianVarieties.GoodReduction.NumberFieldDimCondition

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitAbelianVarieties

open IntermediateField CategoryTheory AlgebraicGeometry Limits

def RingHomAlgebraMapCondition : Prop :=
  ∀ (K : intermediateFieldInProof_5) (A : OverSpecGrpData K) (P : AlgebraMapCarrier_2 A), (∀ s : explicitBoundsDimCondition K,
  s • P = P) →
  ∃ Q : AdditiveOverSpecCarrier A (RingHom.id K), AdditiveOverSpecCarrier.toFunAdditive A (algebraMap K AlgebraicClosureCarrier) rfl Q = P

def NumberFieldDimCondition_14 : Prop :=
  ∀ g n : ℕ, n ≠ 0 → ∃ (K : intermediateFieldInProof_5) (_ : NumberField K) (A : OverSpecGrpData K),
  topologicalKrullDimUnbotD A = g ∧
  {P : AdditiveOverSpecCarrier A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

theorem fixSpec : RingHomAlgebraMapCondition := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of AlgebraicClosureCarrier)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top
    (P.specInProof_2 x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.specInProof_2 (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.specInProof_2 := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K AlgebraicClosureCarrier) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.overSpec_3)
  have mem (z : R) : a z ∈ K := zMemK K fun s => by
    have k : specInProof_5 (s.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) ≫ P.specInProof_2 = P.specInProof_2 :=
      congrArg AdditiveOverSpecCarrier.specInProof_2 (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of AlgebraicClosureCarrier => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), AdditiveOverSpecCarrier.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of AlgebraicClosureCarrier => f y) hab)))
  · change specInProof_5 (algebraMap K AlgebraicClosureCarrier) ≫ Spec.map c ≫ j = P.specInProof_2
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : OverSpecGrpData K)
    (i : L →+* R)

noncomputable def subalgebraInProof_59 : OverSpecGrpData L where
  X := (Over.pullback (specInProof_5 j)).obj A.X
  grp := ((Over.pullback (specInProof_5 j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (specInProof_5 j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (specInProof_5 j)))

theorem xIdentityIdentity_4 :
    ∃ u : AdditiveOverSpecCarrier A (i.comp j) ≃+ AdditiveOverSpecCarrier (subalgebraInProof_59 j A) i,
    ∀ P, (u P).specInProof_2 ≫ pullback.fst A.X.hom (specInProof_5 j) = P.specInProof_2 := by
  have comp : specInProof_5 (i.comp j) = specInProof_5 i ≫ specInProof_5 j := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : overSpec_6 i ⟶ (Over.pullback (specInProof_5 j)).obj (overSpec_6 (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (specInProof_5 i) ((Category.id_comp _).trans comp))
      (pullback.lift_snd ..)
  let u : AdditiveOverSpecCarrier A (i.comp j) →+ AdditiveOverSpecCarrier (subalgebraInProof_59 j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (specInProof_5 j)).map P.overSpec_3)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (specInProof_5 j)) P.overSpec_3
        Q.overSpec_3)).trans
        (MonObj.comp_mul (M := (subalgebraInProof_59 j A).X) ..)
  have fst (P) : (u P).specInProof_2 ≫ pullback.fst A.X.hom (specInProof_5 j) = P.specInProof_2 := by
    change (pullback.lift (𝟙 _) (specInProof_5 i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => AdditiveOverSpecCarrier.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.specInProof_2 ≫ pullback.fst A.X.hom (specInProof_5 j)) ?_),
      AdditiveOverSpecCarrier.ext (pullback.hom_ext (fst _) ((Over.w (AdditiveOverSpecCarrier.overSpec_3 _)).trans
        (Over.w Q.overSpec_3).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.specInProof_2 ≫ ·) pullback.condition).trans
    ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ specInProof_5 j) (Over.w Q.overSpec_3)).trans comp.symm

end

theorem encardEqDim {K : intermediateFieldInProof_5} (A : OverSpecGrpData K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : AlgebraMapCarrier_2 A | n • P = 0}.encard = (n ^ (2 * topologicalKrullDimUnbotD A) : ℕ) := by
  have e : {P : AlgebraMapCarrier_2 A | n • P = 0}.ncard = n ^ (2 * topologicalKrullDimUnbotD A) :=
    (explicitBoundsAbelianVariety K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem ringHomEqDim {K : intermediateFieldInProof_5} (A : OverSpecGrpData K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : AlgebraMapCarrier_2 A, n • P = 0 → ∀ s : explicitBoundsDimCondition K, s • P = P) :
    {P : AdditiveOverSpecCarrier A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * topologicalKrullDimUnbotD A) : ℕ) := by
  let f : AdditiveOverSpecCarrier A (RingHom.id K) →+ AlgebraMapCarrier_2 A :=
    AdditiveOverSpecCarrier.toFunAdditive A (algebraMap K AlgebraicClosureCarrier) rfl
  have inj : Function.Injective f :=
    injectiveInProof_10 ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K AlgebraicClosureCarrier) (algebraMap K AlgebraicClosureCarrier) rfl
  rw [← encardEqDim A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := fixSpec K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem grpProper_4 : NumberFieldDimCondition_14 := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := keyFiniteEmpty g
  obtain ⟨Z, hZImpl⟩ := pIdentity_5 (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (encardEqDim A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set AlgebraicClosureCarrier)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : intermediateFieldInProof_5 := K ⊔ adjoin ℚ (Z : Set AlgebraicClosureCarrier)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : AlgebraMapCarrier_2 A ≃+ AlgebraMapCarrier_2 (subalgebraInProof_59 j A), _ :=
    xIdentityIdentity_4 j A (algebraMap L AlgebraicClosureCarrier)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have statement_eq_proof_type : topologicalKrullDimUnbotD (subalgebraInProof_59 j A) = topologicalKrullDimUnbotD A := by
    have e := encardEqDim (subalgebraInProof_59 j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero,
        encardEqDim A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, subalgebraInProof_59 j A, statement_eq_proof_type,
    statement_eq_proof_type ▸ ringHomEqDim _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : specInProof_5 (s.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) ≫ P.specInProof_2 = P.specInProof_2 :=
    congrArg AdditiveOverSpecCarrier_2.specInProof_2
    (hZImpl ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine AdditiveOverSpecCarrier.ext (pullback.hom_ext ?_ ((Over.w (AdditiveOverSpecCarrier.overSpec_3 _)).trans
    (Over.w (AdditiveOverSpecCarrier.overSpec_3 _)).symm))
  exact ((Category.assoc (specInProof_5 (s.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier)) _ _).trans
    (congrArg (specInProof_5 (s.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

open CategoryTheory AlgebraicGeometry Limits

private theorem dimBound {F : Type} [Field F] (A : OverSpecGrpData F) {g : ℕ}
    (hg : topologicalKrullDim A.X.left ≤ g) : topologicalKrullDimUnbotD A ≤ g := by
  unfold topologicalKrullDimUnbotD
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem dimIdentity_18 {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : OverSpecGrpData F) :
    topologicalKrullDimUnbotD (subalgebraInProof_59 φ.toRingHom A) = topologicalKrullDimUnbotD A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (specInProof_5 φ.toRingHom) : Scheme) =
    topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (specInProof_5 φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem isOfFinAddOrderBound {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem ringHomBound_6 {F K : Type} [Field F] [Field K] (j : F →+* K)
    [Epi (specInProof_5 j)] (A : OverSpecGrpData F) :
    {P : AdditiveOverSpecCarrier A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : AdditiveOverSpecCarrier (subalgebraInProof_59 j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := xIdentityIdentity_4 j A (RingHom.id K)
  refine le_trans (isOfFinAddOrderBound
    (AdditiveOverSpecCarrier.toFunAdditive A (i := RingHom.id F) (i' :=
      (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => AdditiveOverSpecCarrier.ext ?_) (isOfFinAddOrderBound u.toAddMonoidHom u.injective)
  have k : specInProof_5 j ≫ P.specInProof_2 = specInProof_5 j ≫ Q.specInProof_2 :=
    congrArg AdditiveOverSpecCarrier.specInProof_2 e
  exact (cancel_epi _).1 k

private theorem ringHomLeToRingHom {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : OverSpecGrpData F) :
    {P : AdditiveOverSpecCarrier A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : AdditiveOverSpecCarrier (subalgebraInProof_59 φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder
        P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact ringHomBound_6 φ.toRingHom A

theorem NumberFieldFinrankCondition_37.ringHomLeT {g d t : ℕ} (h : NumberFieldFinrankCondition_37 g d t) (F : Type) [Field F]
    [NumberField F] (A : OverSpecGrpData F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : AdditiveOverSpecCarrier A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : intermediateFieldInProof_5, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicClosureCarrier).fieldRange,
      ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicClosureCarrier)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (ringHomLeToRingHom φ.toRingEquiv A).trans
    (h K _ hK ((dimIdentity_18 φ.toRingEquiv A).trans_le (dimBound A hg))).1

end ExplicitAbelianVarieties

end
