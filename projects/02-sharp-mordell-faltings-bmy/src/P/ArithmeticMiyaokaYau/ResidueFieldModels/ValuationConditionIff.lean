import P.ArithmeticMiyaokaYau.ResidueFieldModels.NG2
import P.ArithmeticMiyaokaYau.ResidueFieldModels.HpropHcountMap
import P.ArithmeticMiyaokaYau.ResidueFieldModels.IsDiscreteValuationRingHrest
import P.ArithmeticMiyaokaYau.ResidueFieldModels.GenericPointStalkSpecializes
import P.ArithmeticMiyaokaYau.NodalCharts.ReverseCondition

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct
open CategoryTheory germCondition

variable {F : Type} [Field F] {O : ValuationSubring F}

section

variable {𝒳 : Scheme.{0}} [IsIntegral 𝒳] {t : 𝒳 ⟶ Spec (.of O)}

theorem stalkMapFormallySmooth [IsDiscreteValuationRing O] {C : SmoothCurve F} {i : C.X ⟶ 𝒳}
    (h : IsPullback i C.hom t (spec O.subtype)) (y : 𝒳) (hy : ∀ a : O, (constants t a)⁻¹ ∈ localRing y) :
    (t.stalkMap y).hom.FormallySmooth := by
  obtain ⟨e, -, -, h3⟩ := rootArithmetic F C O 𝒳 t i h
  obtain ⟨x, rfl⟩ := h3 y hy
  have := rootArithmetic.algebraicGeometryIsOpenImmersion_2 O
  have hi : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip this
  have : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (i ≫ t) := h.w ▸ inferInstance
  refine (RingHom.FormallySmooth.respectsIso.cancel_right_isIso _ (i.stalkMap x)).1 ?_
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
  exact Scheme.Hom.mem_smoothLocus.1 (by rw [Scheme.Hom.smoothLocus_eq_top]; trivial)

theorem stalkMapFormallySmooth_3 (hS : ToLinearMapSmulEqZModAddRightData.ProjectiveVarietiesCondition_6) {U : 𝒳.Opens} {θ : Ω[𝒳.functionField⁄Base t]} (h : IsNodalChart t U θ)
    (h0 : θ ≠ 0) {y : 𝒳} (hy : y ∈ U) {b : 𝒳.functionField} (hb : b ∈ specialisesLeLogHeight U) {z : 𝒳.presheaf.stalk y}
    (e : D (Base t) _ b = algebraMap _ 𝒳.functionField z • θ) (hu : IsUnit z) : (t.stalkMap y).hom.FormallySmooth := by
  obtain ⟨V, hUV, g, hPowLeQ_3, hVa, hrestImpl⟩ := h
  let _ := (t.appLE V U hUV).hom.toAlgebra
  obtain ⟨δ, hNormLeD, -, hδ⟩ := hrestImpl
  obtain ⟨_, a, rfl⟩ := hb
  have : Nonempty U := ⟨⟨_, g⟩⟩
  have : IsDomain Γ(𝒳, U) := IsIntegral.component_integral U
  have e1 : z = 𝒳.presheaf.germ U y hy (δ a) := IsFractionRing.injective _ 𝒳.functionField
    ((smul_left_injective _ h0 (e.symm.trans (hδ a))).trans
      (Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 hy (δ a)).symm)
  let _ := 𝒳.presheaf.algebra_section_stalk ⟨y, hy⟩
  have hL := hPowLeQ_3.isLocalization_stalk ⟨y, hy⟩
  have n : δ a ∉ (hPowLeQ_3.primeIdealOf ⟨y, hy⟩).asIdeal :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (𝒳.presheaf.stalk y) _ (δ a)).1 (e1 ▸ hu)
  exact (formallySmooth_stalkMap_iff V hVa U hPowLeQ_3 hUV hy).2 ((hS _ _ δ hNormLeD (fun h => n (by simp [h])) _).2 ⟨a, n⟩)

theorem existsFunctionFieldBase {K : Type} [Field K] [Algebra F K] (e : 𝒳.functionField ≃+* K)
    (he1 : ∀ a : O, e (constants t a) = algebraMap F K a) (d : Derivation F K K) :
    ∃ L : Ω[𝒳.functionField⁄Base t] →ₗ[𝒳.functionField] 𝒳.functionField, ∀ f, L (D _ _ f) = e.symm (d (e f)) := by
  have kill : ∀ r : Base t, d (e (algebraMap (Base t) 𝒳.functionField r)) = 0 := by
    have hA : IsAffineOpen (⊤ : (Spec (.of O)).Opens) := isAffineOpen_top _
    let x0 : (⊤ : (Spec (.of O)).Opens) := ⟨t (genericPoint 𝒳), trivial⟩
    let _ := (Spec (.of O)).presheaf.algebra_section_stalk x0
    have hL := hA.isLocalization_stalk x0
    let ψ := (t.stalkMap (genericPoint 𝒳)).hom
    have hbase : ∀ c : Γ(Spec (.of O), ⊤),
        d (e (ψ (algebraMap Γ(Spec (.of O), ⊤) ((Spec (.of O)).presheaf.stalk x0) c))) = 0 := by
      intro c
      have h1 : ψ (algebraMap Γ(Spec (.of O), ⊤) ((Spec (.of O)).presheaf.stalk x0) c) =
          constants t ((Scheme.ΓSpecIso (.of O)).hom c) := by
        simp only [constants, CommRingCat.hom_comp, RingHom.comp_apply,
          CategoryTheory.Iso.hom_inv_id_apply]
        exact Scheme.Hom.germ_stalkMap_apply t ⊤ (genericPoint 𝒳) trivial c
      rw [h1, he1, Derivation.map_algebraMap]
    intro (r : (Spec (.of O)).presheaf.stalk x0)
    show d (e (ψ r)) = 0
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (hA.primeIdealOf x0).asIdeal.primeCompl r
    have hNeInProof :
        e (ψ (algebraMap Γ(Spec (.of O), ⊤) ((Spec (.of O)).presheaf.stalk x0) s)) ≠ 0 :=
      (((IsLocalization.map_units ((Spec (.of O)).presheaf.stalk x0) s).map ψ).map e).ne_zero
    refine isDiscreteValuationRingHrest.valueEqZero_165 d hNeInProof ?_ (hbase a) (hbase s)
    rw [← map_mul, ← map_mul]
    exact congrArg (fun w => e (ψ w)) hs
  let D' : Derivation (Base t) 𝒳.functionField 𝒳.functionField :=
    { toFun := fun f => e.symm (d (e f))
      map_add' := fun a b => by simp
      map_smul' := fun r f => by
        simp only [Algebra.smul_def, map_mul, Derivation.leibniz, kill, add_zero,
          RingHom.id_apply, RingEquiv.symm_apply_apply, Algebra.algebraMap_self,
          mul_zero]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by simp [Derivation.leibniz, smul_eq_mul] }
  exact ⟨D'.liftKaehlerDifferential, fun f => D'.liftKaehlerDifferential_comp_D f⟩

omit [IsIntegral 𝒳] in
theorem schemeIdentity {k : Type} [Field k] (p : Spec (.of k) ⟶ 𝒳) (a : O) : Scheme.stalkClosedPointTo p (ι t _ a) =
    ((Scheme.ΓSpecIso (.of O)).inv ≫ (p ≫ t).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom a := by
  change ((Scheme.ΓSpecIso (.of O)).inv ≫ t.appTop ≫ 𝒳.presheaf.germ ⊤ _ trivial ≫ Scheme.stalkClosedPointTo p).hom a = _
  rw [Scheme.stalkClosedPointTo]
  erw [Scheme.Hom.germ_stalkMap_assoc p ⊤ (closedPoint k) trivial, germ_stalkClosedPointIso_hom]
  rfl

end

set_option maxHeartbeats 800000 in
theorem valuationConditionIff (hK : CMFieldPropertiesCentreSmoothCurve) (hP : NumberFieldSmoothCurveCondition_24) (hS : ToLinearMapSmulEqZModAddRightData.ProjectiveVarietiesCondition_6) [NumberField F] [IsDiscreteValuationRing O]
    {C : SmoothCurve F} {μ : ℕ} {d : Derivation F C.field C.field} (hO : O ≠ ⊤) (hd : d ≠ 0) (hM : SchemeIsIntegralCondition_5 C O μ) :
    ∃ (n : ℕ) (B : Fin n → _) (θ : _), ChartMvPolynomialChartAtSourceData O d B θ ∧ LinearIndependentCondition_5 O d B θ μ := by
  obtain ⟨ν, 𝒳, _, t, i, m, U, ω, c, ⟨hprop, emptyInProof_10, logHeightInProof_8, -, -⟩, hch, k, _, o, r, N, p, s, a, hp, hs, ha, hl, hμ⟩ := hM
  obtain ⟨e, he, hPa⟩ := hP F C O 𝒳 t i hO emptyInProof_10 logHeightInProof_8
  choose B θ hB b1Impl b2Impl b3Impl using fun y => hPa d hd (U y) _ (hch y).2.1
  obtain ⟨L, hL⟩ := existsFunctionFieldBase e he d
  have sec : ∀ y b, b ∈ B y ↔ e.symm b ∈ specialisesLeLogHeight (U y) := fun y b => by
    rw [← SetLike.mem_coe, b1Impl]
    exact ⟨fun ⟨f, hf, h⟩ => by rwa [← h, RingEquiv.symm_apply_apply], fun h => ⟨_, h, e.apply_symm_apply b⟩⟩
  have hloc : ∀ x y, x ∈ U y → ∀ b ∈ B y, e.symm b ∈ localRing x := fun x y hx b hb =>
    ((hK.sections O 𝒳 t _ (evalNeZero_2 (hch y).2.1)).2.1 _).1 ((sec y b).1 hb) x hx
  have hθ : ∀ y, θ y = e (c y) * e (L ω) := fun y => by
    obtain ⟨b, hb, b0Impl⟩ : ∃ b ∈ B y, d b ≠ 0 := by
      by_contra! h
      have := (hB y).mvPolynomialEqEval
      refine hd (Derivation.ext fun z => ?_)
      obtain ⟨x, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := B y) z
      have finsuppStrictBound : algebraMap (B y) C.field w ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hw
      exact isDiscreteValuationRingHrest.valueEqZero_165 d finsuppStrictBound (div_mul_cancel₀ _ finsuppStrictBound) (h _ x.2) (h _ w.2)
    have := congrArg (fun x => e (L x)) (b3Impl y _ ((sec y b).1 hb))
    simp only [hL, map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] at this
    rw [div_mul_eq_mul_div, eq_div_iff (hB y).ne] at this
    exact mul_left_cancel₀ b0Impl this
  have hφ : ∀ j y, e (s j) * e (L ω) ^ 2 / θ y ^ 2 = e (s j / c y ^ 2) := fun j y => by
    have := right_ne_zero_of_mul (hθ y ▸ (hB y).ne)
    rw [hθ, map_div₀, map_pow, mul_pow, mul_div_mul_right _ _ (pow_ne_zero 2 this)]
  have hg : ∀ j y, e (s j / c y ^ 2) ∈ B y := fun j y => (sec y _).2 (by rw [RingEquiv.symm_apply_apply]; exact hs j y)
  have centre : ∀ W : ValuationSubring C.field, (∀ a : O, algebraMap F _ a ∈ W) →
      ∃ x, DominatesImpl (W.comap e.toRingHom) (localRing (X := 𝒳) x : Set 𝒳.functionField) ∧
        ∀ y, x ∈ U y → (B y : Set C.field) ⊆ W := fun W hW =>
    (hK.centre O 𝒳 t (W.comap e.toRingHom) fun a => show e (constants t a) ∈ W from he a ▸ hW a).exists.imp
      fun x hx => ⟨hx, fun y hy b hb => e.apply_symm_apply b ▸ hx.1 (hloc x y hy b hb)⟩
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace t
  obtain ⟨S₀, hCardIdentity_4⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x : 𝒳.Opens) : Set 𝒳))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, (hch x).1⟩)
  obtain ⟨n, pt, hptImpl⟩ : ∃ (n : ℕ) (pt : Fin n → 𝒳), ∀ x ∈ S₀ ∪ Finset.univ.image fun j => p j (closedPoint k),
      ∃ l, pt l = x := ⟨_, fun l => ((Finset.equivFin _).symm l).1, fun x hx => ⟨Finset.equivFin _ ⟨x, hx⟩, by simp⟩⟩
  choose κ hκ using fun j => hptImpl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hU : ∀ j, p j (closedPoint k) ∈ U (pt (κ j)) := fun j => by rw [hκ]; exact (hch _).1
  have inj := fun x : 𝒳 => IsFractionRing.injective (𝒳.presheaf.stalk x) 𝒳.functionField
  choose ψ hψ using fun j => existsArithmeticScheme (e.symm.toRingHom.comp (B (pt (κ j))).val.toRingHom) _ (inj (p j (closedPoint k)))
    fun b => hloc _ _ (hU j) _ b.2
  replace hψ : ∀ j b, algebraMap _ 𝒳.functionField (ψ j b) = e.symm b := hψ
  have hPowerSeriesEqCoeff : ∀ j a, ψ j (algebraMap O _ a) = ι t _ a := fun j a => inj _ (by
    rw [hψ, algebraMapIdentity_52, RingEquiv.symm_apply_eq, he]; rfl)
  have un : ∀ j z, (Scheme.stalkClosedPointTo (p j)).hom z ≠ 0 → IsUnit z := fun j z h =>
    (isUnit_map_iff (Scheme.stalkClosedPointTo (p j)).hom z).1 h.isUnit
  refine ⟨n, fun l => B (pt l), fun l => θ (pt l), ⟨fun l => hB _, fun W hW => ?_⟩, k, inferInstance, r, N,
    fun j => ((Scheme.stalkClosedPointTo (p j)).hom.comp (ψ j)).comp (Pi.evalRingHom (fun l => B (pt l)) (κ j)), _,
    ((Scheme.ΓSpecIso (.of O)).inv ≫ o.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom, fun j => e (s j) * e (L ω) ^ 2,
    fun j l => ⟨_, hg j _⟩, ⟨fun j a => ?_, fun j => ⟨fun a h => by_contra fun hu => (hp j).2 ?_⟩, fun j f hf => ?_,
      fun j => ?_⟩, fun j W hW => ?_, fun j l => (hφ j _).symm, ?_, hμ⟩
  · obtain ⟨x, -, hx⟩ := centre W fun a => (hW a).2 a.2
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hCardIdentity_4 (Set.mem_univ x))
    obtain ⟨l, rfl⟩ := hptImpl y (Finset.mem_union_left _ hy)
    exact ⟨l, hx _ hxy⟩
  · rw [← (hp j).1, ← schemeIdentity, ← hPowerSeriesEqCoeff]
    rfl
  · rw [← (hp j).1, ← schemeIdentity] at h
    refine stalkMapFormallySmooth logHeightInProof_8 _ fun b => ?_
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨q, hq⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb hπ
    have h1 : π ∣ a := Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ hu)
    obtain ⟨u, hu⟩ := (isUnit_of_dvd_unit (map_dvd (ι t (p j (closedPoint k))) (hq.dvd.trans (pow_dvd_pow_of_dvd h1 q)))
      (by rw [map_pow]; exact (un j _ h.ne_zero).pow q)).exists_left_inv
    exact ⟨u, eq_inv_of_mul_eq_one_left (by rw [← algebraMapIdentity_52, ← map_mul, hu, map_one])⟩
  · refine (Ideal.span_le (I := RingHom.ker ((Scheme.stalkClosedPointTo (p j)).hom.comp (ψ j)))).2 ?_
      ((Ideal.mem_pi _ _).1 hf (κ j))
    rintro g ⟨b, hb, hb'⟩
    refine by_contra fun h => (hp j).2 (stalkMapFormallySmooth_3 hS (hch _).2.1 (fun h => (hB (pt (κ j))).ne ?_) (hU j)
      ((sec _ b).1 hb) ?_ (un j _ h))
    · rw [hθ, ← map_mul, ← smul_eq_mul, ← map_smul, h, map_zero, map_zero]
    · rw [b3Impl _ _ ((sec _ b).1 hb), hψ, RingEquiv.apply_symm_apply, hb']
  · have polynomialMvPolynomial : PolynomialVleftCondition t (U (pt (κ j))) (c (pt (κ j)) • ω) (p j (closedPoint k)) (m (p j (closedPoint k))) := by
      rw [hκ]; exact (hch _).2.2
    refine polynomialMvPolynomial.imp_right fun h a f h0 hJImpl => h a ?_
    obtain ⟨u, hu⟩ := (un j _ h0).exists_left_inv
    replace hu : u * ψ j (f (κ j)) = 1 := hu
    have e1 : constants t a = algebraMap _ 𝒳.functionField u * e.symm ((a • f) (κ j)) := by
      have e2 : ψ j ((a • f) (κ j)) = ι t _ a * ψ j (f (κ j)) :=
        hPowerSeriesEqCoeff j a ▸ (congrArg (ψ j) (Algebra.smul_def a (f (κ j)))).trans (map_mul _ _ _)
      rw [← hψ, ← map_mul, e2, mul_left_comm, hu, mul_one, algebraMapIdentity_52]
    refine e1 ▸ submoduleIdentity_11 _ (e.symm.toRingHom.comp (B (pt (κ j))).val.toRingHom)
      (fun r => hloc _ _ (hU j) _ r.2) _ ?_ ((Ideal.mem_pi _ _).1 hJImpl _) ⟨u, rfl⟩
    rintro g ⟨b, b1Impl, b2Impl⟩
    refine Submodule.subset_span ⟨_, (sec _ b).1 b1Impl, (b3Impl _ _ ((sec _ b).1 b1Impl)).trans ?_⟩
    rw [RingEquiv.apply_symm_apply, ← b2Impl]
    rfl
  · obtain ⟨x, hx, hx'⟩ := centre W fun a => hW a
    refine (b2Impl x x (hch x).1 (stalkMapFormallySmooth logHeightInProof_8 x fun a => ?_)).elim fun b ⟨hb, h0, _, h2⟩ => ?_
    swap
    · have h3 : e (e.symm (d (e b) / θ x))⁻¹ ∈ W := hx.1 h2
      rw [map_inv₀, RingEquiv.apply_symm_apply] at h3
      have h4 := (div_ne_zero_iff.1 ((map_ne_zero _).1 h0))
      refine ⟨e b, hx' x (hch x).1 ((sec x _).2 (by rwa [RingEquiv.symm_apply_apply])), _,
        mul_mem (hx' x (hch x).1 (hg j x)) (pow_mem h3 2), ?_⟩
      rw [← hφ]
      field_simp [h4.1, h4.2]
    · rcases eq_or_ne (constants t a) 0 with h | h
      · simp [h]
      have m1 : constants t a ∈ localRing x := ⟨_, algebraMapIdentity_52 t x a⟩
      refine hx.2 _ m1 (valuationEqOne_10 _ (hx.1 m1) (show e (constants t a)⁻¹ ∈ W from ?_) h)
      rw [map_inv₀, he, ← map_inv₀]
      exact hW _
  · convert hl using 3 with j l
    obtain ⟨z, z1Impl, z2Impl⟩ := ha j l
    refine (congrArg (Scheme.stalkClosedPointTo (p j)).hom (inj _ ?_)).trans z2Impl
    rw [z1Impl]
    exact (hψ j _).trans (by rw [← hκ]; exact e.symm_apply_apply _)

end Arithmetic.Parshin.SlopeInequality
