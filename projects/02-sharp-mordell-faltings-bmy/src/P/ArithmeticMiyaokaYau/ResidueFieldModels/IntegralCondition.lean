import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ExistsMatrixTrace
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ExistsMatrixTrace
import P.ArithmeticMiyaokaYau.ResidueFieldModels.IsDiscreteValuationRingHrest
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ClosedCondition2
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ClosedCondition

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurve TopologicalSpace
open scoped TensorProduct

open integralCondition in
theorem integralCondition : IntegralCondition_3 := by
  intro evalEqPow hI E A _ _ _ _ _ _ C _ _ 𝒳 t i hM d hd U δ' h hch
  obtain ⟨_, e, hg, hc, hr, hloc, hrange⟩ := hI E A C 𝒳 t i hM
  have := hM.proper
  have hη : genericPoint 𝒳 ∈ U := hg ▸ h
  obtain ⟨V, hUV, hU, hV, δ, hLe_2, hNormLeD, hPowBound_86⟩ := hch
  let := (t.appLE V U hUV).hom.toAlgebra
  have hUne : Nonempty U := ⟨⟨_, hη⟩⟩
  let : Algebra A Γ(𝒳, U) := (existsMatrixTrace t U).toAlgebra
  let γ : Γ(𝒳, U) →+* C.field := restrictImpl C i U h
  have hγ : ∀ a, e (𝒳.presheaf.germ U _ hη a) = γ a := hr U hη h
  have hInjectiveEqGermInjectiveOfIs : Function.Injective γ := fun a b hab =>
    germ_injective_of_isIntegral 𝒳 _ hη (e.injective (by rw [hγ, hγ, hab]))
  have hAlgebraMapIdentity_128 : ∀ a : A, γ (existsMatrixTrace t U a) = algebraMap A C.field a := fun a => by
    rw [← hγ, ← hc]
    exact congrArg e (presheafEqConstants t U hη a)
  let ψ : Γ(𝒳, U) →ₐ[A] C.field := { γ with commutes' := hAlgebraMapIdentity_128 }
  have hBotIdentity : ∀ a, γ a ∈ ψ.range := fun a => ⟨a, rfl⟩
  obtain ⟨hS1, hS2, hPowEqPowLePowRight_23⟩ := evalEqPow.sections A 𝒳 t U hη
  obtain ⟨frameInProof_2, mvPolynomialInProof_11⟩ := hPowEqPowLePowRight_23 hU
  obtain ⟨-, eL, hELeL⟩ := evalEqPow.fieldInProof_4 E C
  have presheafInProof_2 := (evalEqPow.integralInProof_3 𝒳).2.2 U hη
  have hMulLeJ : ∀ a : A, e (constants t a) = algebraMap E C.field (algebraMap A E a) := fun a => by
    rw [hc, IsScalarTower.algebraMap_apply A E C.field]
  have hcneImpl : ∀ a : A, a ≠ 0 → constants t a ≠ 0 := fun a ha h0 => by
    have := hMulLeJ a
    rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap E C.field).injective,
      map_eq_zero_iff _ (IsFractionRing.injective A E)] at this
    exact ha this
  have hmem : ∀ x f, f ∈ (eL x).1 ↔ e.symm f ∈ localRing (i x) := fun x f => by
    rw [← hloc x, e.apply_symm_apply]
    show f ∈ (eL x).1.toSubring ↔ _
    rw [(hELeL x).1]
  have hordle : ∀ x, i x ∈ U → (ψ.range : Set C.field) ⊆ (eL x).1 := fun x hx b hb => by
    obtain ⟨s, rfl⟩ := hb
    refine (hmem x _).mpr ?_
    change e.symm (γ s) ∈ _
    rw [← hγ, e.symm_apply_apply]
    exact (presheafInProof_2 s _ hx).1
  have hValuationIdentity : IsFractionRing ψ.range C.field := by
    have : FaithfulSMul ψ.range C.field :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    have hfr := functionField_isFractionRing_of_isAffineOpen 𝒳 U hU
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := Γ(𝒳, U)) (e.symm z)
    refine ⟨ψ.rangeRestrict a, ψ.rangeRestrict b, ?_⟩
    have : z = e (e.symm z) := (e.apply_symm_apply z).symm
    rw [this, ← hab, map_div₀]
    exact congrArg₂ (· / ·) (hγ a) (hγ b)
  obtain ⟨θ, hφ⟩ := valuationEqAlgebraMap evalEqPow.cramer δ hNormLeD hPowBound_86 γ hInjectiveEqGermInjectiveOfIs (fun a => d (γ a)) (fun a b => by simp)
    (fun a b => by rw [map_mul, Derivation.leibniz]) (fun a => by
      obtain ⟨r, hr⟩ := algebraMapIdentity U t hUV hη a
      obtain ⟨x, y, hxy⟩ := algebraMapEqConstants t r
      have : γ (algebraMap _ _ a) = algebraMap E C.field (algebraMap A E x / algebraMap A E y) := by
        rw [← hγ, map_div₀, ← hMulLeJ, ← hMulLeJ, ← map_div₀, ← hxy]
        exact congrArg e hr
      rw [this, Derivation.map_algebraMap])
  simp only [smul_eq_mul] at hφ
  have hPresheaf : ¬ ∀ a, d (γ a) = 0 := by
    intro h
    apply hd
    ext z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := ψ.range) z
    rw [Derivation.zero_apply]
    have hy0 : algebraMap ψ.range C.field y ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := y.2
    refine Scheme.isDiscreteValuationRingHrest.valueEqZero_165 d hy0 (div_mul_cancel₀ _ hy0) ?_ ?_
    · show d (x : C.field) = 0
      rw [← ha]; exact h a
    · show d (y : C.field) = 0
      rw [← hb]; exact h b
  have hNNRealDistinct : θ ≠ 0 := fun h0 => hPresheaf fun a => by rw [hφ a, h0, mul_zero]
  have hex : ∃ b, γ (δ b) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hPresheaf fun a => by rw [hφ a, hc a, zero_mul]
  have matrixCondition_91 : ∀ a ∈ ψ.range, d a / θ ∈ ψ.range := by
    rintro _ ⟨x, rfl⟩
    change d (γ x) / θ ∈ _
    rw [hφ x, mul_div_cancel_right₀ _ hNNRealDistinct]
    exact hBotIdentity _
  have hft : Algebra.FiniteType Γ(Spec (.of A), V) Γ(𝒳, U) := by
    obtain ⟨n, P, -⟩ := hNormLeD
    exact P.toGenerators.finiteType
  have hRangeInclusion : ∀ W : ValuationSubring C.field, SmoothCurve.Over E W → (ψ.range : Set C.field) ⊆ W →
      ∃ x, i x ∈ U ∧ ∀ z, z ∈ W ↔ e.symm z ∈ localRing (i x) := by
    intro W hW hBMemW
    let W' : ValuationSubring 𝒳.functionField := W.comap e.toRingHom
    have hIsReducedOfIsOpenImmersion : specialisesLeLogHeight U ⊆ W' := by
      rintro _ ⟨_, s, rfl⟩
      show e _ ∈ W
      rw [hγ]
      exact hBMemW (hBotIdentity s)
    obtain ⟨y, hyU, hMvPolynomial_37, hdom2⟩ := mvPolynomialInProof_11 W' hIsReducedOfIsOpenImmersion
    have hyr : y ∈ Set.range i := (hrange y).mpr ((Submodule.eq_bot_iff _).mpr fun a hay => by
      by_contra ha
      refine (basicOpenIffAsIdeal t U a y hyU).mp ((presheafInProof_2 _ y hyU).2.mp ?_) hay
      erw [presheafEqConstants t U hη a]
      refine ⟨hcneImpl a ha, (hS2 _).mp (hS1 a) y hyU, ?_⟩
      apply hdom2 _ ((hS2 _).mp (hS1 a) y hyU)
      rw [Scheme.hrangeToAlgebra.valuationEqOne_11 W' (hcneImpl a ha)]
      constructor
      · show e (constants t a) ∈ W
        rw [hMulLeJ]; exact hW _
      · show e (constants t a)⁻¹ ∈ W
        rw [map_inv₀, hMulLeJ, ← map_inv₀]; exact hW _)
    obtain ⟨x, rfl⟩ := hyr
    have hVW : ∀ f ∈ (eL x).1, f ∈ W := fun f hf => by
      have := hMvPolynomial_37 ((hmem x f).mp hf)
      simpa [W'] using this
    refine ⟨x, hyU, fun z => ⟨fun hz => (hmem x z).mp ?_, fun hz => hVW z ((hmem x z).mpr hz)⟩⟩
    rcases (eL x).1.mem_or_inv_mem z with h | h
    · exact h
    by_cases hz0Impl : z = 0
    · rw [hz0Impl]; exact zero_mem _
    have hvImpl : W'.valuation (e.symm z⁻¹) = 1 := by
      rw [Scheme.hrangeToAlgebra.valuationEqOne_11 W' (by simpa using hz0Impl)]
      constructor
      · show e (e.symm z⁻¹) ∈ W
        simpa using hVW _ h
      · show e (e.symm z⁻¹)⁻¹ ∈ W
        simpa using hz
    have := hdom2 _ ((hmem x _).mp h) hvImpl
    rw [hmem]; simpa using this
  refine ⟨ψ.range, θ, rfl, ⟨hNNRealDistinct, ?_, hValuationIdentity, ?_, matrixCondition_91, ?_, ?_, ?_, ?_⟩, fun a => hLe_2 a ▸ hφ a⟩
  · have : Algebra.FiniteType A Γ(𝒳, U) := RingHom.finiteType_algebraMap.mp (finiteTypeInProof_2 t U hU)
    exact Algebra.FiniteType.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  · intro k _ _
    have h6Impl := letIInProof_18 t U hM.reduced hU k
    let E : k ⊗[A] ψ.range ≃ₐ[A] Γ(𝒳, U) ⊗[A] k :=
      (Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.ofInjective ψ hInjectiveEqGermInjectiveOfIs).symm).trans
        (Algebra.TensorProduct.comm A k Γ(𝒳, U))
    exact isReduced_of_injective E.toAlgHom E.injective
  · intro W hW
    obtain ⟨u, hu1, hu2, hu3⟩ :=
      Scheme.closedCondition_6 evalEqPow.toCMFieldPropertiesCentreSmoothCurve _ _ _ δ γ hft hPowBound_86 hex hInjectiveEqGermInjectiveOfIs W (fun b => hW (hBotIdentity b))
    refine ⟨γ u / γ (δ u), hu3, γ u, ?_⟩
    rw [hφ u]
    field_simp
  · intro z hz
    by_contra hn
    let I : Ideal Γ(𝒳, U) :=
      { carrier := {b | γ b * z ∈ ψ.range}
        add_mem' := fun {a b} ha hb => by
          show γ (a + b) * z ∈ ψ.range
          rw [map_add, add_mul]
          exact add_mem ha hb
        zero_mem' := by
          show γ 0 * z ∈ ψ.range
          rw [map_zero, zero_mul]
          exact zero_mem _
        smul_mem' := fun c a ha => by
          show γ (c * a) * z ∈ ψ.range
          rw [map_mul, mul_assoc]
          exact mul_mem (hBotIdentity c) ha }
    obtain ⟨p, hp, hIp, hpd⟩ := I.exists_le_prime_disjoint ((nonZeroDivisors A).map (existsMatrixTrace t U)) (by
      rw [Set.disjoint_left]
      rintro _ hb ⟨c, hc, rfl⟩
      refine hn ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
      rw [Algebra.smul_def, ← hAlgebraMapIdentity_128]
      exact hb)
    let y : 𝒳 := hU.fromSpec (⟨p, hp⟩ : PrimeSpectrum Γ(𝒳, U))
    have hyU : y ∈ U := by
      have : y ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
      rwa [hU.range_fromSpec] at this
    have hyb : ∀ s : Γ(𝒳, U), y ∈ 𝒳.basicOpen s ↔ s ∉ p := fun s => by
      change (⟨p, hp⟩ : PrimeSpectrum Γ(𝒳, U)) ∈ hU.fromSpec ⁻¹ᵁ 𝒳.basicOpen s ↔ _
      rw [hU.fromSpec_preimage_basicOpen]
      rfl
    obtain ⟨x, hx⟩ := (hrange y).mpr ((Submodule.eq_bot_iff _).mpr fun a hay => by
      by_contra ha
      refine (basicOpenIffAsIdeal t U a y hyU).mp ((hyb _).mpr fun hap => ?_) hay
      exact Set.disjoint_left.mp hpd hap ⟨a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩)
    have hzx := (hmem x z).mp (hz _ (eL x).2 (hordle x (hx ▸ hyU)))
    rw [hx] at hzx
    obtain ⟨_, ⟨_, s, rfl⟩, hs0, hLeSupRightIdentity, _, b, hb⟩ := frameInProof_2 y hyU _ hzx
    refine (hyb s).mp ((presheafInProof_2 s y hyU).2.mp ⟨hs0, (presheafInProof_2 s y hyU).1, hLeSupRightIdentity⟩) (hIp ⟨b, ?_⟩)
    change γ b = γ s * z
    rw [← hγ, ← hγ, hb, map_mul, e.apply_symm_apply]
  · intro W aevalSubalgebraCoe_2 hW z hz
    obtain ⟨x, hx, hWx⟩ := hRangeInclusion W aevalSubalgebraCoe_2 hW
    obtain ⟨_, ⟨_, s, rfl⟩, hs0, hLeSupRightIdentity, _, b, hb⟩ := frameInProof_2 _ hx _ ((hWx z).mp hz)
    have hb' : γ b = γ s * z := by rw [← hγ, ← hγ, hb, map_mul, e.apply_symm_apply]
    have hs0Impl : γ s ≠ 0 := by rw [← hγ]; simpa using hs0
    have hsi : (γ s)⁻¹ ∈ W := by rw [hWx, ← hγ]; simpa using hLeSupRightIdentity
    have h1 : d (γ s * z) / θ ∈ W := hW (matrixCondition_91 _ (hb' ▸ hBotIdentity b))
    have h2 : d (γ s) / θ ∈ W := hW (matrixCondition_91 _ (hBotIdentity s))
    have heq : d z / θ = (γ s)⁻¹ * (d (γ s * z) / θ - z * (d (γ s) / θ)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [heq]
    exact mul_mem hsi (sub_mem h1 (mul_mem hz h2))
  · intro W aevalSubalgebraCoe_2 hW
    obtain ⟨x, hx, hWx⟩ := hRangeInclusion W aevalSubalgebraCoe_2 hW
    have hsmImpl_2 := (formallySmooth_stalkMap_iff V hV U hU hUV hx).mp (algebraMapLocalization C hM.fibre x)
    have : IsDomain Γ(𝒳, U) := IsIntegral.component_integral U
    have hMvPolynomialDistinct_6 : δ ≠ 0 := by
      rintro rfl
      obtain ⟨b, hb⟩ := hex
      exact hb (by simp)
    obtain ⟨b, hb⟩ := Scheme.closedCondition_5 evalEqPow.toCMFieldPropertiesCentreSmoothCurve _ _ δ hNormLeD hMvPolynomialDistinct_6 (hU.primeIdealOf ⟨_, hx⟩).asIdeal hsmImpl_2
    have hbo : i x ∈ 𝒳.basicOpen (δ b) := by
      rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen] at hb
      have hb' : hU.fromSpec (hU.primeIdealOf ⟨_, hx⟩) ∈ 𝒳.basicOpen (δ b) := hb
      rwa [hU.fromSpec_primeIdealOf] at hb'
    obtain ⟨h0, -, hinv⟩ := (presheafInProof_2 _ _ hx).2.mpr hbo
    have h0Impl : γ (δ b) ≠ 0 := by rw [← hγ]; simpa using h0
    refine ⟨γ b, hBotIdentity b, by rw [hφ]; exact mul_ne_zero h0Impl hNNRealDistinct, ?_⟩
    have : θ / d (γ b) = (γ (δ b))⁻¹ := by rw [hφ]; field_simp
    rw [this, hWx, ← hγ]
    simpa using hinv

end Arithmetic.Parshin.SchemeSetting
