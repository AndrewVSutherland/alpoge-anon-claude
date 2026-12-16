import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace mapZero_3

open TensorProduct

theorem injectiveIdentity_2 {k A κ L : Type} [Field k] [CommRing A] [Algebra k A] [Field κ] [Field L]
    [Algebra κ L] (C : Subalgebra κ L) [Algebra.FormallySmooth κ C] (σ : k →+* κ)
    (hσ : Function.Bijective σ) (Ψ : A →+* L) (hΨ : Function.Injective Ψ)
    (hC : ∀ y, y ∈ C ↔ ∃ a, Ψ a = y)
    (hcomm : ∀ x, Ψ (algebraMap k A x) = algebraMap κ L (σ x)) :
    Algebra.FormallySmooth k A := by
  let adjoinRootRingEquiv : k ≃+* κ := RingEquiv.ofBijective σ hσ
  let codRestrictToSubsemiring : A →+* C := Ψ.codRestrict C.toSubsemiring (fun a => (hC _).2 ⟨a, rfl⟩)
  have hCardEqBy_22 : Function.Bijective codRestrictToSubsemiring := by
    refine ⟨fun a b h => hΨ (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨a, ha⟩ := (hC y).1 y.2
    exact ⟨a, Subtype.ext ha⟩
  let τ : A ≃+* C := RingEquiv.ofBijective codRestrictToSubsemiring hCardEqBy_22
  let : Algebra k κ := σ.toAlgebra
  let : Algebra k C := ((algebraMap κ C).comp σ).toAlgebra
  have : IsScalarTower k κ C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallySmooth k κ :=
    Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := adjoinRootRingEquiv) (fun x => rfl))
  have : Algebra.FormallySmooth k C := Algebra.FormallySmooth.comp k κ C
  refine Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := τ.symm) (fun x => ?_))
  rw [RingEquiv.symm_apply_eq]
  exact Subtype.ext (hcomm x).symm

theorem detLogIff {O B k' L' : Type} [CommRing O] [CommRing B] [Algebra O B] (I : Ideal O)
    [I.IsPrime] [Field k'] [Field L'] [Algebra k' L'] (C : Subalgebra k' L')
    [Algebra.FormallySmooth k' C] (f : O →+* k') (hf₁ : ∀ a ∈ I, f a = 0)
    (hf₂ : ∀ a ∉ I, f a ≠ 0) (hfsImpl : ∀ y : k', ∃ a b, b ∉ I ∧ f a = y * f b)
    (matrixMvPolynomial_41 : B →+* L') (algebraMapInProof_171 : ∀ a, matrixMvPolynomial_41 (algebraMap O B a) = algebraMap k' L' (f a))
    (hinImpl : ∀ b, matrixMvPolynomial_41 b ∈ C) (hon : ∀ y ∈ C, ∃ r ∉ I, ∃ b, matrixMvPolynomial_41 b = algebraMap k' L' (f r) * y)
    (hkerImpl : ∀ b, matrixMvPolynomial_41 b = 0 → (1 : I.ResidueField) ⊗ₜ[O] b = 0) :
    Algebra.FormallySmooth I.ResidueField (I.Fiber B) := by
  have h1 : I ≤ RingHom.ker f := fun a ha => hf₁ a ha
  have h2 : I.primeCompl ≤ (IsUnit.submonoid k').comap f := fun a ha =>
    (isUnit_iff_ne_zero.2 (hf₂ a ha))
  let σ : I.ResidueField →+* k' := Ideal.ResidueField.lift I f h1 h2
  have hAdjoinRootIdentity : ∀ a, σ (algebraMap O I.ResidueField a) = f a := fun a =>
    Ideal.ResidueField.lift_algebraMap I f h1 h2 a
  let : Algebra O L' := ((algebraMap k' L').comp f).toAlgebra
  have hsmImpl : ∀ (a : O) (z : L'), a • z = algebraMap k' L' (f a) * z := fun a z => by
    rw [Algebra.smul_def]; rfl
  let f1 : I.ResidueField →ₐ[O] L' :=
    { toRingHom := (algebraMap k' L').comp σ
      commutes' := fun a => by simp [hAdjoinRootIdentity]; rfl }
  let f2 : B →ₐ[O] L' := { toRingHom := matrixMvPolynomial_41, commutes' := fun a => (algebraMapInProof_171 a).trans rfl }
  let Ψ : I.Fiber B →ₐ[O] L' := Algebra.TensorProduct.lift f1 f2 (fun _ _ => .all _ _)
  have hAddEqBy_13 : ∀ s, Ψ (1 ⊗ₜ s) = matrixMvPolynomial_41 s := fun s => by simp [Ψ, f1, f2]
  have hr0 : ∀ r ∉ I, algebraMap O I.ResidueField r ≠ 0 := fun r hr h =>
    hr (Ideal.algebraMap_residueField_eq_zero.1 h)
  have hsmulImpl : ∀ (r : O) (x : I.Fiber B), r • x = algebraMap O I.ResidueField r • x :=
    fun r x => (algebraMap_smul I.ResidueField r x).symm
  refine injectiveIdentity_2 C σ ⟨σ.injective, fun y => ?_⟩ Ψ.toRingHom ?_ ?_ ?_
  · obtain ⟨a, b, hb, e⟩ := hfsImpl y
    refine ⟨algebraMap O I.ResidueField a * (algebraMap O I.ResidueField b)⁻¹, ?_⟩
    rw [map_mul, map_inv₀, hAdjoinRootIdentity, hAdjoinRootIdentity, e, mul_inv_cancel_right₀ (hf₂ b hb)]
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, hr, s, e⟩ := Ideal.Fiber.exists_smul_eq_one_tmul I x
    have : matrixMvPolynomial_41 s = 0 := by
      rw [← hAddEqBy_13, ← e]
      change Ψ (r • x) = 0
      rw [map_smul]; change r • Ψ x = 0; rw [show Ψ x = 0 from hx, smul_zero]
    have h0 := hkerImpl s this
    rw [← e, hsmulImpl] at h0
    exact (smul_eq_zero.1 h0).resolve_left (hr0 r hr)
  · intro y
    constructor
    · intro hy
      obtain ⟨r, hr, b, e⟩ := hon y hy
      refine ⟨(algebraMap O I.ResidueField r)⁻¹ ⊗ₜ b, ?_⟩
      change Ψ _ = y
      simp only [Ψ, Algebra.TensorProduct.lift_tmul]
      change algebraMap k' L' (σ _) * matrixMvPolynomial_41 b = y
      rw [e, map_inv₀, hAdjoinRootIdentity, map_inv₀, ← mul_assoc, inv_mul_cancel₀, one_mul]
      exact (map_ne_zero _).2 (hf₂ r hr)
    · rintro ⟨x, rfl⟩
      obtain ⟨r, hr, s, e⟩ := Ideal.Fiber.exists_smul_eq_one_tmul I x
      have h3 : algebraMap k' L' (f r) * Ψ x = matrixMvPolynomial_41 s := by
        rw [← hAddEqBy_13, ← e, map_smul, hsmImpl]
      have h4 : Ψ x = algebraMap k' L' (f r)⁻¹ * matrixMvPolynomial_41 s := by
        rw [← h3, map_inv₀, ← mul_assoc, inv_mul_cancel₀, one_mul]
        exact (map_ne_zero _).2 (hf₂ r hr)
      change Ψ x ∈ C
      rw [h4]
      exact C.mul_mem (C.algebraMap_mem _) (hinImpl s)
  · intro x
    change Ψ (x ⊗ₜ 1) = _
    simp only [Ψ, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl



theorem valuationIffCoeff {K : Type} [Field K] (V : ValuationSubring K) (x : V) :
    IsUnit x ↔ (x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ V := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have h : (x : K) * (y : K) = 1 := congrArg Subtype.val hy
    refine ⟨left_ne_zero_of_mul_eq_one h, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h]
    exact y.2
  · rintro ⟨hx, hi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩

open IntermediateField Module IsLocalRing in
theorem sMemEval (hB : IndependentGeneratorDimensionData) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (g : ℕ) (w : NumberField.FinitePlace F) (O : ValuationSubring F) (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hg : AlgebraMapRangeCondition F K g) (V : ValuationSubring K) (κ L : Type) [Field κ] [Field L]
    [Algebra κ L] (ρ : V →+* L) (φ : V) (hV : ∀ a, algebraMap F K a ∈ V ↔ w a ≤ 1)
    (hρ : Function.Surjective ρ)
    (hc : ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range)
    (hGLeSize : AlgebraMapRangeCondition κ L g) (hr : ρ φ ∉ (algebraMap κ L).range)
    (hd : finrank κ⟮ρ φ⟯ L = finrank F⟮φ.1⟯ K) :
    Algebra.Smooth O (existsCharZeroIsAlgClosed_2 O φ.1) ∧
      Module.Finite (Algebra.adjoin O {φ.1}) (integralClosure (Algebra.adjoin O {φ.1}) K) := by
  let D : Field.NumberFieldFinrankCondition F K g := ⟨w, O.toSubring, V, κ, L, ρ, φ, fun a => ⟨hO a, hV a⟩, hρ,
    hc, ⟨hg, hGLeSize⟩, ⟨hr, hd⟩⟩
  obtain ⟨hfin, hzeroImpl, hvalImpl, hint⟩ := hB.regular F K g D
  obtain ⟨hFiber_2, hiff⟩ := hint φ.1 (by simp [D])
  have carrierInProof_18 := hB.gEqInl F K g D
  refine ⟨?_, hFiber_2⟩
  have hBotIdentity : ∀ x : K, x ∈ existsCharZeroIsAlgClosed_2 O φ.1 ↔ x ∈ V ∧ x ∈ existsCharZeroIsAlgClosed_2 F φ.1 := fun x => hiff x
  obtain ⟨⟨isDiscreteValuationRingComap_4, -⟩, -⟩ := hB.dimensionInProof_15 F K w O ∅ g hO
  have hφc : φ.1 ∉ (algebraMap F K).range := fun h => hr (by
    have : ρ φ ∈ ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨φ, h, rfl⟩
    rw [hc] at this; exact this)
  obtain ⟨htrImpl, hfd, -⟩ := hg.2 φ.1 hφc
  have hHouseEqHouseIntCast : TranscendentalFiniteDimensional F K := ⟨φ.1, htrImpl, hfd⟩
  have modMonomialInProof : Algebra.FormallySmooth F (existsCharZeroIsAlgClosed_2 F φ.1) :=
    ((hB.dimensionInProof_17 F K hHouseEqHouseIntCast _ (hB.dimensionInProof_4 F K hHouseEqHouseIntCast φ.1 htrImpl).1.1).1).formallySmooth
  obtain ⟨hFiber_3, hFiber, -⟩ := hGLeSize.2 (ρ φ) hr
  have hCoeffEqCoeffMap : TranscendentalFiniteDimensional κ L := ⟨ρ φ, hFiber_3, hFiber⟩
  have : Finite κ := hfin
  have hSLImpl : Algebra.FormallySmooth κ (existsCharZeroIsAlgClosed_2 κ (ρ φ)) :=
    ((hB.dimensionInProof_17 κ L hCoeffEqCoeffMap _ (hB.dimensionInProof_4 κ L hCoeffEqCoeffMap (ρ φ) hFiber_3).1.1).1).formallySmooth
  have onePointZMod_41 : Algebra.FiniteType O (existsCharZeroIsAlgClosed_2 O φ.1) := by
    have h1 : Algebra.FiniteType O (Algebra.adjoin O {φ.1}) :=
      Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
    have h2 : Algebra.FiniteType (Algebra.adjoin O {φ.1})
      (integralClosure (Algebra.adjoin O {φ.1}) K) := by
      have : Module.Finite (Algebra.adjoin O {φ.1}) (integralClosure (Algebra.adjoin O {φ.1}) K) :=
        hFiber_2
      infer_instance
    have h3 : Algebra.FiniteType O (integralClosure (Algebra.adjoin O {φ.1}) K) :=
      Algebra.FiniteType.trans h1 h2
    exact h3
  have hFPImpl : Algebra.FinitePresentation O (existsCharZeroIsAlgClosed_2 O φ.1) :=
    Algebra.FinitePresentation.of_finiteType.1 onePointZMod_41
  have hflatImpl : Module.Flat O (existsCharZeroIsAlgClosed_2 O φ.1) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro x ⟨⟨a, ha⟩, hax⟩
    have ha0 : (a : F) ≠ 0 := fun h => nonZeroDivisors.ne_zero ha (Subtype.ext h)
    have h : algebraMap F K a * (x : K) = 0 := by
      have h' : ((a • x : existsCharZeroIsAlgClosed_2 O φ.1) : K) = 0 := congrArg Subtype.val hax
      rw [Subalgebra.coe_smul, Algebra.smul_def] at h'
      exact h'
    rw [Submodule.mem_bot]
    exact Subtype.ext ((mul_eq_zero.1 h).resolve_left (by simpa using ha0))
  refine Algebra.Smooth.of_formallySmooth_fiber (fun I hI => ?_)
  rcases eq_or_ne I ⊥ with rfl | hNeInProof
  ·
    refine detLogIff ⊥ (existsCharZeroIsAlgClosed_2 F φ.1) (algebraMap O F) (fun a ha => by
        rw [Ideal.mem_bot.1 ha, map_zero]) (fun a ha => ?_) (fun y => ?_)
      (existsCharZeroIsAlgClosed_2 O φ.1).val.toRingHom (fun a => rfl) (fun b => ((hBotIdentity b.1).1 b.2).2)
      (fun y hy => ?_) (fun b hb => ?_)
    · have h0 : a ≠ 0 := fun h => ha (by rw [h]; exact Ideal.zero_mem _)
      exact fun h => h0 (Subtype.ext h)
    · obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := O) y
      refine ⟨a, b, fun h => nonZeroDivisors.ne_zero hb (Ideal.mem_bot.1 h), ?_⟩
      rw [← e, div_mul_cancel₀]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    · obtain ⟨c, hcvImpl⟩ := hvalImpl y
      by_cases hyV : y ∈ V
      · refine ⟨1, fun h => one_ne_zero (Ideal.mem_bot.1 h), ⟨y, (hBotIdentity y).2 ⟨hyV, hy⟩⟩, ?_⟩
        rw [map_one, map_one, one_mul]
        rfl
      · have hvy : 1 < V.valuation y := by
          rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hyV
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [map_zero, map_zero] at hcvImpl
          rw [hcvImpl] at hvy
          exact absurd hvy (not_lt.2 zero_le')
        have hvc : V.valuation (algebraMap F K c) ≠ 0 := by
          rw [← hcvImpl]; exact ne_of_gt (lt_trans zero_lt_one hvy)
        have hci : algebraMap F K c⁻¹ ∈ V := by
          rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, map_inv₀, ← hcvImpl]
          exact inv_le_one_of_one_le₀ hvy.le
        have hOneBound_27 : c⁻¹ ∈ O := (hO _).2 ((hV _).1 hci)
        refine ⟨⟨c⁻¹, hOneBound_27⟩, fun h => inv_ne_zero hc0 (congrArg Subtype.val (Ideal.mem_bot.1 h)),
          ⟨algebraMap F K c⁻¹ * y, (hBotIdentity _).2 ⟨?_, ?_⟩⟩, rfl⟩
        · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, map_inv₀, ← hcvImpl,
            inv_mul_cancel₀ (by rw [hcvImpl]; exact hvc)]
        · exact (existsCharZeroIsAlgClosed_2 F φ.1).mul_mem ((existsCharZeroIsAlgClosed_2 F φ.1).algebraMap_mem _) hy
    · have : b = 0 := Subtype.ext hb
      rw [this, tmul_zero]
  · have hmax : I = maximalIdeal O := IsLocalRing.eq_maximalIdeal (hI.isMaximal hNeInProof)
    subst hmax
    let ι : O →+* V := ((algebraMap F K).comp O.subtype).codRestrict V
      (fun a => (hV a).2 ((hO a).1 a.2))
    have hsub : ∀ a, (ρ.comp ι) a ∈ (algebraMap κ L).range := fun a => by
      have : ρ (ι a) ∈ ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨ι a, ⟨(a : F), rfl⟩, rfl⟩
      rw [hc] at this; exact this
    let hCardEquiv : κ ≃+* (algebraMap κ L).range := RingEquiv.ofBijective (algebraMap κ L).rangeRestrict
      ⟨fun x y h => (algebraMap κ L).injective (congrArg Subtype.val h),
        (algebraMap κ L).rangeRestrict_surjective⟩
    let χ : O →+* κ := hCardEquiv.symm.toRingHom.comp ((ρ.comp ι).codRestrict _ hsub)
    have hχ : ∀ a, algebraMap κ L (χ a) = ρ (ι a) := fun a =>
      congrArg Subtype.val (hCardEquiv.apply_symm_apply ((ρ.comp ι).codRestrict _ hsub a))
    have hunit : ∀ a : O, IsUnit a → ρ (ι a) ≠ 0 := fun a ha => ((ha.map ι).map ρ).ne_zero
    have hnon : ∀ a : O, a ∈ maximalIdeal O → ρ (ι a) = 0 := by
      intro a ha
      apply (hzeroImpl (ι a)).2
      rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, valuationIffCoeff]
      rintro ⟨h0, hinv⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, valuationIffCoeff] at ha
      apply ha
      have h0Impl : (a : F) ≠ 0 := fun h => h0 (by
        change algebraMap F K a = 0; rw [h, map_zero])
      refine ⟨h0Impl, (hO _).2 ((hV _).1 ?_)⟩
      rw [map_inv₀]; exact hinv
    have hMeasurableConstIdentity : (1 : O) ∉ maximalIdeal O := fun h =>
      (IsLocalRing.maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
    let incl : existsCharZeroIsAlgClosed_2 O φ.1 →+* V :=
      { toFun := fun b => ⟨b.1, ((hBotIdentity b.1).1 b.2).1⟩, map_one' := rfl,
        map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine detLogIff (maximalIdeal O) (existsCharZeroIsAlgClosed_2 κ (ρ φ)) χ
      (fun a ha => (algebraMap κ L).injective (by rw [hχ, map_zero]; exact hnon a ha))
      (fun a ha h => hunit a (by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at ha; exact ha)
        (by rw [← hχ, h, map_zero])) (fun y => ?_) (ρ.comp incl) (fun a => ?_) (fun b => ?_)
      (fun y hy => ?_) (fun b hb => ?_)
    · obtain ⟨f, ⟨c, hcf⟩, hfy⟩ : algebraMap κ L y ∈ ρ '' {f | f.1 ∈ (algebraMap F K).range} := by
        rw [hc]; exact ⟨y, rfl⟩
      have hOneBound_27 : c ∈ O := (hO c).2 ((hV c).1 (hcf ▸ f.2))
      refine ⟨⟨c, hOneBound_27⟩, 1, hMeasurableConstIdentity, ?_⟩
      rw [map_one, mul_one]
      apply (algebraMap κ L).injective
      rw [hχ, ← hfy]
      congr 1
      exact Subtype.ext hcf
    · show ρ _ = _
      rw [hχ]; rfl
    · exact (carrierInProof_18 (ρ (incl b))).2 ⟨incl b, b.2, rfl⟩
    · obtain ⟨f, hf, hfy⟩ := (carrierInProof_18 y).1 hy
      refine ⟨1, hMeasurableConstIdentity, ⟨f.1, hf⟩, ?_⟩
      rw [map_one, map_one, one_mul, ← hfy]
      rfl
    · by_cases hb0Impl : b = 0
      · rw [hb0Impl, tmul_zero]
      have hvImpl := (hzeroImpl (incl b)).1 hb
      obtain ⟨c, hcvImpl⟩ := hvalImpl b.1
      have hAlgebraMapNeMapNeZero : (b : K) ≠ 0 := fun h => hb0Impl (Subtype.ext h)
      have hValuationDistinct_7 : V.valuation (b : K) ≠ 0 := by simpa using hAlgebraMapNeMapNeZero
      have hc0 : c ≠ 0 := by
        rintro rfl; apply hValuationDistinct_7; rw [hcvImpl, map_zero, map_zero]
      have hcVImpl : algebraMap F K c ∈ V := by
        rw [← ValuationSubring.valuation_le_one_iff, ← hcvImpl]; exact hvImpl.le
      have hOneBound_27 : c ∈ O := (hO c).2 ((hV c).1 hcVImpl)
      have hcmImpl : (⟨c, hOneBound_27⟩ : O) ∈ maximalIdeal O := by
        by_contra hn
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
        refine hunit _ hn ((hzeroImpl (ι ⟨c, hOneBound_27⟩)).2 ?_)
        show V.valuation (algebraMap F K c) < 1
        rw [← hcvImpl]; exact hvImpl
      have hb' : (algebraMap F K c)⁻¹ * b ∈ existsCharZeroIsAlgClosed_2 O φ.1 := by
        refine (hBotIdentity _).2 ⟨?_, ?_⟩
        · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, ← hcvImpl,
            inv_mul_cancel₀ hValuationDistinct_7]
        · rw [← map_inv₀]
          exact (existsCharZeroIsAlgClosed_2 F φ.1).mul_mem ((existsCharZeroIsAlgClosed_2 F φ.1).algebraMap_mem _) ((hBotIdentity b.1).1 b.2).2
      have hbbImpl : b = (⟨c, hOneBound_27⟩ : O) • (⟨_, hb'⟩ : existsCharZeroIsAlgClosed_2 O φ.1) := by
        apply Subtype.ext
        rw [Subalgebra.coe_smul, Algebra.smul_def]
        change (b : K) = algebraMap F K c * ((algebraMap F K c)⁻¹ * b)
        rw [← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hc0), one_mul]
      rw [hbbImpl, TensorProduct.tmul_smul, ← algebraMap_smul (maximalIdeal O).ResidueField,
        Ideal.algebraMap_residueField_eq_zero.2 hcmImpl, zero_smul]

theorem intermediateFieldIdentity_8 {k E : Type} [Field k] [Field E] [Algebra k E] (x : E) :
    IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)

end mapZero_3

theorem mapZero_3 : ArithmeticSmoothCurveCondition_24 := by
  intro hB F K _ _ _ _ g w O j hO hg _ V φ hk ψ hψ
  obtain ⟨κ, L, _, _, _, ρ, hV, hρ, hc, hGLeSize, hr, hd⟩ := hk
  rcases hψ with rfl | rfl
  · exact mapZero_3.sMemEval hB g w O hO hg V κ L ρ φ hV hρ hc hGLeSize hr hd
  · have hConstantCoeffEqZero : ρ φ ≠ 0 := fun h => hr ⟨0, by rw [h, map_zero]⟩
    have hOneIdentity_17 : (φ : K) ≠ 0 := fun h => hConstantCoeffEqZero (by rw [show φ = 0 from Subtype.ext h, map_zero])
    have hMatrixDistinct_2 : (φ : K)⁻¹ ∈ V := by
      by_contra hn
      apply hConstantCoeffEqZero
      have hkerImpl : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
        IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
      have : φ ∈ RingHom.ker ρ := by
        rw [hkerImpl, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mapZero_3.valuationIffCoeff]
        exact fun h => hn h.2
      exact this
    let φ' : V := ⟨(φ : K)⁻¹, hMatrixDistinct_2⟩
    have hm : φ * φ' = 1 := Subtype.ext (mul_inv_cancel₀ hOneIdentity_17)
    have hLamBound_4 : ρ φ' = (ρ φ)⁻¹ := by
      have := congrArg ρ hm
      rw [map_mul, map_one] at this
      exact eq_inv_of_mul_eq_one_right this
    have hr' : ρ φ' ∉ (algebraMap κ L).range := by
      rintro ⟨c, hc'⟩
      exact hr ⟨c⁻¹, by rw [map_inv₀, hc', hLamBound_4, inv_inv]⟩
    have hd' : Module.finrank (IntermediateField.adjoin κ {ρ φ'}) L =
        Module.finrank (IntermediateField.adjoin F {φ'.1}) K := by
      show Module.finrank (IntermediateField.adjoin κ {ρ φ'}) L =
        Module.finrank (IntermediateField.adjoin F {(φ : K)⁻¹}) K
      rw [hLamBound_4, mapZero_3.intermediateFieldIdentity_8, mapZero_3.intermediateFieldIdentity_8]
      exact hd
    exact mapZero_3.sMemEval hB g w O hO hg V κ L ρ φ' hV hρ hc hGLeSize hr' hd'

end Arithmetic.SmoothCurve
