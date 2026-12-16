import P.ArithmeticMiyaokaYau.NodalCharts.SmoothCurveHeightOneSpectrum
import P.ArithmeticMiyaokaYau.ResidueFieldModels.StalkClosedPointToSections
import P.ArithmeticMiyaokaYau.NodalCharts.PowNeZeroMvPolynomial

noncomputable section

namespace Arithmetic.Parshin.DerivationIntermediateFieldCondition

open CategoryTheory SmoothCurve AlgebraicGeometry Polynomial IntermediateField ToLinearMapSmulEqZModAddRightData IsLocalRing KaehlerDifferential
open SlopeInequality (DerivationPrimeSpectrumCondition iteratedPreimage)

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

theorem rangeIffPresheaf (hK : Scheme.CMFieldPropertiesCentreSmoothCurve) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] {x : K}
    (j : Spec (.of (existsCharZeroIsAlgClosed_2 O x)) ⟶ 𝒳) [IsOpenImmersion j] {ι : existsCharZeroIsAlgClosed_2 O x →+* 𝒳.functionField}
    (g : genericPoint 𝒳 ∈ j.opensRange) (h : spec ι ≫ j = 𝒳.fromSpecStalk (genericPoint 𝒳)) {z : 𝒳} {m}
    (h1 : ι ⟨x, m⟩ ^ 2 ∈ localRing z) (h2 : ∀ a, ι (algebraMap O _ a) ∈ localRing z) : z ∈ j.opensRange := by
  refine xMemU_3 hK t (isAffineOpen_opensRange j) g fun W hW => ?_
  have int : ∀ f, _root_.IsIntegral W f → f ∈ W := fun f hf => by
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hf
    exact w.2
  have h3 := int _ (IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hW _ h1⟩ : W))))
  let χ : integralClosure (Algebra.adjoin O {x}) K →+* 𝒳.functionField := ι
  let χ' := χ.comp (algebraMap (Algebra.adjoin O {x}) _)
  let φ : Algebra.adjoin O {x} →+* W := χ'.codRestrict W
    fun ⟨a, ha⟩ => by
      induction ha using Algebra.adjoin_induction with
      | mem y hy => obtain rfl : y = x := hy; exact h3
      | algebraMap a => exact hW _ (h2 a)
      | add y w h h' hy hw => exact (congrArg (· ∈ W) (map_add χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (add_mem hy hw)
      | mul y w h h' hy hw => exact (congrArg (· ∈ W) (map_mul χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (mul_mem hy hw)
  rintro _ ⟨g, a, rfl⟩
  have le : ⊤ ≤ j ⁻¹ᵁ j.opensRange := fun q _ => ⟨q, rfl⟩
  have e : j.appLE _ _ le ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom ι = 𝒳.presheaf.germ _ _ g := by
    have e1 : ∀ f : Spec _ ⟶ 𝒳, f = 𝒳.fromSpecStalk (genericPoint 𝒳) → ∀ h', f.appLE j.opensRange ⊤ h' ≫
        (Scheme.ΓSpecIso _).hom = 𝒳.presheaf.germ _ _ g := by
      rintro _ rfl h'
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app g, Category.assoc, Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, Subsingleton.elim (_ ≫ _ : _ ⟶ Opposite.op ⊤) (𝟙 _)]
      simp
    rw [← e1 _ h fun q _ => ⟨_, rfl⟩, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
  rw [← e]
  exact int _ ((integralClosure.isIntegral _).map_of_comp_eq φ χ rfl)

theorem fieldEquivMatrixCondition (hk : Scheme.CMFieldPropertiesCentreSmoothCurve) (hB : IndependentGeneratorDimensionData) (hS : ProjectiveVarietiesCondition_6) (hC : NodalFamilyLemmas.MatrixMvPolynomialCondition_2) [PerfectField F] {x y : K}
    {a a' : O[X]} {n : ℕ}
    (hK : IsFunctionFieldImpl F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : FinAdjoinIntegralClosureReverseData O x a)
    (h2 : FinAdjoinIntegralClosureReverseData O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : DerivationPrimeSpectrumCondition O x y n)
    (h4 : DerivationPrimeSpectrumCondition O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : SmoothCurve F, Nonempty (C.field ≃ₐ[F] K) ∧ SchemeIsIntegralCondition_6 C O n ∧ SchemeIsIntegralCondition_4 C O n := by
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.dimensionInProof_9 O K x hx0
  obtain ⟨G', i, hi⟩ := hB.dimensionInProof_12 F K O x G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.dimensionInProof_11 F K x G' hK hx
  have hI := arrowInProof.valuationLeMul O K x G
  have hprop : IsProper G.t := (hB.dimensionInProof_10 O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.fin, h2.fin])
  have hred : GeometricallyReduced G.t := arrowInProof.geometricallyReduced O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.red k, h2.red k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom O.subtype)) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have hM : IsProperGeometricallyReduced C O 1 G.t (e.hom ≫ i) := by
    refine ⟨hprop, hred, hpb, arrowInProof.valuationConditionIff F K O x a a' (integralCondition hC) h1 h2 G, fun k _ s => ?_⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    let := φ.hom.toAlgebra
    exact (arrowInProof.countImpl F K O x a a' hS h1 h2 hc G k).trans_le (H k)
  have := G.isOpenImmersion
  have := G.isOpenImmersion_2
  obtain ⟨δ, m, d, hD, hN, h3⟩ := h3
  obtain ⟨δ', m', d', hD', hN', -⟩ := h4
  have d0 : δ ⟨x, m⟩ ≠ 0 := fun h => hy (neg_eq_zero.1 (d.symm.trans (congrArg Subtype.val h)))
  have ddImpl : (δ' ⟨x⁻¹, m'⟩ : K) * x ^ 4 = δ ⟨x, m⟩ := by rw [d, d']; field_simp
  have h0 : δ ≠ 0 := fun h => d0 (by simp [h])
  obtain ⟨θ, ι, c1, c2, c3Impl, ofNatCond, ofNatCond_2⟩ := iteratedPreimage hC G.t G.a δ G.wittVectorSingleLe h0 hD hN
  obtain ⟨θ', ι', hCardEqGcongr, -, hDistEqBy, hValuationEqOne_5, -⟩ := iteratedPreimage hC G.t G.b δ' G.hSpecIdentity
    (fun h => d0 (Subtype.ext (by simp [← ddImpl, h]))) hD' hN'
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (G.meet.lift _ _ (c3Impl.trans hDistEqBy.symm))
  have natAddIdentity := G.meet.lift_fst _ _ (c3Impl.trans hDistEqBy.symm)
  have natAddIdentity_2 := G.meet.lift_snd _ _ (c3Impl.trans hDistEqBy.symm)
  rw [← hψ, ← Spec.map_comp, Spec.map_inj] at natAddIdentity natAddIdentity_2
  replace natAddIdentity : ∀ b, ι b = ψ.hom (Subalgebra.inclusion le_sup_left b) := fun b => (congrArg (·.hom b) natAddIdentity).symm
  replace natAddIdentity_2 : ∀ b, ι' b = ψ.hom (Subalgebra.inclusion le_sup_right b) := fun b => (congrArg (·.hom b) natAddIdentity_2).symm
  have e1 : ι' ⟨x⁻¹, m'⟩ * ι ⟨x, m⟩ = 1 := by
    rw [natAddIdentity, natAddIdentity_2, ← map_mul, ← map_one ψ.hom]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
  have e2 : ι' (δ' ⟨x⁻¹, m'⟩) * ι ⟨x, m⟩ ^ 4 = ι (δ ⟨x, m⟩) := by
    rw [natAddIdentity, natAddIdentity, natAddIdentity_2, ← map_pow, ← map_mul]
    exact congrArg _ (Subtype.ext ddImpl)
  have e3Impl : θ' = -ι ⟨x, m⟩ ^ 2 • θ := by
    have h := congrArg (D (Base G.t) _) e1
    rw [Derivation.leibniz, (ofNatCond _).2, (hValuationEqOne_5 _).2, Derivation.map_one_eq_zero, smul_smul, smul_smul,
      add_eq_zero_iff_neg_eq] at h
    refine smul_right_injective _ ((map_ne_zero_iff ι c2).2 d0) ?_
    calc ι (δ ⟨x, m⟩) • θ' = ι ⟨x, m⟩ ^ 3 • (ι ⟨x, m⟩ * ι' (δ' ⟨x⁻¹, m'⟩)) • θ' := by
          rw [smul_smul, ← e2]; congr 1; ring
      _ = ι (δ ⟨x, m⟩) • -ι ⟨x, m⟩ ^ 2 • θ := by
          rw [← h, ← neg_smul, smul_smul, smul_smul]
          congr 1
          linear_combination -(ι ⟨x, m⟩ ^ 2 * ι (δ ⟨x, m⟩)) * e1
  obtain ⟨δ₀, pairIdentity, mvPolynomialLam, -, fkImpl⟩ := h1.aevalEqPolynomial
  obtain ⟨E⟩ := fkImpl (ResidueField O)
  obtain ⟨φ, hφ⟩ := E.symm ⟨0, by rw [← coeff_zero_eq_aeval_zero']; exact (residue_eq_zero_iff _).2 a0, by
    rw [← coeff_zero_eq_aeval_zero', coeff_derivative, zero_add, a1, zero_mul, map_zero]⟩
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (existsCharZeroIsAlgClosed_2 O x), q = .comap φ.toRingHom (closedPoint _) := ⟨_, rfl⟩
  have q1Impl : (spec φ.toRingHom ≫ G.a) (closedPoint _) = G.a q := by rw [hq]; rfl
  have q2Impl : ¬(G.t.stalkMap (G.a q)).hom.FormallySmooth := by
    rw [arrowInProof.stalkMapIffFormallySmooth G.t G.a G.wittVectorSingleLe q, hS _ _ δ₀ mvPolynomialLam pairIdentity q.asIdeal]
    rintro ⟨b, hb⟩
    refine hb ?_
    rw [hq]
    exact Ideal.mem_comap.2 ((hφ b).symm ▸ zero_mem _ : φ (δ₀ b) ∈ _)
  have ga := Scheme.germCondition.evalNeZero_2 c1
  have gb := Scheme.germCondition.evalNeZero_2 hCardEqGcongr
  have la : ∀ z ∈ G.a.opensRange, ∀ b, ι b ∈ localRing z := fun z hz b =>
    ((hk.sections O _ G.t _ ga).2.1 _).1 (ofNatCond b).1 z hz
  have lb : ∀ z ∈ G.b.opensRange, ∀ b, ι' b ∈ localRing z := fun z hz b =>
    ((hk.sections O _ G.t _ gb).2.1 _).1 (hValuationEqOne_5 b).1 z hz
  have evalEqFderiv : ∀ z ∉ G.a.opensRange, z ∈ G.b.opensRange := fun z => (G.cover.ge (Set.mem_univ z)).resolve_left
  have cc : ∀ a, ι' (algebraMap O _ a) = ι (algebraMap O _ a) := fun a => by
    rw [natAddIdentity, natAddIdentity_2, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨u, hu⟩ : ∃ u, u = -ι ⟨x, m⟩ ^ 2 := ⟨_, rfl⟩
  have u0 : u ≠ 0 := hu ▸ neg_ne_zero.2 (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one e1))
  have u1 : u⁻¹ = -ι' ⟨x⁻¹, m'⟩ ^ 2 := by rw [hu, eq_inv_of_mul_eq_one_left e1, inv_neg, inv_pow]
  have arithmeticActionDistBound : ∀ z, z ∈ G.a.opensRange ↔ u ∈ localRing z := fun z => ⟨fun h => hu ▸ neg_mem (pow_mem (la z h _) 2),
    fun h => by_contra fun hz => hz (rangeIffPresheaf hk G.t G.a ga c3Impl (neg_mem_iff.1 (hu ▸ h)) fun a =>
      cc a ▸ lb z (evalEqFderiv z hz) _)⟩
  have ub : ∀ z, z ∈ G.b.opensRange ↔ u⁻¹ ∈ localRing z := fun z => ⟨fun h => u1 ▸ neg_mem (pow_mem (lb z h _) 2),
    fun h => by_contra fun hz => hz (rangeIffPresheaf hk G.t G.b gb hDistEqBy (neg_mem_iff.1 (u1 ▸ h)) fun a =>
      cc a ▸ la z (by_contra fun h' => hz (evalEqFderiv z h')) _)⟩
  have one : ∀ z : G.X, IsUnitAt z 1 := fun z => ⟨one_ne_zero, one_mem _, by simp⟩
  rw [← hu] at e3Impl
  obtain ⟨c, caImpl, cbImpl⟩ : ∃ c : G.X → G.X.functionField, (∀ z ∈ G.a.opensRange, c z = 1) ∧ ∀ z ∉ G.a.opensRange, c z = u :=
    ⟨fun z => if z ∈ G.a.opensRange then 1 else u, fun z h => if_pos h, fun z h => if_neg h⟩
  have bMembership : FunctionFieldOpensCondition c := fun y => by
    by_cases hy : y ∈ G.a.opensRange
    · refine ⟨1, one_pos, 1, _, hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [caImpl z hz, one_pow, div_one]
        exact ⟨one_mem _, iff_of_true hz (one z)⟩
      · rw [cbImpl z hz, pow_one, one_div]
        exact ⟨(ub z).1 (evalEqFderiv z hz), iff_of_false hz fun h => hz ((arithmeticActionDistBound z).2 (inv_inv u ▸ h.2.2))⟩
    · refine ⟨1, one_pos, u, _, evalEqFderiv y hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [caImpl z hz, one_pow, div_one, ub]
        exact ⟨(arithmeticActionDistBound z).1 hz, fun h => ⟨u0, (arithmeticActionDistBound z).1 hz, h⟩, fun h => h.2.2⟩
      · rw [cbImpl z hz, pow_one, div_self u0]
        exact ⟨one_mem _, iff_of_true (evalEqFderiv z hz) (one z)⟩
  obtain ⟨U, hU⟩ : ∃ U : G.X → G.X.Opens, ∀ y, y ∈ U y ∧ IsNodalChart G.t (U y) (c y • θ) ∧ ∀ z ∈ U y,
      IsUnitAt z (c y / c z) ∧ (¬(G.t.stalkMap z).hom.FormallySmooth → PolynomialVleftCondition G.t (U y) (c y • θ) z n) := by
    refine ⟨fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, fun y => ?_⟩
    dsimp only
    split_ifs with hy
    · rw [caImpl y hy, one_smul]
      refine ⟨hy, c1, fun z hz => ⟨by rw [caImpl z hz, div_one]; exact one z, fun h => .inr fun b hb => ?_⟩⟩
      obtain ⟨r : PrimeSpectrum (existsCharZeroIsAlgClosed_2 O x), rfl⟩ := hz
      rw [arrowInProof.stalkMapIffFormallySmooth G.t G.a G.wittVectorSingleLe r, hS _ _ δ hD h0 r.asIdeal] at h
      obtain ⟨s, hs, h5⟩ := ofNatCond_2 r b hb
      exact h3 r (by simpa using h) s hs b h5
    · rw [cbImpl y hy, ← e3Impl]
      refine ⟨evalEqFderiv y hy, hCardEqGcongr, fun z hz => ⟨?_, fun h => ?_⟩⟩
      · by_cases h : z ∈ G.a.opensRange
        · rw [caImpl z h, div_one]
          exact ⟨u0, (arithmeticActionDistBound z).1 h, (ub z).1 hz⟩
        · rw [cbImpl z h, div_self u0]
          exact one z
      · obtain ⟨r : PrimeSpectrum (existsCharZeroIsAlgClosed_2 O x⁻¹), rfl⟩ := hz
        obtain ⟨δ₁, g0Impl, explicitBounds_11, -, matrixValuationSubring⟩ := h2.aevalEqPolynomial
        rw [arrowInProof.stalkMapIffFormallySmooth G.t G.b G.hSpecIdentity r, hS _ _ δ₁ explicitBounds_11 g0Impl r.asIdeal] at h
        obtain ⟨E'⟩ := matrixValuationSubring r.asIdeal.ResidueField
        obtain ⟨w, w1Impl, w2Impl⟩ := E' ⟨IsScalarTower.toAlgHom O _ _, fun b =>
          Ideal.algebraMap_residueField_eq_zero.mpr (by_contra fun hb => h ⟨b, hb⟩)⟩
        obtain ⟨v, v', hvImpl⟩ := hc
        simpa [w1Impl, w2Impl] using congrArg (aeval w) hvImpl
  refine ⟨C, ⟨eK⟩, ⟨1, G.X, hI, G.t, _, U, θ, c, hM, bMembership, hU⟩, 1, G.X, hI, G.t, _,
    fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, U, θ, c, hM, fun y => ⟨(hU y).1, (hU y).2.1, ?_,
      fun z hz => ((hU y).2.2 z hz).1⟩, bMembership, ResidueField O, _, spec (algebraMap O _), {spec φ.toRingHom ≫ G.a},
    fun p hp => Finset.mem_singleton.1 hp ▸ ⟨?_, q1Impl ▸ q2Impl⟩, ?_⟩
  · dsimp only
    split_ifs with h
    exacts [.inl rfl, ((hU y).2.2 y (hU y).1).2 h]
  · rw [Category.assoc, G.wittVectorSingleLe, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · rw [Finset.sum_singleton, q1Impl]
    exact (if_neg q2Impl).ge

open NumberField DynamicalSetting SlopeInequality.MaxDepthApplyRulesTheory in
open ToLinearMapSmulEqZModAddRightData.valuationSubringIsUnit (valuationSubringInProof_15 isUnitInProof_5 isUnitAlgebraMap notIsUnitValuationSubring squarefreeInProof) in
theorem heightConjectureIffRoot_2 (g : ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData) (derivationRatFunc_2 : FunctionFieldCurves.NodalReduction.FramePlaceCondition) (hb : IndependentGeneratorDimensionData) (hj : NodalFamilyLemmas.PresentationDerivationCondition)
    (hr : NodalFamilyLemmas.ComplexCarrier) (hc : NodalFamilyLemmas.MatrixMvPolynomialCondition_2) (hs : NodalFamilyLemmas.DerivationConditionIdealCondition) : SmoothCurveHeightOneSpectrum_2 := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨mvPolynomialInProof, k1Impl, frameInProof_7, frameInProof_21⟩ := coeffIdentity_113 (c : valuationSubringInProof_15)
  have a1 : (c : valuationSubringInProof_15) ∈ maximalIdeal valuationSubringInProof_15 ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow notIsUnitValuationSubring m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : valuationSubringInProof_15) ^ 3) ^ 2) := .mul (by simpa using isUnitAlgebraMap 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : valuationSubringInProof_15.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : valuationSubringInProof_15)).map valuationSubringInProof_15.subtype) := by
    rw [valuationSubringEqPow]
    exact (separableInProof_4 (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map valuationSubringInProof_15.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := adjoinRoot_2 hb _ sep (by rw [valuationSubringEqPow, natDegreeIdentity_2])
  have : CharZero K := algebraRat.charZero K
  have y0Impl : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have isRelPrimeBind := isCoprimeDerivative u
  have hIsUnitEqFrame : IsUnit ((A (c : valuationSubringInProof_15)).coeff 8) := frameInProof_7 ▸ isUnit_one
  have sq := squarefreeInProof _ 8 hIsUnitEqFrame sep
  rw [reverseIdentity (f := valuationSubringInProof_15.subtype) Subtype.val_injective, reverseEqB] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := fieldEquivMatrixCondition g.schemeInProof hb (pushNotInProof hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero y0Impl)
    (presMvPolynomial hj letIHaveI ℚ K valuationSubringInProof_15 x y _ isUnitInProof_5 hd sq ⟨8, hIsUnitEqFrame⟩ (formallyUnramifiedLocalization u))
    (presMvPolynomial hj letIHaveI ℚ K valuationSubringInProof_15 x⁻¹ (y / x ^ 4) _ isUnitInProof_5 hdr (Separable.squarefree isRelPrimeBind)
      ⟨0, frameInProof_21 ▸ isUnit_one⟩ (formallyUnramifiedIdeal_2 _ isRelPrimeBind)) isRelPrimeBind
    (SlopeInequality.presIdealIdentity (n := m) hj letIHaveI isUnitInProof_5 hd sq (formallyUnramifiedLocalization u)
      (.inr ⟨idealMembership_3 u, fun h => q0 (by rw [← mvPolynomialInProof, h, map_zero]), by rwa [mvPolynomialInProof], k1Impl⟩))
    (SlopeInequality.presIdealIdentity hj letIHaveI isUnitInProof_5 hdr (Separable.squarefree isRelPrimeBind) (formallyUnramifiedIdeal_2 _ isRelPrimeBind) (.inl rfl))
    (by rwa [mvPolynomialInProof]) k1Impl fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (aevalIdentity_13 u k a h.1 h.2).trans (aevalIdentity_13 u k d h'.1 h'.2).symm
  obtain ⟨l, addBound_3, hl⟩ := notInPrime.maximalIdealIdentity_2 g.place
  have h3 := genusBound_2 hb C K e hK _ hli hreg
  have h0 : ¬SchemeIsIntegralCondition_2 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := ConeFintypeDecEqLabelData.isAlgebraicField g.schemeInProof ℚ C
    obtain ⟨K', _, _, _, _, j, P, prodEqZero, gen, -, -, rat⟩ :=
      ConeFintypeDecEqLabelData.schemeTower g.schemeInProof g.schemeInProof_5 g.detIdentityLeM g.schemeInProof_3 g.schemeInProof_6 g.towerImpl ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, valuationSubringEqPow, map_natCast]
      simp [A]
    have top : adjoin AlgebraicClosureCarrier {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (prodEqZero.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin AlgebraicClosureCarrier {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin AlgebraicClosureCarrier {ι _, ι y} (by simp)
        · exact subset_adjoin AlgebraicClosureCarrier {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.aevalEqAlgebraMap.frameCondition AlgebraicClosureCarrier K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap AlgebraicClosureCarrier K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := FunctionFieldCurves.IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := AlgebraicClosureCarrier) (F := K')
      have h2 : adjoin AlgebraicClosureCarrier {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have submatrixInProof : P.RationalPointInProof ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact notFinNat g.aevalEqAlgebraMap derivationRatFunc_2 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr y0Impl) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 submatrixInProof addBound_3
      (ConeFintypeDecEqLabelData.fieldToAlgebra g.aevalEqAlgebraMap g.schemeInProof g.schemeInProof_5 g.valuationConditionIff g.schemeInProof_11 ℚ K' C j prodEqZero n P _ l 0 (by omega) rat submatrixInProof h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

theorem rootIff_2 (h : SmoothCurveHeightOneSpectrum_2) : SmoothCurveHeightOneSpectrum_6 :=
  have ⟨C, l, h1, _, _, h2⟩ := h 2 two_pos
  ⟨C, l, h1, h2⟩

end Arithmetic.Parshin.DerivationIntermediateFieldCondition
