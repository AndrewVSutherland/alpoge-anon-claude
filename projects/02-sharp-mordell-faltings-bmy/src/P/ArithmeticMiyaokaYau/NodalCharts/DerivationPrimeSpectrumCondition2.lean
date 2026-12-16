import P.ArithmeticMiyaokaYau.NodalCharts.Szpiro
import P.ArithmeticMiyaokaYau.NodalCharts.IteratedPreimage
import P.ArithmeticMiyaokaYau.NodalCharts.Done

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality

open CategoryTheory SmoothCurve AlgebraicGeometry Polynomial IntermediateField ToLinearMapSmulEqZModAddRightData IsLocalRing KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def DerivationPrimeSpectrumCondition (O : ValuationSubring F) (x y : K) (n : ℕ) : Prop := ∃ (δ : Derivation O (existsCharZeroIsAlgClosed_2 O x) (existsCharZeroIsAlgClosed_2 O x))
  (h : x ∈ existsCharZeroIsAlgClosed_2 O x), (δ ⟨x, h⟩ : K) = -(2 * y) ∧ IsDualising δ ∧ IsNodal δ ∧ ∀ q : PrimeSpectrum (existsCharZeroIsAlgClosed_2 O x),
    (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
      ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

open presMvPolynomial in
theorem presIdealIdentity (hJImpl : NodalFamilyLemmas.PresentationDerivationCondition) (hR : ValuationSubringIsDiscreteCondition_3) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : TranscendentalAdjoinCondition x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (H : n = 0 ∨ .X ∈ Ideal.span {a, a.derivative} ∧ a.coeff 0 ≠ 0 ∧ a.coeff 0 ∈ maximalIdeal O ^ n ∧ a.coeff 1 = 0) :
    DerivationPrimeSpectrumCondition O x y n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := hJImpl O (existsCharZeroIsAlgClosed_2 O x) 1 (presImpl hrep hx hy hy2)
  have hs := idealIdentity_10 (a := a) hrep hδ h2
  have y1Impl : adjoinRoot_5 hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (polynomialInProof_15 hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, (polynomialInProof_15 hrep).2, congrArg Subtype.val (polynomialEqMul (a := a) hrep hδ), ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · unfold IsNodal
    rw [hs]
    exact formallyUnramifiedIdeal hrep hx hy hy2 hU
  obtain rfl | ⟨hX, a0, a1, a2⟩ := H
  · simp
  have le : Ideal.span (Set.range δ) ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hq b)
  have q1Impl : aeval (polynomialInProof_15 hrep) a ∈ q.asIdeal := powEqAeval_3 hrep hy2 ▸ Ideal.pow_mem_of_mem _ (le y1Impl) 2 two_pos
  have q2Impl : polynomialInProof_15 hrep ∈ q.asIdeal := by
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hX
    rw [← aeval_X (R := O) (polynomialInProof_15 hrep), ← e, map_add, map_mul, map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ q1Impl) (Ideal.mul_mem_left _ _ (le y2))
  have q3Impl (p : O[X]) : aeval (polynomialInProof_15 hrep) p ∈ q.asIdeal ↔ p.coeff 0 ∈ q.asIdeal.comap (algebraMap O _) := by
    conv_lhs => rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
    exact Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ q2Impl)
  have q4Impl : q.asIdeal.comap (algebraMap O _) = maximalIdeal O :=
    eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance fun h => a0 (h.le ((q3Impl a).mp q1Impl)))
  have hφ : (MvPolynomial.aeval 0 : MvPolynomial (Fin 2) O →ₐ[O] O ⧸ maximalIdeal O ^ n) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← aeval_algHom_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Pi.zero_apply,
      Pi.zero_apply, ← coeff_zero_eq_aeval_zero', Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr a1]
    simp
  have mvPolynomialAeval_74 : idealQuotient_3 hrep hx hy hy2 _ hφ (adjoinRoot_5 hrep) = 0 := by rw [mvPolynomialIdentity_154 hrep, idealQuotientIdentity, MvPolynomial.aeval_X]; rfl
  have mvPolynomialInProof_1022 : idealQuotient_3 hrep hx hy hy2 _ hφ (polynomialInProof_15 hrep) = 0 := by rw [polynomialEqMvPolynomial_4 hrep, idealQuotientIdentity, MvPolynomial.aeval_X]; rfl
  generalize idealQuotient_3 hrep hx hy hy2 _ hφ = φ at mvPolynomialAeval_74 mvPolynomialInProof_1022
  have hAevalEqAlgebraMap_7 (p : O[X]) : φ (aeval (polynomialInProof_15 hrep) p) = algebraMap O _ (p.coeff 0) := by
    rw [← aeval_algHom_apply, mvPolynomialInProof_1022, coeff_zero_eq_aeval_zero']
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp (hs ▸ hc)
  obtain ⟨p, p', rfl⟩ := rep hrep s
  have p0 : IsUnit (p.coeff 0) := by
    by_contra h
    exact hsq (add_mem ((q3Impl p).mpr (q4Impl.ge h)) (Ideal.mul_mem_left _ _ (le y1Impl)))
  have := congrArg φ e
  simp only [map_add, map_mul, mvPolynomialAeval_74, hAevalEqAlgebraMap_7, coeff_derivative, zero_add, a2, map_zero, mul_zero, zero_mul, add_zero,
    AlgHom.commutes] at this
  rw [← map_mul, eq_comm, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
  exact (Ideal.unit_mul_mem_iff_mem _ p0).mp this

theorem fieldEquivMatrixCondition (hB : IndependentGeneratorDimensionData) (hS : ProjectiveVarietiesCondition_6) (hC : NodalFamilyLemmas.MatrixMvPolynomialCondition_2) [PerfectField F] {x y : K} {a a' : O[X]} {n : ℕ}
    (hK : IsFunctionFieldImpl F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : FinAdjoinIntegralClosureReverseData O x a)
    (h2 : FinAdjoinIntegralClosureReverseData O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : DerivationPrimeSpectrumCondition O x y n)
    (h4 : DerivationPrimeSpectrumCondition O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : SmoothCurve F, Nonempty (C.field ≃ₐ[F] K) ∧ (0 < n → SchemeIsIntegralCondition C O (1 / n)) ∧ SchemeIsIntegralCondition_5 C O n := by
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
  have hT (hn : 0 < n) : SchemeIsIntegralCondition C O (1 / n) := by
    refine ⟨1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
      fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
    · rcases G.cover.ge (Set.mem_univ y) with hy | hy
      · obtain ⟨θ, hθ⟩ := ValuationIdentityCondition.opensRangeMembership hS hC ⟨δ, h0, hD, hN, h3⟩ G.t G.a G.wittVectorSingleLe
        exact ⟨_, θ, hy, hθ⟩
      · obtain ⟨θ, hθ⟩ := ValuationIdentityCondition.opensRangeMembership hS hC (ValuationIdentityCondition.asIdealResidueField h2 hc n) G.t G.b G.hSpecIdentity
        exact ⟨_, θ, hy, hθ⟩
    · have h4 : (T.card : ℝ) ≤ 1 := by
        have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
          le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
        rw [Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
      dsimp only
      rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) h4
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
  have q3Impl : G.a q ∈ G.a.opensRange := ⟨q, rfl⟩
  refine ⟨C, ⟨eK⟩, hT, 1, G.X, hI, G.t, _, fun z => if z = G.a q then n else 1,
    fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, θ,
    fun z => if z ∈ G.a.opensRange then 1 else -ι ⟨x, m⟩ ^ 2, hM, fun z => ?_, ResidueField O, _,
    spec (algebraMap O _), 1, 1, fun _ => spec φ.toRingHom ≫ G.a, fun _ => 1, fun _ _ => 1,
    fun _ => ⟨?_, q1Impl ▸ q2Impl⟩, fun _ z => ?_, fun _ _ => ?_, linearIndependent_unique_iff.2 one_ne_zero, ?_⟩
  · dsimp only
    by_cases hz : z ∈ G.a.opensRange
    · rw [if_pos hz, if_pos hz, one_smul]
      refine ⟨hz, c1, ?_⟩
      split_ifs with h
      · rw [arrowInProof.stalkMapIffFormallySmooth G.t G.a G.wittVectorSingleLe q, hS _ _ δ hD h0 q.asIdeal] at q2Impl
        refine .inr fun c hc => ?_
        obtain ⟨s, hs, h5⟩ := ofNatCond_2 q c (h ▸ hc)
        exact h3 q (by simpa using q2Impl) s hs c h5
      · exact .inl rfl
    · rw [if_neg hz, if_neg hz, if_neg fun h : z = G.a q => hz (h ▸ q3Impl), ← e3Impl]
      exact ⟨(G.cover.ge (Set.mem_univ z)).resolve_left hz, hCardEqGcongr, .inl rfl⟩
  · rw [Category.assoc, G.wittVectorSingleLe, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · dsimp only
    split_ifs
    · simpa using (ofNatCond 1).1
    · convert (hValuationEqOne_5 (⟨x⁻¹, m'⟩ ^ 4)).1 using 1
      rw [map_pow, eq_inv_of_mul_eq_one_left e1]
      ring
  · dsimp only
    rw [q1Impl, if_pos q3Impl, one_pow, div_one]
    exact ⟨1, map_one _, map_one _⟩
  · simp only [q1Impl, if_true, Finset.univ_unique, Finset.sum_singleton, le_refl]

open ToLinearMapSmulEqZModAddRightData.valuationSubringIsUnit (valuationSubringInProof_15 isUnitInProof_5 notIsUnitValuationSubring squarefreeInProof) in
theorem valuationSubringSubtype_2 (pl : PluricanonicalDegree.NumberFieldPlaceCondition) (hb : IndependentGeneratorDimensionData) (hj : NodalFamilyLemmas.PresentationDerivationCondition) (hr : NodalFamilyLemmas.ComplexCarrier)
    (hc : NodalFamilyLemmas.MatrixMvPolynomialCondition_2) (hs : NodalFamilyLemmas.DerivationConditionIdealCondition) : SmoothCurveHeightOneSpectrum_5 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := adjoinRoot_2 hb (ValuationIdentityCondition.A.map valuationSubringInProof_15.subtype)
    ValuationIdentityCondition.valuationSubringSubtype.squarefree (by rw [ValuationIdentityCondition.monicInProof_8.natDegree_map, ValuationIdentityCondition.natDegreeIdentity_2])
  have : CharZero K := algebraRat.charZero K
  have isRelPrimeBind : IsCoprime ValuationIdentityCondition.A.reverse ValuationIdentityCondition.A.reverse.derivative := ValuationIdentityCondition.reverseEqB ▸ ValuationIdentityCondition.isCoprimeDerivative
  have hIsUnitEqFrame : IsUnit (ValuationIdentityCondition.A.coeff 8) := ValuationIdentityCondition.coeffEqOne_3 ▸ isUnit_one
  have sq := squarefreeInProof _ 8 hIsUnitEqFrame ValuationIdentityCondition.valuationSubringSubtype.squarefree
  have a1 : ValuationIdentityCondition.A.coeff 0 ∈ maximalIdeal valuationSubringInProof_15 ^ 2 := by
    rw [ValuationIdentityCondition.coeffIdentity_65, show (25 : valuationSubringInProof_15) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow notIsUnitValuationSubring 2
  have a0 : ValuationIdentityCondition.A.coeff 0 ≠ 0 := fun h => by
    have := congrArg valuationSubringInProof_15.subtype (ValuationIdentityCondition.coeffIdentity_65 ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  rw [reverseIdentity (f := valuationSubringInProof_15.subtype) Subtype.val_injective ValuationIdentityCondition.A] at hdr
  obtain ⟨C, ⟨e⟩, -, hT⟩ := SlopeInequality.fieldEquivMatrixCondition hb (pushNotInProof hr hc hs) hc hK hd.1
    (mul_ne_zero two_ne_zero fun h : y = 0 => hd.2.2.2 (h ▸ zero_mem _))
    (presMvPolynomial hj letIHaveI ℚ K valuationSubringInProof_15 x y ValuationIdentityCondition.A isUnitInProof_5 hd sq ⟨8, hIsUnitEqFrame⟩ ValuationIdentityCondition.formallyUnramifiedLocalization)
    (presMvPolynomial hj letIHaveI ℚ K valuationSubringInProof_15 x⁻¹ (y / x ^ 4) ValuationIdentityCondition.A.reverse isUnitInProof_5 hdr (Separable.squarefree isRelPrimeBind)
      ⟨0, by rw [ValuationIdentityCondition.reverseEqB, ValuationIdentityCondition.coeffEqOne_4]; exact isUnit_one⟩ (formallyUnramifiedIdeal_2 _ isRelPrimeBind)) isRelPrimeBind
    (SlopeInequality.presIdealIdentity hj letIHaveI isUnitInProof_5 hd sq ValuationIdentityCondition.formallyUnramifiedLocalization (.inr ⟨ValuationIdentityCondition.idealMembership_3, a0, a1, ValuationIdentityCondition.coeffEqZero_15⟩))
    (SlopeInequality.presIdealIdentity hj letIHaveI isUnitInProof_5 hdr (Separable.squarefree isRelPrimeBind) (formallyUnramifiedIdeal_2 _ isRelPrimeBind) (.inl rfl))
    (Ideal.pow_le_self two_ne_zero a1) ValuationIdentityCondition.coeffEqZero_15 fun k _ _ => Set.encard_le_one_iff.mpr fun c d h h' =>
      (ValuationIdentityCondition.aevalIdentity_13 k c h.1 h.2).trans (ValuationIdentityCondition.aevalIdentity_13 k d h'.1 h'.2).symm
  obtain ⟨l, -, hl⟩ := notInPrime.maximalIdealIdentity_2 pl
  exact ⟨C, l.maximalIdeal, genusBound_2 hb C K e hK _ hli hreg, hl ▸ hT⟩

end Arithmetic.Parshin.SlopeInequality
