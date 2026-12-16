import P.ArithmeticMiyaokaYau.NodalCharts.IteratedPreimage2
import P.ArithmeticMiyaokaYau.NodalCharts.Count
import P.ArithmeticMiyaokaYau.NodalCharts.Points

noncomputable section

namespace Arithmetic.Parshin.ValuationIdentityCondition

open CategoryTheory SmoothCurve AlgebraicGeometry Polynomial IntermediateField ToLinearMapSmulEqZModAddRightData IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def DerivationPrimeSpectrumCondition_2 (O : ValuationSubring F) (x : K) (n : ℕ) : Prop := ∃ δ : Derivation O (existsCharZeroIsAlgClosed_2 O x) (existsCharZeroIsAlgClosed_2 O x),
  δ ≠ 0 ∧ IsDualising δ ∧ IsNodal δ ∧ ∀ q : PrimeSpectrum (existsCharZeroIsAlgClosed_2 O x), (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
    ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

theorem asIdealResidueField {x : K} {a : O[X]} (h : FinAdjoinIntegralClosureReverseData O x a) (hc : IsCoprime a a.derivative) (n : ℕ) :
    DerivationPrimeSpectrumCondition_2 O x n := by
  obtain ⟨δ, h0, hD, hN, hk⟩ := h.aevalEqPolynomial
  refine ⟨δ, h0, hD, hN, fun q hq => ?_⟩
  obtain ⟨E⟩ := hk q.asIdeal.ResidueField
  obtain ⟨c, c1, c2⟩ := E ⟨IsScalarTower.toAlgHom O _ _, fun b => Ideal.algebraMap_residueField_eq_zero.mpr (hq b)⟩
  obtain ⟨u, v, huv⟩ := hc
  simpa [c1, c2] using congrArg (aeval c) huv

open presMvPolynomial in
theorem presIdealIdentity (hJImpl : NodalFamilyLemmas.PresentationDerivationCondition) (hR : ValuationSubringIsDiscreteCondition_3) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : TranscendentalAdjoinCondition x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (hX : .X ∈ Ideal.span {a, a.derivative}) (a0 : a.coeff 0 ≠ 0) (a1 : a.coeff 0 ∈ maximalIdeal O ^ n)
    (a2 : a.coeff 1 = 0) : DerivationPrimeSpectrumCondition_2 O x n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := hJImpl O (existsCharZeroIsAlgClosed_2 O x) 1 (presImpl hrep hx hy hy2)
  have hs := idealIdentity_10 (a := a) hrep hδ h2
  have y1Impl : adjoinRoot_5 hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (polynomialInProof_15 hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, ?_, ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · rintro rfl
    have : Ideal.span (Set.range (0 : Derivation O (existsCharZeroIsAlgClosed_2 O x) (existsCharZeroIsAlgClosed_2 O x))) ≤ ⊥ :=
      Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; rfl)
    have h0 : y = 0 := congrArg Subtype.val (this y1Impl)
    exact hy (h0 ▸ zero_mem _)
  · unfold IsNodal
    rw [hs]
    exact formallyUnramifiedIdeal hrep hx hy hy2 hU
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

open Classical in
theorem opensRangeMembership (hS : ProjectiveVarietiesCondition_6) (hC : NodalFamilyLemmas.MatrixMvPolynomialCondition_2) {x : K} {n : ℕ} (h : DerivationPrimeSpectrumCondition_2 O x n) {𝒳 : Scheme.{0}}
    [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of (existsCharZeroIsAlgClosed_2 O x)) ⟶ 𝒳) [IsOpenImmersion j]
    (hj : j ≫ t = spec (algebraMap O _)) : ∃ θ, IsNodalChart t j.opensRange θ ∧ ∀ z ∈ j.opensRange,
      PolynomialVleftCondition t j.opensRange θ z (if (t.stalkMap z).hom.FormallySmooth then 1 else n) := by
  obtain ⟨δ, h0, hD, hN, h⟩ := h
  obtain ⟨θ, h1, h2⟩ := iteratedPreimage hC t j δ hj h0 hD hN
  refine ⟨θ, h1, ?_⟩
  rintro _ ⟨q : PrimeSpectrum (existsCharZeroIsAlgClosed_2 O x), rfl⟩
  split_ifs with h3
  · exact .inl rfl
  rw [arrowInProof.stalkMapIffFormallySmooth t j hj q, hS _ _ δ hD h0 q.asIdeal] at h3
  refine .inr fun a ha => ?_
  obtain ⟨s, hs, h4⟩ := h2 q a ha
  exact h q (by simpa using h3) s hs a h4

theorem fieldEquivMatrixCondition (hB : IndependentGeneratorDimensionData) (hS : ProjectiveVarietiesCondition_6) (hC : NodalFamilyLemmas.MatrixMvPolynomialCondition_2) [PerfectField F] {x : K} {a a' : O[X]} {n : ℕ}
    (hn : 0 < n) (hK : IsFunctionFieldImpl F K) (hx : Transcendental F x) (h1 : FinAdjoinIntegralClosureReverseData O x a)
    (h2 : FinAdjoinIntegralClosureReverseData O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : DerivationPrimeSpectrumCondition_2 O x n)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : SmoothCurve F, Nonempty (C.field ≃ₐ[F] K) ∧ SchemeIsIntegralCondition C O (1 / n) := by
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
  refine ⟨C, ⟨eK⟩, 1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
    fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
  · have := G.isOpenImmersion
    have := G.isOpenImmersion_2
    rcases (G.cover.ge (Set.mem_univ y)) with hy | hy
    · obtain ⟨θ, hθ⟩ := opensRangeMembership hS hC h3 G.t G.a G.wittVectorSingleLe
      exact ⟨_, θ, hy, hθ⟩
    · obtain ⟨θ, hθ⟩ := opensRangeMembership hS hC (asIdealResidueField h2 hc n) G.t G.b G.hSpecIdentity
      exact ⟨_, θ, hy, hθ⟩
  · have h4 : (T.card : ℝ) ≤ 1 := by
      have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
        le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
      rw [Set.encard_coe_eq_coe_finsetCard] at this
      exact_mod_cast this
    dsimp only
    rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) h4

end Arithmetic.Parshin.ValuationIdentityCondition
