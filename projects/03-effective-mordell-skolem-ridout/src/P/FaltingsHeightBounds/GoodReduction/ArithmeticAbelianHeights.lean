module
public import P.FaltingsHeightBounds.GoodReduction.TopFormModelFiniteDimensional
public import P.FaltingsHeightBounds.GoodReduction.LinearIndependentAlgebraMap
public import P.FaltingsHeightBounds.GoodReduction.HaveIIsFractionRing
public import P.FaltingsHeightBounds.GoodReduction.MvPolynomialIntermediateField
public import P.FaltingsHeightBounds.GoodReduction.GoodReduction
public import P.FaltingsHeightBounds.GoodReduction.NeronHrankHsupp
public import P.FaltingsHeightBounds.NeronModels.ValuationSubring
public import P.FaltingsHeightBounds.TopFormNormBounds.ValuationMembershipValuation

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.TopFormModelHeightOneSpectrum
open NumberField IsDedekindDomain MvPolynomial
open Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem pNeIsIntegral {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {u : Fin g → K}
    (hu : AlgebraicIndependent L u) {x : K} (hx : IsAlgebraic (IntermediateField.adjoin L (Set.range u)) x) :
    ∃ P : MvPolynomial (Fin g) L, P ≠ 0 ∧ IsIntegral (Algebra.adjoin L (Set.range u)) (aeval u P * x) := by
  have h : IsAlgebraic (Algebra.adjoin L (Set.range u)) x :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin L (Set.range u)) (IntermediateField.adjoin L (Set.range u))
      K).2 hx
  obtain ⟨y, hy, hint⟩ := h.exists_integral_multiple
  have hyr : (y : K) ∈ (MvPolynomial.aeval u : MvPolynomial (Fin g) L →ₐ[L] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact y.2
  obtain ⟨P, hP⟩ := hyr
  replace hP : aeval u P = (y : K) := hP
  refine ⟨P, fun h0 => hy (Subtype.ext ?_), ?_⟩
  · rw [← hP, h0, map_zero]
    rfl
  · rw [hP]
    exact hint

theorem valuationEqOne_26 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {u : Fin g → K} {O : ValuationSubring K} (hu : AlgebraicIndependent L u)
    (hG : MvPolynomialAevalCondition_9 w u O) (hOL : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (hvalImpl : ∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) {P : MvPolynomial (Fin g) L}
    (hle : ∀ d, w.valuation L (P.coeff d) ≤ 1) {d₀ : Fin g →₀ ℕ} (hd₀ : w.valuation L (P.coeff d₀) = 1) :
    O.valuation (aeval u P) = 1 := by
  have hle1 : O.valuation (aeval u P) ≤ 1 := (O.valuation_le_one_iff _).2 ((hG P).2 hle)
  refine le_antisymm hle1 ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hc⟩ := hvalImpl (aeval u P)
  have hNeInProof : aeval u P ≠ 0 := by
    intro h0
    have hP0 : P = 0 := hu (by rw [h0, map_zero])
    rw [hP0] at hd₀
    simp at hd₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact hNeInProof hc
  have hEvalEqAlgebraMap : O.valuation (algebraMap L K c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero _).2 hc0
  have hQ : aeval u (C c⁻¹ * P) ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul (aeval u), aeval_C, map_mul O.valuation, hc, map_inv₀ (algebraMap L K),
      map_inv₀ O.valuation, inv_mul_cancel₀ hEvalEqAlgebraMap]
  have hcoefImpl := (hG _).1 hQ d₀
  rw [MvPolynomial.coeff_C_mul, map_mul, hd₀, mul_one] at hcoefImpl
  have hinv : algebraMap L K c⁻¹ ∈ O := (hOL _).2 hcoefImpl
  rw [← O.valuation_le_one_iff, map_inv₀ (algebraMap L K), map_inv₀ O.valuation, ← hc] at hinv
  have realInProof_32 : O.valuation (aeval u P) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact hNeInProof
  have h1 : (O.valuation (aeval u P))⁻¹ * O.valuation (aeval u P) ≤ 1 * O.valuation (aeval u P) :=
    mul_le_mul' hinv le_rfl
  rw [inv_mul_cancel₀ realInProof_32, one_mul] at h1
  exact absurd (h1.trans_lt hlt) (lt_irrefl 1)

theorem finiteDimensionalIntermediateField_10 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {v : Fin g → K} {θ : K}
    {f : Polynomial (MvPolynomial (Fin g) L)} (hadj : IntermediateField.adjoin L (Set.range v ∪ {θ}) = ⊤)
    (hmonImpl : f.Monic) (oneLeExpExp : f.eval₂ (MvPolynomial.aeval v).toRingHom θ = 0) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range v)) K := by
  set E := IntermediateField.adjoin L (Set.range v)
  let submoduleZMod_6 : Fin g → E := fun j => ⟨v j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hcomp : (algebraMap E K).comp (MvPolynomial.aeval (R := L) submoduleZMod_6).toRingHom = (MvPolynomial.aeval (R := L) v).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp [submoduleZMod_6]
    · simp [submoduleZMod_6]
  have hθ : IsIntegral E θ := by
    refine ⟨f.map (MvPolynomial.aeval (R := L) submoduleZMod_6).toRingHom, hmonImpl.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact oneLeExpExp
  have htop : IntermediateField.adjoin E {θ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective L
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top]
    exact hadj
  have hfin : FiniteDimensional E (IntermediateField.adjoin E {θ}) := IntermediateField.adjoin.finiteDimensional hθ
  haveI : FiniteDimensional E (⊤ : IntermediateField E K) := htop ▸ hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem algebraMapEqAeval_12 {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
    [Algebra K K'] {b : L →+* L'} (hb : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K)) {g : ℕ}
    (u : Fin g → K) (P : MvPolynomial (Fin g) L) :
    algebraMap K K' (aeval u P) = aeval (algebraMap K K' ∘ u) (P.map b) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map, hb]

theorem valuationLeOne_104 {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (distCone : CharZeroMatrixCondition) {w' : HeightOneSpectrum (𝓞 L')} {O' : Subalgebra (𝓞 L') K'} {T : Fin g → K'} {φ : K'}
    (hchart : Neron.CommGroupTopologicalSpaceOpenData w' O' T) (hConstantCoeffEqZero : φ ≠ 0) (hφ' : φ⁻¹ ∈ O') {c : L'}
    (hc : c ∈ Neron.smoothMultipliers L' (𝓞 L')
      (φ • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (T j))) :
    w'.valuation L' c ≤ 1 := by
  have hreg := hc O' hchart.smooth fun r => by
    first
    | exact O'.algebraMap_mem r
    | (rw [← IsScalarTower.algebraMap_apply]; exact O'.algebraMap_mem r)
  obtain ⟨G, hG, heq⟩ := NumberFieldMvPolynomialCondition_5.exteriorPowerIdentity_2 O'.toSubring T hchart.span _ hreg
  have hι : exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (T j)) ≠ 0 := by
    have := ((distCone L' K' g T).2.1).1 hchart.indep
    simpa [natDegreeIdentity] using this
  rw [smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at heq
  have hAddBound_29 : algebraMap L' K' c * φ = G := sub_eq_zero.1 (heq.resolve_right hι)
  have hOneBound_27 : algebraMap L' K' c ∈ O' := by
    have : algebraMap L' K' c = G * φ⁻¹ := by rw [← hAddBound_29, mul_assoc, mul_inv_cancel₀ hConstantCoeffEqZero, mul_one]
    rw [this]
    exact O'.mul_mem hG hφ'
  exact (hchart.above c).1 hOneBound_27

theorem coordIsTranscendenceBasis (hA : IsAlgebraicRangeCondition) (hB : TopFormModelFiniteDimensional) (distCone : CharZeroMatrixCondition) : TopFormModelHeightOneSpectrum := by
  intro L K F _ _ _ _ _ _ a ψ hclImpl g m
  classical
  have halg := hA L K F a ψ hclImpl
  set u : Fin g → K := fun j => (m.coord j : K) with hu
  have htbImpl : IsTranscendenceBasis L u := m.isTranscendenceBasis
  have hind : AlgebraicIndependent L u := htbImpl.1
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K := hB L K g m
  obtain ⟨θ, f, A, B, D, hadj, hmonImpl, oneLeExpExp, hrootsInProof_8, hD⟩ :=
    NumberFieldMvPolynomialCondition_8.intermediateFieldAdjoin_15 L K g u hind hfin
  set φ : K := (m.coeff : K) with hDerivativeIdentity_4
  have hφ : φ ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  obtain ⟨P₁, hP₁, hs₁⟩ := pNeIsIntegral hind (Algebra.IsAlgebraic.isAlgebraic φ)
  obtain ⟨P₂, hP₂, hs₂⟩ := pNeIsIntegral hind (Algebra.IsAlgebraic.isAlgebraic φ⁻¹)
  obtain ⟨d₁, hd₁⟩ := MvPolynomial.ne_zero_iff.1 hP₁
  obtain ⟨d₂, hd₂⟩ := MvPolynomial.ne_zero_iff.1 hP₂
  let s : Fin 2 → K := ![aeval u P₁ * φ, aeval u P₂ * φ⁻¹]
  let e : (P₁.support ⊕ P₂.support) ⊕ Fin 2 → L :=
    Sum.elim (Sum.elim (fun d => P₁.coeff d) (fun d => P₂.coeff d)) ![(P₁.coeff d₁)⁻¹, (P₂.coeff d₂)⁻¹]
  have hint : ∀ i, IsIntegral (Algebra.adjoin L (Set.range u)) (s i) := by
    intro i
    fin_cases i
    · exact hs₁
    · exact hs₂
  obtain ⟨S, hS⟩ := NumberFieldMvPolynomialCondition_8.goodReductionInProof L K g u θ f A B D (Fin 2) _ s e htbImpl halg hadj oneLeExpExp hD hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' c hc hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hcomp : IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨linearIndependentInProof_55, hIntermediateFieldEqTop_5, hPolynomialIdentity_9, hf, hB', hDle, hHBAlgebraMap, he, hs⟩ := hS L' K' b (algebraMap K K') hcomp w' hw'
  have hcomapEq : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) K' :=
    finiteDimensionalIntermediateField_10 hIntermediateFieldEqTop_5 (hmonImpl.map _) hPolynomialIdentity_9
  obtain ⟨O, setInProof_4, hOL, hrank⟩ := Arithmetic.AbelianHeights.valuationMembershipValuation L' K' g (algebraMap K K' ∘ u) w' linearIndependentInProof_55
    (Algebra.IsAlgebraic.of_finite _ _)
  have hMvPolynomial_7 : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) hrootsInProof_8
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨hvalImpl, hres⟩ := NumberFieldMvPolynomialCondition_8.neronHrankHsupp L' K' g (algebraMap K K' ∘ u) (algebraMap K K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O hIntermediateFieldEqTop_5 (hmonImpl.map _) hPolynomialIdentity_9 hMvPolynomial_7
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using hDle d)
    (by obtain ⟨d, hd⟩ := hHBAlgebraMap; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    setInProof_4 hOL hrank
  obtain ⟨O', hDomRestrict, hchart⟩ := Neron.valuationSubringInProof_21 L' K' g w' O (algebraMap K K' ∘ u) linearIndependentInProof_55 hcomapEq setInProof_4 hvalImpl hres
  have hcoefImpl : ∀ (P : MvPolynomial (Fin g) L), (∀ d ∈ P.support, w'.valuation L' (b (P.coeff d)) ≤ 1) →
      ∀ d, w'.valuation L' ((P.map b).coeff d) ≤ 1 := by
    intro P hP d
    rw [MvPolynomial.coeff_map]
    by_cases hd : d ∈ P.support
    · exact hP d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, map_zero]
      exact zero_le'
  have hunit : ∀ (x : L), x ≠ 0 → w'.valuation L' (b x) ≤ 1 → w'.valuation L' (b x⁻¹) ≤ 1 →
      w'.valuation L' (b x) = 1 := by
    intro x hx h1 h2
    have hprodImpl : w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : _) = w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) := hprodImpl.symm
      _ ≤ w'.valuation L' (b x) * 1 := mul_le_mul' le_rfl h2
      _ = w'.valuation L' (b x) := mul_one _
  have hv₁ : O.valuation (aeval (algebraMap K K' ∘ u) (P₁.map b)) = 1 :=
    valuationEqOne_26 linearIndependentInProof_55 setInProof_4 hOL hvalImpl (hcoefImpl P₁ fun d hd => he (Sum.inl (Sum.inl ⟨d, hd⟩)))
      (d₀ := d₁) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₁ (he (Sum.inl (Sum.inl ⟨d₁, MvPolynomial.mem_support_iff.2 hd₁⟩))) (he (Sum.inr 0)))
  have hv₂ : O.valuation (aeval (algebraMap K K' ∘ u) (P₂.map b)) = 1 :=
    valuationEqOne_26 linearIndependentInProof_55 setInProof_4 hOL hvalImpl (hcoefImpl P₂ fun d hd => he (Sum.inl (Sum.inr ⟨d, hd⟩)))
      (d₀ := d₂) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₂ (he (Sum.inl (Sum.inr ⟨d₂, MvPolynomial.mem_support_iff.2 hd₂⟩))) (he (Sum.inr 1)))
  have hb' : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K) := hcomp.1.symm
  have hmem : ∀ (P : MvPolynomial (Fin g) L) (x : K), O.valuation (aeval (algebraMap K K' ∘ u) (P.map b)) = 1 →
      algebraMap K K' (aeval u P * x) ∈ O → algebraMap K K' x ∈ O := by
    intro P x hvImpl hx
    rw [map_mul, algebraMapEqAeval_12 hb'] at hx
    rw [← O.valuation_le_one_iff] at hx ⊢
    rwa [map_mul, hvImpl, one_mul] at hx
  have hPowerSeriesIdentity_5 : algebraMap K K' φ ∈ O := hmem P₁ φ hv₁ (hs O setInProof_4 0)
  have hAlgebraMapEqBy_60 : (algebraMap K K' φ)⁻¹ ∈ O := by
    rw [← map_inv₀]
    exact hmem P₂ φ⁻¹ hv₂ (hs O setInProof_4 1)
  refine valuationLeOne_104 distCone hchart ((map_ne_zero _).2 hφ)
    (by rw [← SetLike.mem_coe, hDomRestrict]; exact hAlgebraMapEqBy_60) ?_
  exact hc

end Arithmetic.AbelianHeights.Dual.TopFormModelHeightOneSpectrum

namespace Arithmetic.AbelianHeights.Dual

public theorem arithmeticAbelianHeights_188 : ArithmeticAbelianHeightsCondition_295 :=
  TopFormModelHeightOneSpectrum.coordIsTranscendenceBasis TopFormModelHeightOneSpectrum.linearIndependentAlgebraMap TopFormModelHeightOneSpectrum.haveIIsFractionRing_4

end Arithmetic.AbelianHeights.Dual
