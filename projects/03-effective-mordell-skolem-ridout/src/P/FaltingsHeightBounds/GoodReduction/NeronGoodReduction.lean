module
public import P.FaltingsHeightBounds.GoodReduction.GoodReduction2
public import P.FaltingsHeightBounds.GoodReduction.HformHchart
public import P.FaltingsHeightBounds.GoodReduction.CharZeroHasTrdegConditionShift
public import P.FaltingsHeightBounds.GoodReduction.MvPolynomialIntermediateField
public import P.FaltingsHeightBounds.GoodReduction.NeronHrankHsupp
public import P.FaltingsHeightBounds.GoodReduction.GoodReduction

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_8
open NumberField IsDedekindDomain MvPolynomial

variable {g M : ℕ} {hM : 0 < M} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}

theorem oneIdentity_59 (hρ : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0) :
    expInProof_10 hM ρ (arithmeticAbelianHeights_5 hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem intermediateFieldEqTop_47 : IntermediateField.adjoin L (Set.range (expInProof_10 hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (intermediateFieldInProof_4 hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem algebraMapIdentity_407 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    [Algebra (intermediateFieldInProof_4 hM ρ) K'] (j : L →+* L')
    (hj : (algebraMap L' K').comp j =
      (algebraMap (intermediateFieldInProof_4 hM ρ) K').comp (algebraMap L (intermediateFieldInProof_4 hM ρ)))
    (a : CharZeroDerivationRankGermData g M → L) :
    algebraMapIntermediateField hM ρ (fun c => j (a c)) = algebraMap (intermediateFieldInProof_4 hM ρ) K'
      (∑ c, algebraMap L (intermediateFieldInProof_4 hM ρ) (a c) * expInProof_10 hM ρ c) := by
  simp only [algebraMapIntermediateField, map_sum, map_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← RingHom.comp_apply (algebraMap L' K') j, hj, RingHom.comp_apply]

theorem intermediateFieldAlgebraMap_2 (a : CharZeroDerivationRankGermData g M → L) :
    algebraMapIntermediateField hM ρ (L' := L) (K' := intermediateFieldInProof_4 hM ρ) a =
      ∑ c, algebraMap L (intermediateFieldInProof_4 hM ρ) (a c) * expInProof_10 hM ρ c := by
  simp [algebraMapIntermediateField]

theorem algebraMapEqOne_61 (hρ : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0) :
    ∑ c, algebraMap L (intermediateFieldInProof_4 hM ρ)
      (if c = arithmeticAbelianHeights_5 hM then 1 else 0) * expInProof_10 hM ρ c = 1 := by
  simp [apply_ite, ite_mul, oneIdentity_59 hρ]

theorem neron (hA : CharZeroHasTrdegCondition) (hP : CharZeroAlgebraicIndependent_8) (hU : NumberFieldHeightOneSpectrum_14)
    (hG : GoodReductionImpl) : NumberFieldMvPolynomialCondition_8 := by
  intro kInProof_3 _ arithmeticEffectiveForm_62 _ g M hM L _ _ F _ _ ρ δ hρ hdegImpl halg htrImpl
  obtain ⟨monotoneIterateOfIdLeAckLe, hind, hint⟩ := hA L (intermediateFieldInProof_4 hM ρ) g _ (expInProof_10 hM ρ)
    intermediateFieldEqTop_47 htrImpl
  obtain ⟨u, hu⟩ : ∃ u : Fin g → intermediateFieldInProof_4 hM ρ,
      u = fun j => ∑ c, algebraMap L _ (monotoneIterateOfIdLeAckLe j c) * expInProof_10 hM ρ c := ⟨_, rfl⟩
  rw [← hu] at hind hint
  let a' : Fin (g + 1) → CharZeroDerivationRankGermData g M → L :=
    Fin.cons (fun c => if c = arithmeticAbelianHeights_5 hM then 1 else 0) monotoneIterateOfIdLeAckLe
  have hMatrixIdentity_20 : ∑ c, algebraMap L (intermediateFieldInProof_4 hM ρ) (a' 0 c) * expInProof_10 hM ρ c = 1 :=
    algebraMapEqOne_61 hρ
  have hAlgebraMapIntermediateField : ∀ i, ∑ c, algebraMap L (intermediateFieldInProof_4 hM ρ) (a' i.succ c) *
      expInProof_10 hM ρ c = u i := fun i => by simp [a', hu]
  have hu' : (fun i : Fin g => algebraMapIntermediateField hM ρ (L' := L) (K' := intermediateFieldInProof_4 hM ρ)
      (a' i.succ) / algebraMapIntermediateField hM ρ (a' 0)) = u := by
    funext i
    rw [intermediateFieldAlgebraMap_2, intermediateFieldAlgebraMap_2, hMatrixIdentity_20, div_one, hAlgebraMapIntermediateField]
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u))
      (intermediateFieldInProof_4 hM ρ) := by
    have h := (hdegImpl L (intermediateFieldInProof_4 hM ρ) a' (by simp) (by rw [hu']; exact hind)).1
    rwa [hu'] at h
  have htbImpl : IsTranscendenceBasis L u := by
    obtain ⟨x, hx⟩ := htrImpl
    exact hind.isTranscendenceBasis_of_trdeg_le_of_finite hx.cardinalMk_eq_trdeg.ge
  obtain ⟨θ, f, A, B, D, hadj, hmonImpl, oneLeExpExp, hrootsInProof_8, hD⟩ := hP L _ g u hind hfin
  obtain ⟨S, hS⟩ := hG L (intermediateFieldInProof_4 hM ρ) g u θ f A B D (CharZeroDerivationRankGermData g M)
    (Fin g × CharZeroDerivationRankGermData g M) (expInProof_10 hM ρ) (fun p => monotoneIterateOfIdLeAckLe p.1 p.2) htbImpl halg hadj oneLeExpExp hD
    hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hc : IsCompositum b (algebraMap L (intermediateFieldInProof_4 hM ρ)) (algebraMap L' K')
      (algebraMap (intermediateFieldInProof_4 hM ρ) K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨linearIndependentInProof_55, hIntermediateFieldEqTop_5, hPolynomialIdentity_9, hf, hB', hDle, hHBAlgebraMap, he, hs⟩ :=
    hS L' K' b (algebraMap _ K') hc w' hw'
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap (intermediateFieldInProof_4 hM ρ) K').comp
    (algebraMap L (intermediateFieldInProof_4 hM ρ))).toAlgebra
  haveI : IsScalarTower L (intermediateFieldInProof_4 hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hj x).symm
  let a'' : Fin (g + 1) → CharZeroDerivationRankGermData g M → L' := fun i c => b (a' i c)
  have hlinImpl : ∀ i, algebraMapIntermediateField hM ρ (K' := K') (a'' i) = algebraMap _ K'
      (∑ c, algebraMap L (intermediateFieldInProof_4 hM ρ) (a' i c) * expInProof_10 hM ρ c) :=
    fun i => algebraMapIdentity_407 b hj (a' i)
  have hT : (fun i : Fin g => algebraMapIntermediateField hM ρ (K' := K') (a'' i.succ) /
      algebraMapIntermediateField hM ρ (K' := K') (a'' 0)) = algebraMap _ K' ∘ u := by
    funext i
    rw [hlinImpl, hlinImpl, hMatrixIdentity_20, map_one, div_one, hAlgebraMapIntermediateField]
    rfl
  have htop := NumberFieldMvPolynomialCondition_5.intermediateFieldEqTop_12 b hc
  have hcomapEq : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap _ K' ∘ u))) K' := by
    have h := (hdegImpl L' K' a'' htop (by rw [hT]; exact linearIndependentInProof_55)).1
    rwa [hT] at h
  obtain ⟨O, setInProof_4, hOL, hrank⟩ := kInProof_3 L' K' g (algebraMap _ K' ∘ u) w' linearIndependentInProof_55
    (Algebra.IsAlgebraic.of_finite _ _)
  have hMvPolynomial_7 : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) hrootsInProof_8
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨hvalImpl, hres⟩ := hU L' K' g (algebraMap _ K' ∘ u) (algebraMap _ K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O hIntermediateFieldEqTop_5 (hmonImpl.map _) hPolynomialIdentity_9 hMvPolynomial_7
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using hDle d)
    (by obtain ⟨d, hd⟩ := hHBAlgebraMap; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    setInProof_4 hOL hrank
  obtain ⟨O', hDomRestrict, hchart⟩ := arithmeticEffectiveForm_62 L' K' g w' O (algebraMap _ K' ∘ u) linearIndependentInProof_55 hcomapEq setInProof_4 hvalImpl hres
  refine ⟨a'', 0, 1, O', by simp, ?_, ?_, ?_, ?_⟩
  · intro i c
    refine Fin.cases ?_ (fun i => ?_) i
    · by_cases h : c = arithmeticAbelianHeights_5 hM <;> simp [a'', a', h]
    · simpa [a'', a'] using he (i, c)
  · rw [hlinImpl, hMatrixIdentity_20, map_one]
    exact one_ne_zero
  · intro c
    rw [hlinImpl, hMatrixIdentity_20, map_one, div_one, ← SetLike.mem_coe, hDomRestrict]
    exact hs O setInProof_4 c
  · convert hchart using 1
    rw [← hT]
    funext i
    simp

end Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_8

namespace Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4

public theorem neronGoodReduction : NumberFieldMvPolynomialCondition_8 :=
  NumberFieldMvPolynomialCondition_8.neron NumberFieldMvPolynomialCondition_8.equivFinIsIntegral NumberFieldMvPolynomialCondition_8.intermediateFieldAdjoin_15
    NumberFieldMvPolynomialCondition_8.neronHrankHsupp NumberFieldMvPolynomialCondition_8.goodReductionInProof

end Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4
