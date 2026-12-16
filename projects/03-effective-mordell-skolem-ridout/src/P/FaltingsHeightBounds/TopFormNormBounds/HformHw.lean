module
public import P.FaltingsHeightBounds.GoodReduction.LogLeNormalizedLogAbs
public import P.FaltingsHeightBounds.ThetaAffineCharts.LamMemO

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open IsDedekindDomain NumberField MvPolynomial KaehlerDifferential MatrixPrimesCondition

private theorem algebraMapLeT (kInProof_3 : NumberFieldHeightOneSpectrum_9) (hclosedInProof_7 : NumberFieldHeightOneSpectrum_10)
    (hLog : NumberFieldHeightOneSpectrum_17) (kInProof_5 : NumberFieldTopFormModelCondition_3) (kInProof_4 : NumberFieldTopFormModelCondition_4)
    (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : CharZeroDerivationRankGermData g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (m m₀ : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (a : L) (N₁ δ : ℕ) (hN₁ : 0 < N₁)
    (kInProof : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0)
    (hInt : NumberFieldIntermediateField_4 hM ρ y m₀ N₁) (lKCondition : LKCondition hM ρ δ)
    (hform : TopFormModel.natDegreeIdentity m = algebraMap L (intermediateFieldInProof_4 hM ρ) a • TopFormModel.natDegreeIdentity m₀)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
    (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (intermediateFieldInProof_4 hM ρ) K']
    [IsScalarTower L L' K'] [IsScalarTower L (intermediateFieldInProof_4 hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L'))
    (hinj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom L (intermediateFieldInProof_4 hM ρ) K') (IsScalarTower.toAlgHom L L' K')))
    (htop : IntermediateField.adjoin L' (Set.range (algebraMap (intermediateFieldInProof_4 hM ρ) K')) = ⊤)
    (hw' : IsAbovePlace w w') :
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
      (m.inLogLatticeAlgebraMap w w' O).Nonempty ∧ ∀ t ∈ m.inLogLatticeAlgebraMap w w' O,
        Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
          Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
  set r : CharZeroDerivationRankGermData g M → K' := fun c =>
    algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c) with aevalCoeff_6
  have hIntermediateFieldEqTop_24 : IntermediateField.adjoin L' (Set.range r) = ⊤ := intermediateFieldEqTop_18 hM ρ htop
  have hr0 : r (arithmeticAbelianHeights_5 hM) = 1 := by
    simp only [aevalCoeff_6, oneIdentity_59 hM ρ kInProof, map_one]
  have hx : IsTranscendenceBasis L' fun j =>
      algebraMap (intermediateFieldInProof_4 hM ρ) K' (m.coord j : intermediateFieldInProof_4 hM ρ) :=
    isTranscendenceBasisGtAlgebraMap (fun j => (m.coord j : intermediateFieldInProof_4 hM ρ))
      m.isTranscendenceBasis hinj htop
  obtain ⟨L'', _, _, _, K'', _, _, _, _, _, _, w'', aaImpl, hLKInProof_2, hLKInProof, haaImpl, hx0, hu, hIsIntegralIdentity_14⟩ :=
    hclosedInProof_7 L' K' g (CharZeroDerivationRankGermData g M) r (arithmeticAbelianHeights_5 hM) _ w' hIntermediateFieldEqTop_24 hr0 hx
  let _ : Algebra L L'' := ((algebraMap L' L'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower L L' L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (intermediateFieldInProof_4 hM ρ) K'' :=
    ((algebraMap K' K'').comp (algebraMap (intermediateFieldInProof_4 hM ρ) K')).toAlgebra
  let _ : Algebra L K'' := ((algebraMap L' K'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower (intermediateFieldInProof_4 hM ρ) K' K'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower L L'' K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) = algebraMap L'' K'' (algebraMap L' L'' (algebraMap L L' c))
    exact IsScalarTower.algebraMap_apply L' L'' K'' _
  have _ : IsScalarTower L (intermediateFieldInProof_4 hM ρ) K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) =
      algebraMap K' K'' (algebraMap (intermediateFieldInProof_4 hM ρ) K' (algebraMap L _ c))
    rw [← IsScalarTower.algebraMap_apply L (intermediateFieldInProof_4 hM ρ) K',
      IsScalarTower.algebraMap_apply L L' K', ← IsScalarTower.algebraMap_apply L' K' K'']
  have hw'' : IsAbovePlace w w'' := isAbovePlaceW hw' hLKInProof_2
  set u : Fin g → K'' := fun j => algebraMapIntermediateField hM ρ (aaImpl j.succ) / algebraMapIntermediateField hM ρ (aaImpl 0)
    with starProjectionInProof
  have hu' : AlgebraicIndependent L'' u := hu
  have hValueNonneg_37 : algebraMapIntermediateField hM ρ (aaImpl 0) ≠ (0 : K'') := hx0
  have hIntermediateFieldAdjoin_4 : IntermediateField.adjoin L''
      (Set.range (algebraMap (intermediateFieldInProof_4 hM ρ) K'')) = ⊤ :=
    intermediateFieldEqTop_28 (L' := L') (K := intermediateFieldInProof_4 hM ρ) (K' := K') htop hLKInProof
  obtain ⟨hfd, hrank⟩ := lKCondition L'' K'' aaImpl hIntermediateFieldAdjoin_4 hu'
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L'' (Set.range u)) K'' := by
    haveI := hfd
    infer_instance
  obtain ⟨valuationSubringK, setInProof_4, hLKInProof_4, hLKInProof_3⟩ := kInProof_3 L'' K'' g u w'' hu' halg
  obtain ⟨l, hl, valuationInProof_86⟩ := primeLtOne_2 w
  have hWEqBy : w''.valuation L'' (l : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'') l]
    exact (hw'' _).2 valuationInProof_86
  have hlq : (l : L'') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  obtain ⟨hLInProof_17, hLInProof_19⟩ := hLKInProof_3 (l : L'') hlq hWEqBy
  have differentiableOnEqExp := hLog L'' K'' g δ l u w'' (l : L'') valuationSubringK hl hWEqBy hu' hfd hrank setInProof_4 hLKInProof_4 hlq hWEqBy
    hLInProof_17 hLInProof_19
  obtain ⟨bbImpl, hyb, hsup, hMaxBound_3⟩ := finitePlaceDistinct w y hy
  obtain ⟨B, hB⟩ := kaehlerDifferentialIdentity (k := L'') u hu' halg
  have hExteriorPowerIdentity : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) = exteriorPower.ιMulti K'' g B := by
    congr 1
    funext j
    exact (hB j).symm
  obtain ⟨γ, hKInProof_2⟩ : ∃ γ : K'', γ =
      algebraMap (intermediateFieldInProof_4 hM ρ) K'' (m₀.coeff : intermediateFieldInProof_4 hM ρ) *
        B.det (fun j => D L'' K'' (algebraMap (intermediateFieldInProof_4 hM ρ) K''
          (m₀.coord j : intermediateFieldInProof_4 hM ρ))) := ⟨_, rfl⟩
  have hLEqExteriorPower : m₀.algebraMapCoeff L'' K'' = γ • exteriorPower.ιMulti K'' g B := by
    rw [TopFormModel.algebraMapCoeff, exteriorPowerEqDet B, smul_smul, hKInProof_2]
  have hγ : γ ≠ 0 := by
    rw [hKInProof_2]
    refine mul_ne_zero ?_ (detNeZero_13 B _ (submoduleEqTop_3 _ ?_))
    · refine (map_ne_zero_iff _ (algebraMap (intermediateFieldInProof_4 hM ρ) K'').injective).2 ?_
      intro h
      exact m₀.coeff_ne_zero (by simpa using h)
    · exact isAlgebraicGtAlgebraMap_2 (fun j => (m₀.coord j : intermediateFieldInProof_4 hM ρ))
        m₀.isTranscendenceBasis.isAlgebraic_field hIntermediateFieldAdjoin_4
  have hLDistinct_2 : m₀.algebraMapCoeff L'' K'' ≠ 0 := by
    rw [hLEqExteriorPower]
    exact smul_ne_zero hγ (exteriorPowerNeZero B)
  obtain ⟨Y, hKAlgebraMap⟩ : ∃ Y : K'', Y = algebraMap L K'' (y bbImpl ^ 2) := ⟨_, rfl⟩
  have hY : Y ≠ 0 := by
    rw [hKAlgebraMap]
    exact (map_ne_zero_iff _ (algebraMap L K'').injective).2 (pow_ne_zero 2 hyb)
  obtain ⟨β, hKInProof_3⟩ : ∃ β : K'', β = (Y * γ)⁻¹ := ⟨_, rfl⟩
  have hβ : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) =
      β • (algebraMap L K'' (y bbImpl ^ 2) • m₀.algebraMapCoeff L'' K'') := by
    rw [hExteriorPowerIdentity, hLEqExteriorPower, ← hKAlgebraMap, smul_smul, smul_smul, hKInProof_3, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero hY hγ), one_smul]
  have hI := hInt L'' K'' bbImpl aaImpl β hyb hValueNonneg_37 hLDistinct_2 hβ
  have hcst : ∀ e : L'', w''.valuation L'' e ≤ 1 → algebraMap L'' K'' e ∈ valuationSubringK :=
    fun e he => (hLKInProof_4 e).2 he
  have hUMemO : ∀ j, u j ∈ valuationSubringK := by
    intro j
    have h := (setInProof_4 (X j)).2 (by
      intro d
      rw [MvPolynomial.coeff_X']
      split_ifs
      · simp
      · simp)
    simpa using h
  have hMulMemO : (N₁ : K'') * β ∈ valuationSubringK := by
    refine zMemO_5 valuationSubringK _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨evalInProof, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩))
    · refine hcst _ ?_
      exact w''.valuation_le_one ⟨(e : L''), e.2⟩
    · exact hcst _ (haaImpl _ _)
    · show algebraMap L K'' (y c / y bbImpl) ∈ valuationSubringK
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      exact hcst _ ((wIffValuation hw'' _).2 (hMaxBound_3 c))
    · refine zMemO_5 valuationSubringK _ ?_ _ (hIsIntegralIdentity_14 c)
      rintro t (⟨e, he, rfl⟩ | ⟨j, rfl⟩)
      · exact hcst e he
      · exact hUMemO j
  have mvPowerSeriesPderiv := kInProof_4 g L (intermediateFieldInProof_4 hM ρ) m m₀ a L'' K'' hform
  have hWInProof_4 : ∀ t ∈ m.inLogLatticeAlgebraMap w w'' valuationSubringK,
      Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
        Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
    rintro t ⟨c, hc, hinImpl, rfl⟩
    have hC : algebraMap L'' K'' c ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap L'' K'').injective]
      exact hc
    have hmem := lamMemO valuationSubringK u B hB _ _ (algebraMap L K'' a) β Y (algebraMap L'' K'' c)
      ((l : K'') ^ (if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2))) (N₁ : K'')
      mvPowerSeriesPderiv (hKAlgebraMap ▸ hβ) hMulMemO differentiableOnEqExp hC hY hinImpl
    set E := if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2) with hE
    have hint : w''.valuation L'' (algebraMap L L'' (((l ^ E : ℕ) : L) * N₁ * a) /
        (c * algebraMap L L'' (y bbImpl ^ 2))) ≤ 1 := by
      refine (hLKInProof_4 _).1 ?_
      convert hmem using 1
      simp only [map_div₀, map_mul, map_natCast, map_pow, Nat.cast_pow, hKAlgebraMap,
        ← IsScalarTower.algebraMap_apply L L'' K'']
    rw [hsup]
    have hdvd : l ^ E * N₁ ∣ N₁ * δ.factorial ^ (4 * g) := by
      rw [mul_comm (l ^ E)]
      exact mul_dvd_mul_left _ (padicValNatDvdFactorial g δ l hl)
    exact logLeNormalizedLogAbs hw'' a (y bbImpl) c (l ^ E) N₁ _ ha hyb hc
      (pow_ne_zero _ hl.ne_zero) hN₁.ne'
      (mul_ne_zero hN₁.ne' (pow_ne_zero _ (Nat.factorial_ne_zero _))) hdvd hint
  obtain ⟨hIsIntegralIdentity_13, hIntermediateFieldL⟩ := kInProof_5 g L (intermediateFieldInProof_4 hM ρ) m w _ L' L'' K' K'' w' w'' valuationSubringK
    hLKInProof_2 hLKInProof_4 hWInProof_4
  have complexInProof_7 := idealNeValuation w
  have hLogBound_45 : ((Ideal.absNorm w.asIdeal : ℕ) : L'') ≠ 0 := by
    rw [← map_natCast (algebraMap L L'')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L'').injective]
    exact complexInProof_7.1
  have hWEqBy_3 : w''.valuation L'' ((Ideal.absNorm w.asIdeal : ℕ) : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'')]
    exact (hw'' _).2 complexInProof_7.2
  obtain ⟨carrierInProof_29, -⟩ := hLKInProof_3 _ hLogBound_45 hWEqBy_3
  have hValuedStrictBound : ∀ x : K', ∃ k : ℕ,
      algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ valuationSubringK.comap (algebraMap K' K'') := by
    intro x
    obtain ⟨k, hk⟩ := carrierInProof_29 (algebraMap K' K'' x)
    refine ⟨k, ?_⟩
    change algebraMap K' K'' (algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x) ∈ valuationSubringK
    convert hk using 1
    simp only [map_mul, map_pow, map_natCast]
  refine ⟨valuationSubringK.comap (algebraMap K' K''), hIsIntegralIdentity_13, hValuedStrictBound, ?_, hIntermediateFieldL⟩
  have hxneImpl : ∀ j, algebraMap (intermediateFieldInProof_4 hM ρ) K' (m.coord j : intermediateFieldInProof_4 hM ρ) ≠ 0 :=
    fun j => hx.1.ne_zero j
  set mulEqOneCommIsNilpotent : Fin g → K'ˣ := fun j => Units.mk0 _ (hxneImpl j)
  obtain ⟨k, hk⟩ := hValuedStrictBound (algebraMap (intermediateFieldInProof_4 hM ρ) K' (m.coeff : intermediateFieldInProof_4 hM ρ) *
    ∏ j, (mulEqOneCommIsNilpotent j : K'))
  have hIdealDistinct_14 : ((Ideal.absNorm w.asIdeal : ℕ) : L') ≠ 0 := by
    rw [← map_natCast (algebraMap L L')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L').injective]
    exact complexInProof_7.1
  refine ⟨_, ((Ideal.absNorm w.asIdeal : ℕ) : L')⁻¹ ^ k, pow_ne_zero _ (inv_ne_zero hIdealDistinct_14),
    ⟨1, fun _ => _, fun _ => mulEqOneCommIsNilpotent, fun _ => hk, ?_⟩, rfl⟩
  rw [TopFormModel.algebraMapCoeff, Fin.sum_univ_one, smul_smul]
  dsimp only
  rw [show (fun j => D L' K' (algebraMap (intermediateFieldInProof_4 hM ρ) K'
      (m.coord j : intermediateFieldInProof_4 hM ρ))) = fun j => D L' K' ((mulEqOneCommIsNilpotent j : K'ˣ) : K') from rfl,
    exteriorPowerIdentity_3]
  congr 1
  rw [← mul_assoc, IsScalarTower.algebraMap_apply L L' K', ← map_mul, map_pow, map_natCast,
    ← mul_pow, inv_mul_cancel₀ hIdealDistinct_14, one_pow, map_one, one_mul]

theorem hformHw : ArithmeticAbelianHeightsCondition_85 := by
  intro kInProof_3 hclosedInProof_7 hLog kInProof_5 kInProof_4 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ kInProof hy ha hN₁ hInt
    lKCondition hform w L' _ _ _ K' _ _ _ _ _ _ w' hinj htop hw'
  exact algebraMapLeT kInProof_3 hclosedInProof_7 hLog kInProof_5 kInProof_4 g M hM L y F ρ m m₀ a N₁ δ hN₁ kInProof
    hy ha hInt lKCondition hform w L' K' w' hinj htop hw'

end Arithmetic.AbelianHeights
