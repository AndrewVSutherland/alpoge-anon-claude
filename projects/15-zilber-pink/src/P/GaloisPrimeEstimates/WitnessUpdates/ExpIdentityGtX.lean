module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ResXEq
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisPrimeEstimates.WitnessUpdates.LoUpdate
public import P.GaloisPrimeEstimates.WitnessUpdates.ExistsValuationSubringAlgebraic
public import P.GaloisPrimeEstimates.WitnessUpdates.AlgebraicNumbersIdentity
public import P.GaloisPrimeEstimates.WitnessUpdates.Small
public import P.GaloisReductionEstimates.LiftingModels.PowIdentity
public import P.GaloisPrimeEstimates.WitnessUpdates.ElimPos

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof}
  {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'} {hLEquiv : L ≃ₐ[ℚ] L} in
theorem ValuationSubringAlgebraicNumbersNe_2.singleIdentity_87 (Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv)
    (existsValuationSubringAlgebraic : ∀ q, 2 * matrixInProof_92 sc g ≤ q →
      (w.res p).ValuationLamCondition Bd.E.cur.D.saturatedFiltration OnePoint.infty q ≤ Bd.E.hyyHy (6 * Bd.E.curInProof * √sc.T)) :
    ∃ S : NeZeroAlgebraicNumbersResData w sc g c (TopGoodCutEqnData x y) (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y) Bd.C p,
      S.D = Bd.D ∧ S.E = Bd.E ∧ S.realInProof = realInProof ∧ S.xs = Bd.singleInProof ∧ S.us = Bd.unitsEqMul_2 ∧ S.u' = Bd.u' := by
  obtain ⟨B, TrdegSubmoduleCondition, matrixInProof_129, hB, hBX, matrixInProof_88, hBindLeMatrix, negY, resTop_2, resTop_3, resMatrix_2, topInProof_13, topInProof_12⟩ := Bd.powIdentity_45
  obtain ⟨-, hLo_2, hXD, hLo, -, hYEqMul, -, -⟩ := Bd.hD
  obtain ⟨-, -, hXE, hLo_3, -, hYE, -, -⟩ := Bd.hE
  have hT : (0 : ℝ) < realInProof := lt_of_lt_of_le (by norm_num) K.hRealBound
  refine ⟨{
      D := Bd.D
      E := Bd.E
      X_eq := hXE.trans hXD.symm
      prodSingleGt := hYE.trans hYEqMul.symm
      hDivisorsImageIdentity := hLo_3.trans hLo.symm
      hEqInProof_2 := Bd.hEqInProof_2
      hEqInProof_7 := Bd.hEqInProof_7
      hDivisorsImageIdentity_2 := hLo_2
      realInProof := realInProof
      hRealBound := K.hRealBound
      T_eq := K.T_eq
      B := B
      hB := hB
      TrdegSubmoduleCondition := TrdegSubmoduleCondition
      hBX := hBX
      matrixInProof_129 := matrixInProof_129
      matrixInProof_88 := matrixInProof_88
      xs := Bd.singleInProof
      toExtInProof_3 := Bd.singleInProof_11
      us := Bd.unitsEqMul_2
      toExtInProof_6 := Bd.algebraicNumbersPos
      u' := Bd.u'
      toExtInProof_5 := Bd.algebraicNumbersPos_3
      resIdentity_12 := Bd.resIdentity_12
      resIdentity_15 := Bd.resIdentity_15
      lowIdentity := Bd.lowIdentity
      resLePow := Bd.resLePow
      resLePow_3 := Bd.resLePow_3
      resLePow_2 := Bd.resLePow_2
      bindInProof := realInProof ^ (-145 : ℤ)
      hBindNonneg := by positivity
      hBindLePow := le_rfl
      resResIdentity := Bd.resResIdentity
      rangeLeAdd := Bd.rangeLeAdd
      addLeRes := Bd.addLeRes
      matrixLePow_3 := Bd.matrixLePow_3
      matrixLePow_2 := Bd.matrixLePow_2
      hBindLeMatrix := hBindLeMatrix
      negY := negY
      resTop_2 := resTop_2
      resTop_3 := resTop_3
      resMatrix_2 := resMatrix_2
      topInProof_13 := topInProof_13
      topInProof_12 := topInProof_12
      realBound_4 := Bd.realBound_4
      divisorsImageBound := Bd.divisorsImageBound
      powBoundInProof_118 := Bd.powBoundInProof_118
      existsValuationSubringAlgebraic := existsValuationSubringAlgebraic }, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem expIdentityGtX_2 (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof), bindInProof ≤ (sc.T ^ 5)⁻¹ →
      ∀ hOSubsetK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a, (Fintype.card ν : ℝ) ≤ realInProof ^ 4 →
    ∀ X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ), IsUniformLocal (fun o γ => X γ o) → radius (Λ.mvPolynomialEqAeval X) ^ 2 ≤ realInProof ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * realInProof ^ 2 →
      K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl x) → K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl y) → (AlgebraicNumbersImpl y : ℝ) * K.Γ ≤ AlgebraicNumbersImpl x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (icoIndicatorLog g (K.iA α₀) (quantitativeInProof_2 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      InvNonnegCondition (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * quantitativeInProof_2 p →
      hi * quantitativeInProof_2 p ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p * lo / 2 →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (carrierInProof_13 : Type) (_ : Fintype carrierInProof_13) (_ : DecidableEq carrierInProof_13)
      (carrierInProof_14 : Type) (_ : Fintype carrierInProof_14) (_ : DecidableEq carrierInProof_14) (N : ℕ) (_ : NeZero N) (naturalInProof_60 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (naturalInProof_60 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : NeZeroAlgebraicNumbersResData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N naturalInProof_60 C p),
      S.realInProof = realInProof ∧ Fintype.card C = (quantitativeInProof p) ^ logIdealRingHom p ∧
      S.Φ S.D.c₀ = w.resInProof p (Λ.mvPolynomialEqAeval X) ∧
      S.u S.D.c₀ = w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow fun α => hOSubsetK.2 (pos α))
        fun α => X (pos α)) ∧
      w.resInProof p S.u' = w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (Function.update pos α₀ y α))
        (K.inlInrLeSelfPow fun α => hOSubsetK.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.divisorsImage.τ = σ ∧ S.E.divisorsImage.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.divisorsImage.matrixInProof_19 = lo ∧
      S.E.lo = Real.exp g.η * hi ∧ S.E.hi = hi' := by
  obtain ⟨c₁, hc₁, hC⟩ := existsValuationSubringAlgebraic_5 hH
  obtain ⟨c₂, -, hO⟩ := ValuationSubringAlgebraicNumbersNe_2.existsValuationSubringAlgebraic hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ hBindLeSubmoduleZMod hOSubsetK hcard X hX hptImpl x y lo hi hxy hσ hlo hLoLeHi_2 hhi
    hSLeStep hSubMembership hQ pos hpos hCardBound_12 α₀ hα₀ hy lo' hi' hIcoInclusion hOne h1 h2 h3
  have I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨hBindLeSubmoduleZMod, hOSubsetK, hcard, hX, hptImpl, hxy, hσ, hlo, hLoLeHi_2, hhi, hSLeStep, hSubMembership, hQ, hpos, hCardBound_12, hα₀, hy, hIcoInclusion⟩
  obtain ⟨Bd, hMulEqBy, hAddEqBy_2, hRealBound_6, hLamBoundIdentity⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi' I hOne h1 h2 h3
  obtain ⟨S, numInProof_5, hSE, hST, hSingleIdentity_20, hSingleIdentity_25, hSingleIdentity_23⟩ := Bd.singleIdentity_87
    (hO c (le_of_max_le_right hc) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi' I _ Bd)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, Bd.C, inferInstance, inferInstance, S, hST, Bd.hCardEqPow, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ⟩
  · simp only [NeZeroAlgebraicNumbersResData.Φ, hSingleIdentity_20, numInProof_5, Bd.singleIdentity_19]
  · simp only [NeZeroAlgebraicNumbersResData.u, hSingleIdentity_25, numInProof_5, Bd.algebraicNumbersIdentity_5]
  · rw [hSingleIdentity_23, Bd.algebraicNumbersIdentity_4]
  · rw [numInProof_5]; exact Bd.hD.1
  · rw [hSE]; exact Bd.hE.1
  · rw [numInProof_5]; exact hMulEqBy
  · rw [numInProof_5]; exact hAddEqBy_2
  · rw [hSE]; exact Bd.hE.2.1
  · rw [hSE]; exact hRealBound_6
  · rw [hSE]; exact hLamBoundIdentity

theorem expIdentityGtX (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof), bindInProof ≤ (sc.T ^ 5)⁻¹ →
      ∀ hOSubsetK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a, (Fintype.card ν : ℝ) ≤ realInProof ^ 4 →
    ∀ X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ), IsUniformLocal (fun o γ => X γ o) → radius (Λ.mvPolynomialEqAeval X) ^ 2 ≤ realInProof ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * realInProof ^ 2 →
      K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl x) → K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl y) → (AlgebraicNumbersImpl y : ℝ) * K.Γ ≤ AlgebraicNumbersImpl x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (icoIndicatorLog g (K.iA α₀) (quantitativeInProof_2 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      InvNonnegCondition (g := g) a x y 1 lo hi → lo ≤ lo' → quantitativeInProof_2 p * hi ≤ (quantitativeInProof p : ℝ) ^ logIdealRingHom p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * quantitativeInProof_2 p →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (carrierInProof_13 : Type) (_ : Fintype carrierInProof_13) (_ : DecidableEq carrierInProof_13)
      (carrierInProof_14 : Type) (_ : Fintype carrierInProof_14) (_ : DecidableEq carrierInProof_14) (N : ℕ) (_ : NeZero N) (naturalInProof_60 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (naturalInProof_60 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : NeZeroAlgebraicNumbersResData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N naturalInProof_60 C p),
      S.realInProof = realInProof ∧ Fintype.card C = (quantitativeInProof p) ^ logIdealRingHom p ∧
      S.Φ S.D.c₀ = w.resInProof p (Λ.mvPolynomialEqAeval X) ∧
      S.u S.D.c₀ = w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow fun α => hOSubsetK.2 (pos α))
        fun α => X (pos α)) ∧
      w.resInProof p S.u' = w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (Function.update pos α₀ y α))
        (K.inlInrLeSelfPow fun α => hOSubsetK.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.divisorsImage.τ = 1 ∧ S.E.divisorsImage.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.divisorsImage.matrixInProof_19 = lo ∧ S.E.lo = lo' ∧
      S.E.hi = hi' ∧ ∀ a : 𝓞 L, p.1.ι (S.E.divisorsImage.τ • a) ^ ((p.1.P : ℕ) ^ (logIdealRingHom p - 1)) = p.1.ι a := by
  obtain ⟨c₁, hc₁, hC⟩ := existsValuationSubringAlgebraic_10 hH
  obtain ⟨c₂, -, hO⟩ := ValuationSubringAlgebraicNumbersNe_2.existsValuationSubringAlgebraic hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ hBindLeSubmoduleZMod hOSubsetK hcard X hX hptImpl x y lo hi hxy hσ hlo hLoLeHi_2 hhi
    hSLeStep hSubMembership hQ pos hpos hCardBound_12 α₀ hα₀ hy lo' hi' hIcoInclusion hOne h1 h2 h3
  have I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨hBindLeSubmoduleZMod, hOSubsetK, hcard, hX, hptImpl, hxy, hσ, hlo, hLoLeHi_2, hhi, hSLeStep, hSubMembership, hQ, hpos, hCardBound_12, hα₀, hy, hIcoInclusion⟩
  obtain ⟨Bd, hMulEqBy, hAddEqBy_2, hRealBound_6, hLamBoundIdentity⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi' I hOne h1 h2 h3
  obtain ⟨S, numInProof_5, hSE, hST, hSingleIdentity_20, hSingleIdentity_25, hSingleIdentity_23⟩ := Bd.singleIdentity_87
    (hO c (le_of_max_le_right hc) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi' I _ Bd)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, Bd.C, inferInstance, inferInstance, S, hST, Bd.hCardEqPow, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [NeZeroAlgebraicNumbersResData.Φ, hSingleIdentity_20, numInProof_5, Bd.singleIdentity_19]
  · simp only [NeZeroAlgebraicNumbersResData.u, hSingleIdentity_25, numInProof_5, Bd.algebraicNumbersIdentity_5]
  · rw [hSingleIdentity_23, Bd.algebraicNumbersIdentity_4]
  · rw [numInProof_5]; exact Bd.hD.1
  · rw [hSE]; exact Bd.hE.1
  · rw [numInProof_5]; exact hMulEqBy
  · rw [numInProof_5]; exact hAddEqBy_2
  · rw [hSE]; exact Bd.hE.2.1
  · rw [hSE]; exact hRealBound_6
  · rw [hSE]; exact hLamBoundIdentity
  · intro b
    rw [hSE, Bd.hE.1]
    exact (logIdealIdentity_2 p K.frob b).symm

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
