import P.ShafarevichVarieties.RegularPluriforms.NumberFieldFinrankCondition
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MonodromyEvalConditionGenerationData
import P.TranscendenceValuations.CurvePlaces.CutOutInWeight

noncomputable section

open MvPolynomial NumberField IsDedekindDomain SmoothHypersurfaces IntermediateField

namespace ProjectiveVarieties.B

def CharZeroIsAlgClosureCondition_2 : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)), ValuationFilterCondition_3 K → T.Finite →
  Finite (R ≃ₐ[Ω] R) → (∀ W ∈ 𝓕, UniformBounds.IntermediateFieldCharZeroCondition K W ∧ UniformBounds.NumberFieldHeightOneSpectrum K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    ValuationCondition_2 O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.Finite

def ContinuousOnPtsCondition {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (π : O) (J : Ideal (AddSubmonoidSubmoduleCarrier N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := IsDiscreteValuationRing V ∧ UniformBounds.IooCarrierCondition V (algebraMap K R π) ∧
  (∀ (f : AddSubmonoidSubmoduleCarrier N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ inrBound (J ⊔ Ideal.span {C π}))) ∧
  ∀ w ∈ V, ∃ (f g : AddSubmonoidSubmoduleCarrier N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ inrBound (J ⊔ Ideal.span {C π}) ∧
    w = aeval x (map O.subtype f) / aeval x (map O.subtype g)

def CharZeroValuationSubringCondition_33 (Q : ∀ (N _n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (_ : O)
    (_ : Ideal (AddSubmonoidSubmoduleCarrier N O)) (_ : Fin N → R), Prop) : Prop := ∀ (N n d : ℕ) (K R : Type) [Field K] [CharZero K] [Field R]
  [Algebra K R] (O : ValuationSubring K) (π : O) (I : Ideal (AddSubmonoidSubmoduleCarrier N K)) (x : Fin N → R), IsDiscreteValuationRing O →
    Irreducible π → IdealMvPolynomialCutMoveData n d 0 0 I → SmoothCase.IsSmooth n (I.comap (map O.subtype)) → BirationalCase.IsFunctionField I x →
      Q N n K R O π (I.comap (map O.subtype)) x

def ConeCondition_2 : Prop := CharZeroValuationSubringCondition_33 fun _ _ _ _ _ _ _ _ π J x => ∃ V, ContinuousOnPtsCondition π J x V

def ValuationFrameCondition {n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (V : ValuationSubring R)
    (D : Fin n → Derivation K R R) : Prop := ∃ ρ : R, ρ ≠ 0 ∧
  (∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (UniformBoundedness.ReductionModP.J.evalInProof D u) ≤ V.valuation ρ) ∧ ∀ m g, UniformBounds.TwoFamGenSymData D m (fun _ => 1) g →
    V.valuation g ≤ V.valuation ρ ^ m → ∀ V' : ValuationSubring R, (∀ c ∈ O, algebraMap K R c ∈ V') → UniformBounds.BoundedByJacobianPower D V' m g 1

def DerivationUniformBoundsCondition : Prop := CharZeroValuationSubringCondition_33 fun _ n K R _ _ _ O π J x => ∀ V (y : Fin n → R) (D : Fin n → Derivation K R R),
  ContinuousOnPtsCondition π J x V → UniformBounds.subringInProof_4 y D → ValuationFrameCondition O V D

def IdealIsSmoothCondition_2 : Prop := CharZeroValuationSubringCondition_33 fun N n K R _ _ _ O π J x => ∀ (d' : ℕ) (I' : Ideal (AddSubmonoidSubmoduleCarrier N K)) (x' : Fin N → R) V V',
  IdealMvPolynomialCutMoveData n d' 0 0 I' → SmoothCase.IsSmooth n (I'.comap (map O.subtype)) → BirationalCase.IsFunctionField I' x' →
  Algebra.trdeg K R = n → GT.GeneralType K R → ContinuousOnPtsCondition π J x V → ContinuousOnPtsCondition π (I'.comap (map O.subtype)) x' V' → V = V'

def ValuationSubringIsDiscreteCondition_4 : Prop := ∀ (R : Type) [Field R] (V : ValuationSubring R) (π : R) (γ : R ≃+* R) (e : ℕ),
  IsDiscreteValuationRing V → UniformBounds.IooCarrierCondition V π → γ π = π → ValuationCondition_2 V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def NumberFieldIsAlgClosureCondition_3 : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [NumberField K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (S : Finset (HeightOneSpectrum (𝓞 K))) (I I' : Ideal (AddSubmonoidSubmoduleCarrier N K))
  (x x' : Fin N → R) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), BirationalCase.IsSmoothIsSaturatedCondition n d S I →
  BirationalCase.IsSmoothIsSaturatedCondition n d S I' → BirationalCase.IsFunctionField (I.map (map (algebraMap K Ω))) x →
  BirationalCase.IsFunctionField (I'.map (map (algebraMap K Ω))) x' →
  O.valuation ((Nat.card (R ≃ₐ[Ω] R) * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : Ω) = 1 → ValuationCondition_2 O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

structure RingsProductRootAdaptData : Prop extends CramerGeneratesSolutionsGlobalData, UniformBoundsValuationIffUniformData where
  differentiableAtGtTop : OpensDifferentiableAtToMulData
  rings : CharZeroDerivationCondition
  product : UniformBoundsAlgebraicNumbers
  root : SubmonoidMatrixSubmoduleIdealData
  hMap_40 : CharZeroIsDomainCondition
  hMap_76 : CharZeroTrdegCondition_3
  hMap_18 : IsLocalRingIsHomogeneousCondition
  resolve : CharZeroIntermediateFieldCondition_19
  evalEqZero_6 : CardFilterCardCondition
  hMap_58 : SubalgebraIsFractionRingCondition_4
  hMap_50 : FieldRangeSubfieldCondition
  hMap_31 : FderivMvPolynomialCondition
  logInProof_28 : ArithmeticAbelianHeightsCondition_5
  bounded : BoundedDegreeImpl
  projectiveVarieties_6 : CharZeroIntermediateFieldCondition_4
  hMap_70 : SubalgebraDerivationCondition_2
  matrixCondition_26 : MatrixCondition_18
  derivationCondition_3 : IsAlgClosedMatrixConditionCondition
  toAddEquivInProof : ValuationFilterCondition_2
  qMemAlgebraMap : IsDomainIsNoetherianRingCondition
  projectiveVarieties_4 : IntegralClosureCondition
  projectiveVarieties_5 : DerivationIsIntegralCondition
  hMap_71 : CharZeroAlgebraicClosureCondition_5
  hMap_38 : IsHomogeneousFilterCondition
  hMap_49 : IsDomainCharZeroCondition_4
  glue : SmoothHypersurfaces.MaxCandidateOrderCondition
  smoothHypersurfaces_7 : SmoothHypersurfaces.CharZeroIntermediateFieldCondition_21
  bGt : W.ModelCondition
  cut : W.CutOutInWeightImpl
  modelCondition_2 : W.IsDiscreteValuationRingSubmodule
  order : W.Order
  cutOutInWeight : W.CharZeroIdealCondition_4
  eta : UniformBounds.ValuationSubringPolynomialCondition
  existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition
  aevalEqPolynomial : UniformBounds.SubmoduleAnalyticOnNhdCondition
  uniformBounds_20 : UniformBounds.IsTranscendenceBasisOverCondition
  sub : UniformBounds.GeneralTypeIsAlgebraicCondition
  down : UniformBounds.SubringContainsSpecialLinear_2
  uniformBoundsGeneralPosition : UniformBounds.GeneralPosition.MvPolynomialIdealCondition_2
  isAlgClosedCharZero : ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], GT.GeneralType k K →
    Finite (K ≃ₐ[k] K)

structure TangentTangentSmoothHypersurfaces : Prop where
  effectiveInProof_6 : RingsProductRootAdaptData → CharZeroDerivationCondition_7
  hMap_221 : RingsProductRootAdaptData → CharZeroDerivationCondition_7 → SubalgebraAlgebraicNumbersCondition
  hMap_249 : RingsProductRootAdaptData → ProjectiveVarietiesCondition_39
  hMap_180 : RingsProductRootAdaptData → ProjectiveVarietiesCondition_33
  hMap_39 : RingsProductRootAdaptData → ProjectiveVarietiesCondition_34
  hMap_162 : RingsProductRootAdaptData → ProjectiveVarietiesCondition_35
  dom : RingsProductRootAdaptData → SubmoduleMvPolynomialCondition
  hMap_103 : RingsProductRootAdaptData → SubmoduleMvPolynomialCondition → ProjectiveVarietiesCondition_19
  summandInProof_3 : RingsProductRootAdaptData → ProjectiveVarietiesCondition_10
  hMap_247 : RingsProductRootAdaptData → ProjectiveVarietiesCondition_22
  matrixCondition_64 : RingsProductRootAdaptData → ProjectiveVarietiesCondition_22 → MatrixCondition_41
  hMap_246 : RingsProductRootAdaptData → AddSubmonoidCondition_2 → SubalgebraAlgebraicNumbersCondition → ProjectiveVarietiesCondition_39 → ProjectiveVarietiesCondition_33 → ProjectiveVarietiesCondition_34 → ProjectiveVarietiesCondition_35 → ProjectiveVarietiesCondition_19 → ProjectiveVarietiesCondition_10 → ProjectiveVarietiesCondition_22 → AlgebraicNumbersCondition_6
  matrixCondition_45 : RingsProductRootAdaptData → ProjectiveVarietiesCondition_10 → MatrixCondition_41 → AlgebraicNumbersCondition_6 → DerivationAlgebraicNumbersCondition
  spec : RingsProductRootAdaptData → Spec
  drop : RingsProductRootAdaptData → Spec → IsAlgebraicCondition
  descend : RingsProductRootAdaptData → CharZeroTrdegCondition_2
  logBound_13 : RingsProductRootAdaptData → IsAlgebraicCondition → CharZeroTrdegCondition_2 → MvPolynomialEvalCondition_18
  hMap_198 : RingsProductRootAdaptData → IsAlgebraicCondition → AlgebraicNumbersIsAlgClosedCondition
  hMap_236 : RingsProductRootAdaptData → ProjectiveVarietiesCondition_10 → DerivationAlgebraicNumbersCondition → AlgebraicNumbersIsAlgClosedCondition → CharZeroIsAlgClosedCondition_49
  adapt : RingsProductRootAdaptData → ValuationSubringUniformBounds
  bijectiveKer : RingsProductRootAdaptData → ValuationSubringUniformBounds → ValuationSubringSubalgebraCondition
  aIdentity_54 : RingsProductRootAdaptData → ValuationSubringSubalgebraCondition → SubalgebraIsFractionRingCondition
  inertiaInProof : RingsProductRootAdaptData → CharZeroValuationSubringCondition_6
  specInProof_15 : RingsProductRootAdaptData → ProjectiveVarietiesCondition_10 → Spec → IsAlgebraicCondition → CharZeroTrdegCondition_2 → MvPolynomialEvalCondition_18 → CharZeroIsAlgClosedCondition_49 → SubalgebraIsFractionRingCondition → CharZeroAdjoinCondition_4 → CharZeroValuationSubringCondition_6 → CharZeroAlgebraicClosureCondition_2
  inlInProof_8 : RingsProductRootAdaptData → CharZeroValuationSubringCondition_19 → CharZeroValuationSubringCondition_11
  hMap_230 : RingsProductRootAdaptData → CharZeroAdjoinCondition_5
  effectiveInProof : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2
  effectiveInProof_2 : RingsProductRootAdaptData → CharZeroInrBoundCondition
  hMap_154 : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2 → CharZeroInrBoundCondition → IsDomainCharZeroCondition_5
  summandInProof_4 : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2 → IsDomainCharZeroCondition_5 → MvPolynomialAevalCondition_22
  idealIdentity_8 : RingsProductRootAdaptData → CharZeroTrdegCondition
  summandInProof : RingsProductRootAdaptData → IsAlgClosedIsHomogeneousCondition_2
  hMap_250 : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2 → CharZeroTrdegCondition → IsAlgClosedIsHomogeneousCondition_2 → MvPolynomialAlgebraicClosure_3
  hMap_204 : RingsProductRootAdaptData → ProjectiveVarietiesCondition_10 → CharZeroAlgebraicClosureCondition_2 → MvPolynomialAevalCondition_21 → CharZeroIsHomogeneousCondition_2 → MvPolynomialAevalCondition_22 → MvPolynomialAlgebraicClosure_3 → NumberFieldFinrankCondition_154
  hMap_182 : RingsProductRootAdaptData → NumberFieldFinrankCondition_133
  hMap_227 : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2 → CharZeroInrBoundCondition → NumberFieldFinrankCondition_133 → NumberFieldFinrankCondition_166
  szpiroConjectureSharpOverField : RingsProductRootAdaptData → NumberFieldFinrankCondition_154 → NumberFieldFinrankCondition_166 → BirationalCase.SzpiroImpl
  subgroupInProof_28 : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2 → CharZeroInrBoundCondition → BirationalCase.SzpiroImpl → BirationalCase.NumberFieldHeightOneSpectrum
  summandInProof_2 : RingsProductRootAdaptData → CharZeroIsAlgClosureCondition_2
  dualInProof_9 : RingsProductRootAdaptData → ConeCondition_2
  hMap_153 : RingsProductRootAdaptData → CharZeroDerivationCondition_7 → DerivationUniformBoundsCondition
  hMap_118 : RingsProductRootAdaptData → DerivationUniformBoundsCondition → IdealIsSmoothCondition_2
  hMap_138 : RingsProductRootAdaptData → ValuationSubringIsDiscreteCondition_4
  effectiveInProof_11 : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2 → CharZeroInrBoundCondition → ConeCondition_2 → IdealIsSmoothCondition_2 → ValuationSubringIsDiscreteCondition_4 → NumberFieldIsAlgClosureCondition_3
  smoothHypersurfacesQuantitative : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2 → CharZeroInrBoundCondition → CharZeroIsAlgClosureCondition_2 → NumberFieldIsAlgClosureCondition_3 → BirationalCase.NumberFieldHeightOneSpectrum → BirationalCase.NumberFieldHeightOneSpectrum_2

theorem matrixRadicalArrGt (o : RingsProductRootAdaptData) (q : TangentTangentSmoothHypersurfaces) (hHV2 : AddSubmonoidCondition_2) (adaptInProof : CharZeroAdjoinCondition_4) : CharZeroAlgebraicClosureCondition_2 :=
  have hEffectiveIdentity_8 := q.effectiveInProof_6 o
  have hAdapt_3 := q.hMap_221 o hEffectiveIdentity_8
  have hAdapt_11 := q.hMap_249 o
  have hAdapt_7 := q.hMap_180 o
  have hAdapt_18 := q.hMap_39 o
  have hAdapt_4 := q.hMap_162 o
  have symplecticGroupInProof_20 := q.dom o
  have hAdapt_9 := q.hMap_103 o symplecticGroupInProof_20
  have hSummandIdentity_3 := q.summandInProof_3 o
  have hAdapt_8 := q.hMap_247 o
  have hMatrixConditionIdentity_44 := q.matrixCondition_64 o hAdapt_8
  have hAdapt_17 := q.hMap_246 o hHV2 hAdapt_3 hAdapt_11 hAdapt_7 hAdapt_18 hAdapt_4 hAdapt_9 hSummandIdentity_3 hAdapt_8
  have hMatrixConditionIdentity_23 := q.matrixCondition_45 o hSummandIdentity_3 hMatrixConditionIdentity_44 hAdapt_17
  have hSpec := q.spec o
  have skelInProof_12 := q.drop o hSpec
  have hDescendIdentity := q.descend o
  have hLogBoundIdentity_9 := q.logBound_13 o skelInProof_12 hDescendIdentity
  have hAdapt_6 := q.hMap_198 o skelInProof_12
  have hAdapt_2 := q.hMap_236 o hSummandIdentity_3 hMatrixConditionIdentity_23 hAdapt_6
  have skelInProof_15 := q.adapt o
  have hBijectiveKerIdentity := q.bijectiveKer o skelInProof_15
  have hAIdentityIdentity_3 := q.aIdentity_54 o hBijectiveKerIdentity
  have hInertiaIdentity := q.inertiaInProof o
  have effectiveInProof_15 := q.specInProof_15 o hSummandIdentity_3 hSpec skelInProof_12 hDescendIdentity hLogBoundIdentity_9 hAdapt_2 hAIdentityIdentity_3 adaptInProof hInertiaIdentity
  effectiveInProof_15

theorem hyperbolicGtAck (o : RingsProductRootAdaptData) (q : TangentTangentSmoothHypersurfaces) (effectiveInProof_15 : CharZeroAlgebraicClosureCondition_2) (adaptInProof_2 : MvPolynomialAevalCondition_21) :
    BirationalCase.SzpiroImpl ∧ BirationalCase.NumberFieldHeightOneSpectrum ∧ BirationalCase.NumberFieldHeightOneSpectrum_2 :=
  have hEffectiveIdentity_8 := q.effectiveInProof_6 o
  have hSummandIdentity_3 := q.summandInProof_3 o
  have hEffectiveIdentity_11 := q.effectiveInProof o
  have hEffectiveIdentity_9 := q.effectiveInProof_2 o
  have hAdapt_14 := q.hMap_154 o hEffectiveIdentity_11 hEffectiveIdentity_9
  have hSummandIdentity_2 := q.summandInProof_4 o hEffectiveIdentity_11 hAdapt_14
  have hIdealIdentityIdentity_2 := q.idealIdentity_8 o
  have hSummandIdentity_5 := q.summandInProof o
  have hAdapt := q.hMap_250 o hEffectiveIdentity_11 hIdealIdentityIdentity_2 hSummandIdentity_5
  have hAdapt_19 := q.hMap_204 o hSummandIdentity_3 effectiveInProof_15 adaptInProof_2 hEffectiveIdentity_11 hSummandIdentity_2 hAdapt
  have hAdapt_15 := q.hMap_182 o
  have hAdapt_5 := q.hMap_227 o hEffectiveIdentity_11 hEffectiveIdentity_9 hAdapt_15
  have argumentInProof_55 := q.szpiroConjectureSharpOverField o hAdapt_19 hAdapt_5
  have hSubgroupIdentity_16 := q.subgroupInProof_28 o hEffectiveIdentity_11 hEffectiveIdentity_9
  have hSummandIdentity := q.summandInProof_2 o
  have hDualIdentity_9 := q.dualInProof_9 o
  have hAdapt_12 := q.hMap_153 o hEffectiveIdentity_8
  have hAdapt_13 := q.hMap_118 o hAdapt_12
  have hAdapt_10 := q.hMap_138 o
  have hEffectiveIdentity_10 := q.effectiveInProof_11 o hEffectiveIdentity_11 hEffectiveIdentity_9 hDualIdentity_9 hAdapt_13 hAdapt_10
  have hAdapt_16 := q.smoothHypersurfacesQuantitative o hEffectiveIdentity_11 hEffectiveIdentity_9 hSummandIdentity hEffectiveIdentity_10
  ⟨argumentInProof_55, hSubgroupIdentity_16 argumentInProof_55, hAdapt_16 (hSubgroupIdentity_16 argumentInProof_55)⟩

end ProjectiveVarieties.B
