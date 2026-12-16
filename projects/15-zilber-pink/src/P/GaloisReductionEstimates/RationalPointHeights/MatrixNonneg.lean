module
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.IntegralSubmoduleSystems.IntegralModelReduction.PowBound
public import P.GaloisReductionEstimates.RationalPointHeights.SuppLogIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.DisjointLeDist
public import P.GaloisReductionEstimates.RationalPointHeights.ValueNonneg
public import P.GaloisReductionEstimates.RationalPointHeights.DifferentialEqAevalAeval
public import P.GaloisReductionEstimates.RationalPointHeights.AlgebraMapBound
public import P.GaloisReductionEstimates.RationalPointHeights.InfinitePlaceEqZero
public import P.GaloisGeometryBaseChange.ResidueStepBounds.HeightBound
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

namespace HIJDisjointUnionLeftTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem monotoneInProof_24 {𝔏 : Type} [CompleteRankLattice 𝔏] {y : L2Filtration 𝔏} {δ R S : ℝ} (hy : StepLogCondition y δ R) (hRS : R ≤ S) :
    StepLogCondition y δ S := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem valueNonneg_63 (p : valuationSubringInProof L) : 0 ≤ h.logCard p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem polynomialIffBound_2 {u v : h.W.M.F} (hvImpl : IsPolarToInvariants v) : radius (polynomialIff u) ≤ dist u v := by
  have hl := (IsCompleteCAT0.lipschitzWithProj ((isClosedInProof_2 (X := h.W.M.F)).1.projIdentitySmul (isClosedInProof_2 (X := h.W.M.F)).2)).dist_le_mul u v
  have h0 : polynomialIff v = 0 := (matrixConditionIffPolynomialIff v).mp hvImpl
  unfold radius
  rw [← h0]
  simpa [polynomialIff] using hl

theorem spanLeCard (x y : h.W.M.F) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  have := distBound x y (0 : h.W.M.F) 0
  simpa only [radius, boxEqTop] using this

open Classical in
theorem subBound_12 (ν : h.CharZeroInjectiveCondition) (s : Finset (valuationSubringInProof L)) (u u' : h.W.M.F) {D : ℝ} (hD : dist u u' ≤ D) :
    ∑ p ∈ s, h.logCard p * (h.surjectiveIffValuation p).b u (ν.n p) ≤
      ∑ p ∈ s, h.logCard p * (h.surjectiveIffValuation p).b u' (ν.n p) + D * ∑ p ∈ s, h.logCard p * dist (ν.n p) L2Point.o := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 := le_abs_self ((h.surjectiveIffValuation p).b u (ν.n p) - (h.surjectiveIffValuation p).b u' (ν.n p))
  have h2 := distDistComm h p u u' (ν.integralIdentity p)
  have h3 : dist u u' * dist (ν.n p) L2Point.o ≤ D * dist (ν.n p) L2Point.o :=
    mul_le_mul_of_nonneg_right hD dist_nonneg
  have h4 : (h.surjectiveIffValuation p).b u (ν.n p) ≤ (h.surjectiveIffValuation p).b u' (ν.n p) + D * dist (ν.n p) L2Point.o := by linarith
  calc h.logCard p * (h.surjectiveIffValuation p).b u (ν.n p)
      ≤ h.logCard p * ((h.surjectiveIffValuation p).b u' (ν.n p) + D * dist (ν.n p) L2Point.o) :=
        mul_le_mul_of_nonneg_left h4 (valueNonneg_63 h p)
    _ = h.logCard p * (h.surjectiveIffValuation p).b u' (ν.n p) + D * (h.logCard p * dist (ν.n p) L2Point.o) := by ring

end HIJDisjointUnionLeftTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

set_option maxHeartbeats 800000 in
open Classical in
theorem matrixNonneg_18 {algebraMapInProof : ℝ} {m0 : ℕ} (hL : ModelCondition h algebraMapInProof m0) {Γ Δ : Type} {W₀ : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}
    (hW : Loc W₀) (hZImpl : Loc Z) (conjInProof_6 : Indep W₀ Z) {I₀ J₀ : Finset MixedAlphabetIndex}
    (dependsOnInProof_14 : DependsOn W₀ (I₀ : Set MixedAlphabetIndex)) (dependsOnInProof_16 : DependsOn Z (J₀ : Set MixedAlphabetIndex)) (hIJ : Disjoint I₀ J₀) (ν : h.CharZeroInjectiveCondition) {P₁ P₂ : Finset (valuationSubringInProof L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : valuationSubringInProof L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.surjectiveIffValuation p).isUnitIffEval (t p))
    (ht : ∀ p ∈ ν.supp, IsPolarToInvariants (t p) ∧ QuantitativeCondition h (t p) ∧ IsFixedByStabilizer W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (hValueEqZero_36 : F'.firstMoment = 0) (matrixCondition_98 : IsPolarToInvariants F')
    (submoduleMatrix_223 : IsFixedByStabilizer W₀ F') {Λ : ℝ} (hΛ : radius F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : SubmoduleMatrixSubmoduleSize_2 y) (hDistLeE_2 : dist y ŷ ≤ E)
    (matrixCondition_97 : IsPolarToInvariants ŷ) (hValueEqZero_46 : ŷ.firstMoment = 0) (submoduleMatrix_224 : IsFixedByStabilizer W₀ ŷ) (hU : h.suppLog ν y ≤ U)
    (hCsubN : IsPolarToInvariants S) (hS0 : S.firstMoment = 0) (hSLeZ : IsFixedByStabilizer Z S)
    (hIsRatBound : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ SubmoduleMatrixSubmoduleSize_2 S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ SubmoduleMatrixSubmoduleSize_2 f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (hOneStrictBound_3 : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.logCard p * (h.surjectiveIffValuation p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.logCard p * (a * (conePairing (ŷ ⊞₂ S) F' + radius (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * algebraMapInProof ^ 3 * R * Real.log (100 * algebraMapInProof * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * algebraMapInProof * (E + κ) * h.suppLog_2 ν := by
  obtain ⟨S₁, hS₁, hOfComplex_7, hSBound_8⟩ := hIsRatBound
  obtain ⟨f, hf, hff, hFMemIntermediateField⟩ := hFa
  have hc : 100 ≤ algebraMapInProof := hL.hundred
  have hc0 : 0 ≤ algebraMapInProof := by linarith
  obtain ⟨δ, hAddIdentity_8⟩ : ∃ δ : ℝ, δ = κ / (10 * (B + B₁ + 3)) := ⟨_, rfl⟩
  have hX : 0 < 10 * (B + B₁ + 3) := by linarith
  have hδ : 0 < δ := hAddIdentity_8 ▸ div_pos hκ hX
  have hMulEqResidue : δ * (10 * (B + B₁ + 3)) = κ := by rw [hAddIdentity_8]; field_simp
  have hMulBound_30 : 30 * δ ≤ κ := by nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  have hAlgebraMapEqAeval_3 : δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hDivMemIdentity : 6 * δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hcR : R ≤ algebraMapInProof * R := by nlinarith
  obtain ⟨g, g', I, J, hIJ', hgW, hValueEqZero_21, toExtInProof_21, hIf, hJSubsetIci⟩ := cardNeOne h dependsOnInProof_14 dependsOnInProof_16 hIJ hyf hff hOfComplex_7
  have hy' := isRatInProof_8 h hy g
  have hf' := isRatInProof_8 h hf g
  have hSqrtCard := isRatInProof_8 h hS₁ g'
  obtain ⟨y₁, Jy, hMvPolynomialEqBy, xEqZero, my, hHy_6, pyImpl, valueEqZero_14, -, hHy_9⟩ := disjointLeDist h hL (I₀ := J) hy' toExtInProof_21 hδ hδ1 hR
  obtain ⟨f₁, matrixMorGt, hJInvIdentity, rangeIdentity_3, memSupportIffCoeffSum, hRangeIdentityHf, pf, differentiableOnGtEval, htf, -⟩ := disjointLeDist h hL (I₀ := J) hf' hIf hδ hδ1 hR
  obtain ⟨S₀, hHIJ_7, hHIJ_2, hMulIdentity_97, hHIJ_4, hHIJ_6⟩ :=
    SqrtOneTopUniqueTheory.heightBound_3 h.toExt (R' := R + 2) hδ hSqrtCard.fin hSqrtCard.range (by linarith) hJSubsetIci
  have hDisjointIdentity_3 : Disjoint (I ∪ Jy ∪ matrixMorGt) J :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hIJ', hMvPolynomialEqBy⟩, hJInvIdentity⟩
  obtain ⟨subringMvPolynomial, hHIJ_8, hHIJ_5, ⟨labOfApply, hdisjInProof_4, hMatrixConditionGt⟩, hHIJ_3, -, mvPolynomialOptionEquivPolynomial⟩ :=
    hL.algebraMapInProof_21 S₀ (2 * algebraMapInProof * R + 4) B κ δ J (I ∪ Jy ∪ matrixMorGt) hHIJ_7 (HIJDisjointUnionLeftTheory.monotoneInProof_24 hHIJ_2 (by linarith))
      hMulIdentity_97 (hHIJ_4.trans hSqrtCard.ht) hDisjointIdentity_3 (by linarith) hB hκ hOneStrictBound_3 hδ hAlgebraMapEqAeval_3
  have hUnionIdentity_4 : RenamingDisjointCondition (I ∪ Jy ∪ matrixMorGt) y₁ :=
    hHy_6.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have hUnionIdentity_5 : RenamingDisjointCondition (I ∪ Jy ∪ matrixMorGt) f₁ :=
    hRangeIdentityHf.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have hxI : RenamingDisjointCondition (I ∪ Jy ∪ matrixMorGt) (y₁ ⊞₂ f₁) := (isClosedInProof _).1.box _ hUnionIdentity_4 _ hUnionIdentity_5
  have fx : h.RangeStepCondition (y₁ ⊞₂ f₁) := h.toExt.piFiniteIccLe xEqZero rangeIdentity_3
  have valuationBound : StepLogCondition (y₁ ⊞₂ f₁) δ (2 * algebraMapInProof * R + 4) := by
    have := StepLogCondition.box hδ my memSupportIffCoeffSum
    rwa [show algebraMapInProof * R + 2 + (algebraMapInProof * R + 2) = 2 * algebraMapInProof * R + 4 by ring] at this
  have pxImpl : radius (polynomialIff (y₁ ⊞₂ f₁)) ≤ κ / (B + 3) := by
    rw [(h.toExt.polynomialIffIdentity_3 y₁ f₁ 0 1).2.1]
    linarith [HIJDisjointUnionLeftTheory.spanLeCard h (polynomialIff y₁) (polynomialIff f₁)]
  have hValuationBoundIdentity_4 := mvPolynomialOptionEquivPolynomial (y₁ ⊞₂ f₁) fx valuationBound hxI pxImpl
  have hprodImpl : (subringMvPolynomial ⊞₂ y₁) ⊞₂ f₁ = subringMvPolynomial ⊞₂ (y₁ ⊞₂ f₁) := by
    have h0 : RenamingDisjointCondition labOfApply (0 : h.W.M.F) := fun g _ _ _ => valueEqZero_4 g
    have := (h.toExt.infinitePlaceEqZero labOfApply (I ∪ Jy ∪ matrixMorGt) hMatrixConditionGt subringMvPolynomial 0 y₁ f₁ hdisjInProof_4 h0 hUnionIdentity_4 hUnionIdentity_5).1
    simpa only [xIdentity, boxEqTop] using this
  have hchain := differentialEqAevalAeval h hL ν hdisj hsupp
    (m := algebraMapInProof + algebraMapInProof * (2 * algebraMapInProof * R + 4) * Real.log (2 * (2 * algebraMapInProof * R + 4) / δ) ^ 2)
    (R₁ := 4 * algebraMapInProof * R + 10) hδ (by linarith) hHIJ_8 xEqZero rangeIdentity_3 (h.toExt.piFiniteIccLe hHIJ_8 xEqZero)
    (HIJDisjointUnionLeftTheory.monotoneInProof_24 hHIJ_5 (by linarith)) (HIJDisjointUnionLeftTheory.monotoneInProof_24 my (by linarith))
    (HIJDisjointUnionLeftTheory.monotoneInProof_24 memSupportIffCoeffSum (by linarith))
    (HIJDisjointUnionLeftTheory.monotoneInProof_24 (StepLogCondition.box hδ hHIJ_5 my) (by linarith)) (by rw [hprodImpl]; linarith)
  have hHIJ : g • ŷ = ŷ := submoduleMatrix_224 g hgW
  have hgSImpl : g' • S = S := hSLeZ g' hValueEqZero_21
  have constantHImpl : g • (ρ • F') = ρ • F' := by rw [smul_comm, submoduleMatrix_223 g hgW]
  have hPolynomialIffIdentity_3 : radius (polynomialIff y) ≤ E := (HIJDisjointUnionLeftTheory.polynomialIffBound_2 h matrixCondition_97).trans hDistLeE_2
  have hPolynomialIffIdentity_2 : radius (polynomialIff (g • y)) ≤ E := by rw [(polynomialIffIdentity g y).1]; exact hPolynomialIffIdentity_3
  have hWideBound : IsPolarToInvariants (ρ • F') := matrixCondition_98.smul ρ
  have tLeFinrank : radius (polynomialIff f) ≤ κ := (HIJDisjointUnionLeftTheory.polynomialIffBound_2 h hWideBound).trans hFMemIntermediateField
  have hPolynomialIffIdentity : radius (polynomialIff (g • f)) ≤ κ := by rw [(polynomialIffIdentity g f).1]; exact tLeFinrank
  have hDistEqBy_24 : dist subringMvPolynomial S ≤ 2 * κ + 2 * δ := by
    have e : dist (g' • S₁) S = dist S₁ S := by
      calc dist (g' • S₁) S = dist (g' • S₁) (g' • S) := by rw [hgSImpl]
        _ = dist S₁ S := dist_smul _ _ _
    linarith [dist_triangle subringMvPolynomial S₀ S, dist_triangle S₀ (g' • S₁) S]
  have hDistEqBy_28 : dist y₁ ŷ ≤ (algebraMapInProof + 1) * E + 3 * δ := by
    have e : dist (g • y) ŷ = dist y ŷ := by
      calc dist (g • y) ŷ = dist (g • y) (g • ŷ) := by rw [hHIJ]
        _ = dist y ŷ := dist_smul _ _ _
    linarith [dist_triangle y₁ (g • y) ŷ, mul_le_mul_of_nonneg_left hPolynomialIffIdentity_2 hc0]
  have hDistEqBy_27 : dist f₁ (ρ • F') ≤ (algebraMapInProof + 1) * κ + 3 * δ := by
    have e : dist (g • f) (ρ • F') = dist f (ρ • F') := by
      calc dist (g • f) (ρ • F') = dist (g • f) (g • (ρ • F')) := by rw [constantHImpl]
        _ = dist f (ρ • F') := dist_smul _ _ _
    linarith [dist_triangle f₁ (g • f) (ρ • F'), mul_le_mul_of_nonneg_left hPolynomialIffIdentity hc0]
  have hDistEqBy_23 : dist (subringMvPolynomial ⊞₂ y₁) (ŷ ⊞₂ S) ≤ (2 * κ + 2 * δ) + ((algebraMapInProof + 1) * E + 3 * δ) := by
    rw [boxMidIdentityEq ŷ S]; linarith [distBound subringMvPolynomial y₁ S ŷ]
  have hDistBound_17 : dist ((subringMvPolynomial ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') ≤
      ((2 * κ + 2 * δ) + ((algebraMapInProof + 1) * E + 3 * δ)) + ((algebraMapInProof + 1) * κ + 3 * δ) := by
    linarith [distBound (subringMvPolynomial ⊞₂ y₁) f₁ (ŷ ⊞₂ S) (ρ • F')]
  have hT0Impl : 0 ≤ h.suppLog_2 ν := valueNonneg_25 h ν
  have hT : h.suppLog_2 ν = (∑ p ∈ P₁, h.logCard p * dist (ν.n p) L2Point.o) +
      ∑ p ∈ P₂, h.logCard p * dist (ν.n p) L2Point.o := by
    rw [SubmoduleMaskElimMaskData.suppLog_2, hsupp, Finset.sum_union hdisj]
  have hLtOfLtOfLeIdentity_9 : 0 ≤ ∑ p ∈ P₁, h.logCard p * dist (ν.n p) L2Point.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (HIJDisjointUnionLeftTheory.valueNonneg_63 h p) dist_nonneg
  have hDistIdentity_10 : 0 ≤ ∑ p ∈ P₂, h.logCard p * dist (ν.n p) L2Point.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (HIJDisjointUnionLeftTheory.valueNonneg_63 h p) dist_nonneg
  have torsionPoints : h.suppLog ν (g • y) = h.suppLog ν y :=
    suppLogIdentity_4 h ν t hn g (fun p hp => (ht p hp).2.2 g hgW) hy.fin
  have hSuppLogEqBy : h.suppLog ν y₁ ≤ U + algebraMapInProof * R * Real.log (2 * R / δ) + (algebraMapInProof * E + 3 * δ) * h.suppLog_2 ν := by
    have h1 := hHy_9 ν
    have h2 : (algebraMapInProof * radius (polynomialIff (g • y)) + 3 * δ) * h.suppLog_2 ν ≤ (algebraMapInProof * E + 3 * δ) * h.suppLog_2 ν :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hPolynomialIffIdentity_2 hc0]) hT0Impl
    linarith
  have hbSImpl : 0 ≤ boundedDegreeMembership ν S := by
    unfold boundedDegreeMembership
    refine Finset.sum_nonneg fun p hp => mul_nonneg (HIJDisjointUnionLeftTheory.valueNonneg_63 h p) ?_
    rw [hn p hp]
    exact valueNonneg_141 h hW hZImpl conjInProof_6 hCsubN hSLeZ (ht p hp).1 (ht p hp).2.2 (ht p hp).2.1 p
  have hSuppLogEqBy_2 : boundedDegreeMembership ν S - (2 * κ + 2 * δ) * h.suppLog_2 ν ≤ boundedDegreeMembership ν subringMvPolynomial := by
    have h1 := distUnfold h ν subringMvPolynomial S
    have h2 := neg_abs_le (boundedDegreeMembership ν subringMvPolynomial - boundedDegreeMembership ν S)
    have h3 : dist subringMvPolynomial S * h.suppLog_2 ν ≤ (2 * κ + 2 * δ) * h.suppLog_2 ν :=
      mul_le_mul_of_nonneg_right hDistEqBy_24 hT0Impl
    linarith
  have hP1 := HIJDisjointUnionLeftTheory.subBound_12 h ν P₁ (subringMvPolynomial ⊞₂ y₁) (ŷ ⊞₂ S) hDistEqBy_23
  have hP2 := HIJDisjointUnionLeftTheory.subBound_12 h ν P₂ ((subringMvPolynomial ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') hDistBound_17
  have hdimLe := HIJDisjointUnionLeftTheory.subBound_12 h ν P₂ (ρ • F') f₁ (D := (algebraMapInProof + 1) * κ + 3 * δ)
    (by rw [dist_comm]; exact hDistEqBy_27)
  have spanUniv_33 : (ŷ ⊞₂ S).firstMoment = 0 := by rw [L2Filtration.addIdentity, hValueEqZero_46, hS0, add_zero]
  have hnPImpl : ∀ p ∈ P₂, ν.n p = (h.surjectiveIffValuation p).isUnitIffEval (a • F') := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_right _ hp
    rw [hn p hp', hP₂ p hp]
  have hLogCardBound : ∑ p ∈ P₂, h.logCard p * (h.surjectiveIffValuation p).b ((ŷ ⊞₂ S) ⊞₂ ρ • F') (ν.n p) ≤
      ∑ p ∈ P₂, h.logCard p * (a * (ρ * radius F' ^ 2 + conePairing (ŷ ⊞₂ S) F' + radius (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (HIJDisjointUnionLeftTheory.valueNonneg_63 h p)
    rw [hnPImpl p hp]
    exact matrixBound_110 (h.surjectiveIffValuation p) spanUniv_33 hValueEqZero_36 hρ a
  have hLogCardBound_2 : ∑ p ∈ P₂, h.logCard p * (a * ρ * radius F' ^ 2) ≤
      ∑ p ∈ P₂, h.logCard p * (h.surjectiveIffValuation p).b (ρ • F') (ν.n p) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (HIJDisjointUnionLeftTheory.valueNonneg_63 h p)
    rw [hnPImpl p hp]
    exact powBoundInProof_235 (h.surjectiveIffValuation p) hValueEqZero_36 ρ a
  have hsub : ∑ p ∈ P₂, h.logCard p * (a * (ρ * radius F' ^ 2 + conePairing (ŷ ⊞₂ S) F' + radius (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) -
      ∑ p ∈ P₂, h.logCard p * (a * ρ * radius F' ^ 2) =
      ∑ p ∈ P₂, h.logCard p * (a * (conePairing (ŷ ⊞₂ S) F' + radius (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hAlgebraMapBound_9 := logLeMul_2 hc hR hB hB₁ hκ hOneStrictBound_3
  rw [← hAddIdentity_8] at hAlgebraMapBound_9
  have hcoefImpl := algebraMapBound_8 hc hE hκ hδ.le hMulBound_30
  have hOneLeMul_2 := mul_le_mul_of_nonneg_right hcoefImpl hT0Impl
  have frameInProof_9 : 0 ≤ ((algebraMapInProof + 1) * κ + 3 * δ) * ∑ p ∈ P₁, h.logCard p * dist (ν.n p) L2Point.o :=
    mul_nonneg (by positivity) hLtOfLtOfLeIdentity_9
  rw [hT] at hOneLeMul_2 hSuppLogEqBy_2 hSuppLogEqBy ⊢
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
