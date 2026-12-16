module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.IdealInclusion
public import P.RationalPointApproximation.FamilyOperations.CoreIdentity
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroLog2
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionGe
public import P.EntropyEstimates.ScaleWindowEstimates.RationalPointGe
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
public import P.BoxTileEstimates.SaturatedSystems.ZModIdentity
public import P.ResidueConePoints.GaloisConjugateShifts.ToFunAevalIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem leTransSumLeSum_2 {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : UnivFilterCondition_2 K Q) (hK : K' ≤ K) :
    UnivFilterCondition_2 K' Q := by
  intro i
  refine le_trans ?_ (h i)
  apply Finset.sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem mulBoundInProof_459 {sc : UltrafilterTendstoAtTopRepData} (hT : (100 : ℝ) ^ 27 ≤ sc.T) : 45 * ResidueFamilyEstimates.oneInProof sc 2 ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) = 100 ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (42 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) := by rw [h1] at h2; linarith
  unfold ResidueFamilyEstimates.oneInProof
  have e2 : -((1 / 3 : ℝ) ^ 3) = -((1 / 3 : ℝ) ^ 2) + 2 / 27 := by norm_num
  rw [e2, Real.rpow_add hT0Impl]
  have h4 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 2)) := by positivity
  nlinarith

open Classical in
theorem existsNeZeroLog_5 : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a) (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q), IsUniformLocal B →
      sc.ω.EvalGtNcardCondition (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)),
        SubmoduleCondition_2 sc.τ E (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.reduceFiltration P ((famInProof_3 ϖ R fun v => famInProof_7 (κ := κ) J v).Y B))
          ((w.core P).evalEqZero_2 (ϖ⁻¹ • fibZMod (P : ℕ) (onePointZMod_16 P) (fun x => (ϖ * padicIntDistinct (mulEqZero (idealInclusion_2 P x))) •
            boxSum Finset.univ fun k : Fin κ =>
              coneRev (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (mulEqZero (idealInclusion_2 P x))) (SpecAlgebraicClosureCarrier.idealInclusion P (some 0)))) ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := RevPermNonemptyOfSumNeZeroTheory.existsNeZeroLog_9
  obtain ⟨cBImpl, hB⟩ := ExistsFinZeroSuccOneEqTwoTheory.coreIdentity_12
  obtain ⟨mvPolynomialBound, hC⟩ := GtIffLtRevTheory.coeffConditionGe
  obtain ⟨continuousGtFderiv, hDr⟩ := RpowMulNatCastRevTheory.rationalPointGe
  refine ⟨0, max (max isAdicCompleteIdeal_2 cBImpl) (max (max mvPolynomialBound continuousGtFderiv) 30), ?_⟩
  intro w sc g hMaxEqBy_2 Θ hΘ hPowLeT κ m hm1 hMBound_6 hLe_51 ϖ R hLe_57 hScEqBy_2 hRpowNonneg isOfFinAddOrderInProof_5 Q _ hPowIdentity_101 differentiableOnEqExp a J B hBuImpl
  have hCNotMemAdjoin : isAdicCompleteIdeal_2 ≤ max (max isAdicCompleteIdeal_2 cBImpl) (max (max mvPolynomialBound continuousGtFderiv) 30) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCBound_2 : cBImpl ≤ max (max isAdicCompleteIdeal_2 cBImpl) (max (max mvPolynomialBound continuousGtFderiv) 30) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcCImpl : mvPolynomialBound ≤ max (max isAdicCompleteIdeal_2 cBImpl) (max (max mvPolynomialBound continuousGtFderiv) 30) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hComputableGt : continuousGtFderiv ≤ max (max isAdicCompleteIdeal_2 cBImpl) (max (max mvPolynomialBound continuousGtFderiv) 30) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hMaxEqLeTrans_5 : 30 ≤ max (max isAdicCompleteIdeal_2 cBImpl) (max (max mvPolynomialBound continuousGtFderiv) 30) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hPowIdentity_43 : ∀ c' ≤ max (max isAdicCompleteIdeal_2 cBImpl) (max (max mvPolynomialBound continuousGtFderiv) 30), Θ ^ c' ≤ sc.T := fun c' h =>
    (pow_le_pow_right₀ hOneStrictBound_2 h).trans hPowLeT
  have hβ : sc.T ^ (max (max isAdicCompleteIdeal_2 cBImpl) (max (max mvPolynomialBound continuousGtFderiv) 30)) ≤ g.β := hMaxEqBy_2.logBound.2.2.2.1
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := by
    have h1 : 1 ≤ sc.T ^ (max (max isAdicCompleteIdeal_2 cBImpl) (max (max mvPolynomialBound continuousGtFderiv) 30)) := one_le_pow₀ (by linarith)
    nlinarith
  have hPowIdentity_646 : ∀ c' ≤ max (max isAdicCompleteIdeal_2 cBImpl) (max (max mvPolynomialBound continuousGtFderiv) 30), UnivFilterCondition_2 ((g.β * sc.T) ^ c') Q := fun c' h =>
    leTransSumLeSum_2 hPowIdentity_101 (pow_le_pow_right₀ hBaseIdentity_4 h)
  have hCardIdentity_16 := hA w sc g (hMaxEqBy_2.mono hCNotMemAdjoin) Θ hΘ (hPowIdentity_43 isAdicCompleteIdeal_2 hCNotMemAdjoin) κ m hm1 hMBound_6 hLe_51 Q (hPowIdentity_646 isAdicCompleteIdeal_2 hCNotMemAdjoin) differentiableOnEqExp a J B hBuImpl
  have hUnfoldIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hLogEqBy_7 : ResidueFamilyEstimates.oneInProof sc 2 ≤ 1 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hActIdentity_4 := hB w sc g (hMaxEqBy_2.mono hCBound_2) ϖ R hLe_57 hScEqBy_2 hRpowNonneg isOfFinAddOrderInProof_5
    (fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof_7 (κ := κ) J (artinLSeriesFilter_2 i))) hUnfoldIdentity_2 hLogEqBy_7
    (fun i => hC w sc g (hMaxEqBy_2.mono hcCImpl) Θ hΘ (hPowIdentity_43 mvPolynomialBound hcCImpl) κ m hm1 hMBound_6 hLe_51 ϖ R hLe_57 hRpowNonneg Q a J (artinLSeriesFilter_2 i))
    (fun i => hDr w sc g (hMaxEqBy_2.mono hComputableGt) Θ hΘ (hPowIdentity_43 continuousGtFderiv hComputableGt) κ m hm1 hMBound_6 hLe_51 ϖ R hLe_57 hScEqBy_2 hRpowNonneg isOfFinAddOrderInProof_5 Q
      (hPowIdentity_646 continuousGtFderiv hComputableGt) differentiableOnEqExp a J (artinLSeriesFilter_2 i)) le_rfl B hBuImpl
  have hRealEqBy : (100 : ℝ) ^ 27 ≤ sc.T :=
    le_trans (pow_le_pow_left₀ (by norm_num) hΘ 27) (hPowIdentity_43 27 (by omega))
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt _ hCardIdentity_16 hActIdentity_4) (by norm_num) fun P _ hP => ?_
  obtain ⟨hL, hC'⟩ := hP
  intro h7 E hE
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have hNeInProof : ∀ k : ℕ, 0 < k → k < (P : ℕ) → ((k : ℕ) : (ZMod (P : ℕ))) ≠ 0 := fun k hk coreInProof h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have h10Impl : (1 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast hNeInProof 1 (by norm_num) (by omega)
  have memComplSingletonIff : (2 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast hNeInProof 2 (by norm_num) (by omega)
  have h21 : (2 : (ZMod (P : ℕ))) ≠ 1 := fun h => h10Impl (by linear_combination h)
  have hZModNeLinearCombination : (-2 : (ZMod (P : ℕ))) ≠ -1 := fun h => h10Impl (by linear_combination -h)
  let powBoundCastInjective : SpecAlgebraicClosureCarrier → (w.core P).W'.M.F := fun v => boxSum Finset.univ fun k : Fin κ =>
    coneRev (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) v
  let y : Fin 3 → (w.core P).W'.M.F := fun i => padicIntDistinct (artinLSeriesFilter_2 i) • powBoundCastInjective (artinLSeriesFilter_2 i)
  let IsIntegralSubgroupCondition : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun x => (ϖ * padicIntDistinct (mulEqZero (idealInclusion_2 (P : ℕ) x))) • powBoundCastInjective (mulEqZero (idealInclusion_2 (P : ℕ) x))
  let z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun u =>
    if u = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 0 else if u = ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 1 else ϖ • y 2
  have hbase : ∀ i : Fin 3, artinLSeriesFilter_2 i = mulEqZero (![2, 1, 0] i) := by
    intro i
    fin_cases i <;> rfl
  have algebraMapInProof_149 : ∀ v : SpecAlgebraicClosureCarrier, (padicIntDistinct v : ℝ) ≤ 4 := by
    intro v
    cases v <;> norm_num [padicIntDistinct]
  have hy0 : ∀ i, (y i).firstMoment = 0 := by
    intro i
    show (padicIntDistinct (artinLSeriesFilter_2 i) • powBoundCastInjective (artinLSeriesFilter_2 i)).firstMoment = 0
    rw [L2Filtration.mulIdentity_2, hbase i,
      show (powBoundCastInjective (mulEqZero (![2, 1, 0] i))).firstMoment = 0 from (hL h7 E hE (![2, 1, 0] i)).2, mul_zero]
  have hz0Impl : z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 0 := by simp [z']
  have hz1Impl : z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 1 := by simp [z', h10Impl]
  have hz2 : z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 2 := by simp [z', memComplSingletonIff, h21]
  have hc := hC' h7 y z' hy0 hz0Impl hz1Impl hz2
  have hIdealInclusionIdentity_2 : idealInclusion_2 (P : ℕ) ((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 0 := by simp [idealInclusion_2, mulEqZero, SpecAlgebraicClosureCarrier.idealInclusion]
  have hZModEqIdealInclusion : idealInclusion_2 (P : ℕ) ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 1 := by simp [idealInclusion_2, mulEqZero, SpecAlgebraicClosureCarrier.idealInclusion, hZModNeLinearCombination]
  have hIdealInclusionIdentity_21 : idealInclusion_2 (P : ℕ) OnePoint.infty = 2 := by simp [idealInclusion_2, mulEqZero, SpecAlgebraicClosureCarrier.idealInclusion]
  have hHasStrictDerivAtSmulIdentity := ArtinLSeries.ShiftedCoefficientFamilies.zModIdentity_58 (P : ℕ) hP2 IsIntegralSubgroupCondition z'
    (by rw [hz2]; simp only [IsIntegralSubgroupCondition, hIdealInclusionIdentity_2, y, mul_smul]; rfl)
    (by rw [hz1Impl]; simp only [IsIntegralSubgroupCondition, hZModEqIdealInclusion, y, mul_smul]; rfl)
    (by rw [hz0Impl]; simp only [IsIntegralSubgroupCondition, hIdealInclusionIdentity_21, y, mul_smul]; rfl)
  have hPowBound_4 : onePointZMod_16 (P : ℕ) = {((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), OnePoint.infty} := by
    ext x
    simp only [onePointZMod_16, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      fin_cases v <;> simp [mulEqZero, SpecAlgebraicClosureCarrier.idealInclusion]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [mulEqZero, SpecAlgebraicClosureCarrier.idealInclusion]⟩
      · exact ⟨1, by simp [mulEqZero, SpecAlgebraicClosureCarrier.idealInclusion]⟩
      · exact ⟨2, by simp [mulEqZero, SpecAlgebraicClosureCarrier.idealInclusion]⟩
  have hIdealInclusionEqZMod : SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some 0) = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) := by simp [SpecAlgebraicClosureCarrier.idealInclusion]
  have hValueNeZero_16 : (ϖ : ℝ≥0) ≠ 0 := by
    intro h
    have : (ϖ : ℝ) = 0 := by rw [h]; rfl
    linarith
  have hinv : ϖ⁻¹ = (3 : ℝ≥0) * (3 * ϖ)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  show dist (w.A.reduceFiltration P ((3 : ℝ≥0) • (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R
      fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof_7 (κ := κ) J (artinLSeriesFilter_2 i))).Y B))
    ((w.core P).evalEqZero_2 (ϖ⁻¹ • fibZMod (P : ℕ) (onePointZMod_16 (P : ℕ)) IsIntegralSubgroupCondition (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some 0)))) ≤ ResidueFamilyEstimates.oneInProof sc 3
  rw [hPowBound_4, hIdealInclusionEqZMod, ← hHasStrictDerivAtSmulIdentity, hinv, mul_smul, Core.isometryDistEqEq, ArithmeticGaussianGeometry.resIdentity, ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory.distIdentity_41]
  have hlab : ∀ i : Fin 3, dist (w.A.reduceFiltration P ((FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof_7 (κ := κ) J (artinLSeriesFilter_2 i))).Y B))
      ((w.core P).evalEqZero_2 (y i)) ≤ 4 * ResidueFamilyEstimates.oneInProof sc 2 := by
    intro i
    show dist (w.A.reduceFiltration P (padicIntDistinct (artinLSeriesFilter_2 i) • (famInProof_7 (κ := κ) J (artinLSeriesFilter_2 i)).Y B))
      ((w.core P).evalEqZero_2 (padicIntDistinct (artinLSeriesFilter_2 i) • powBoundCastInjective (artinLSeriesFilter_2 i))) ≤ 4 * ResidueFamilyEstimates.oneInProof sc 2
    rw [ArithmeticGaussianGeometry.resIdentity, Core.isometryDistEqEq, ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory.distIdentity_41, hbase i]
    have h := (hL h7 E hE (![2, 1, 0] i)).1
    exact mul_le_mul (algebraMapInProof_149 _) h dist_nonneg (by norm_num)
  rw [Fin.sum_univ_three] at hc
  have pointsInProof_13 := mulBoundInProof_459 hRealEqBy
  have hAlgebraMapNeZero := hlab 0
  have hl1Impl := hlab 1
  have hl2Impl := hlab 2
  push_cast
  linarith

end ArtinLSeries.Filter
