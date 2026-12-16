module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.RationalPointApproximation.PlaceApproximation.MatrixIdentity
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.BinaryFormInterpolation.RationalMapPullbacks.ResEqConst
public import P.GaloisReductionEstimates.RationalPointHeights.DistLeLab
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiLeENNReal
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData.FtopDenseIffTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L}
  (S : LamDenseIsDenseLamData h c p)

theorem matrixBound_136 {u u' : h.W.M.F} (hu : QuantitativeImpl.QuantitativeCondition h u) (hu' : QuantitativeImpl.QuantitativeCondition h u') (ihInProof_2 : L2Filtration.IsOpposite u u')
    (y : h.W.M.F) : conePairing (S.polynomialIdentity u) (S.polynomialIdentity y) ≤ -conePairing u' y := by
  have hu0 := QuantitativeImpl.QuantitativeCondition.valueEqZero_6 hu
  have hCoeffEqHu := QuantitativeImpl.QuantitativeCondition.valueEqZero_6 hu'
  have hmM : totalRank (h.W.M.Sub Unit) = 1 := S.surjectiveIffValuation.totalRank_eq_one
  have hMultiplicityEqBy : totalRank (S.R.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact S.res.hOneIdentity_5
  have hResEqResIdentity : (S.res.resInProof u).firstMoment = 0 := (DepSubalgebraEndDegreeDepData.resIdentity_2 S.res u).1.trans hu0
  have pt : ∀ U : h.W.M.Sub Unit, conePairing (L2Filtration.ofLatticeElement (S.res.red U)) (S.res.resInProof u) ≤ -conePairing (L2Filtration.ofLatticeElement U) u' := by
    intro U
    have e := matrixIdentity_336 S.res u U
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨x', hx', rfl⟩ := hu'
    have hl := S.line x x' hx hx' ihInProof_2 (S.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) (S.surjectiveIffValuation.integralIdentityIdentity (L2Filtration.ofLatticeElement U) (L2Filtration.ofLatticeElement U)).2.1
    have b2Impl := (S.surjectiveIffValuation.matrixEqDist (h.W.F x') (L2Filtration.ofLatticeElement U)).1
    have c1 := L2Filtration.matrixIdentity_23 hMultiplicityEqBy (S.res.resInProof (h.W.F x)) (L2Filtration.ofLatticeElement (S.res.red U))
    have c2 := L2Filtration.matrixIdentity_23 hmM (h.W.F x') (L2Filtration.ofLatticeElement U)
    rw [hResEqResIdentity, zero_mul, sub_zero] at c1
    rw [hCoeffEqHu, zero_mul, sub_zero] at c2
    rw [matrixIdentity (L2Filtration.ofLatticeElement (S.res.red U)), matrixIdentity (L2Filtration.ofLatticeElement U)]
    change S.surjectiveIffValuation.b (h.W.F x) (S.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) + S.surjectiveIffValuation.b (h.W.F x') (S.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement U)) ≤ 0 at hl
    linarith
  have ftop : conePairing (L2Filtration.ofLatticeElement (S.res.red ⊤)) (S.res.resInProof u) = 0 := by
    rw [S.res.redEqTop, L2Filtration.topIdentity_3, hResEqResIdentity]
  have adjoinEqTop_4 : -conePairing (L2Filtration.ofLatticeElement (⊤ : h.W.M.Sub Unit)) u' = 0 := by
    rw [L2Filtration.topIdentity_3, hCoeffEqHu, neg_zero]
  have fin : ∀ z : h.W.M.F, (Set.range z.step).Finite → conePairing (S.res.resInProof u) (S.res.resInProof z) ≤ -conePairing u' z := by
    intro z hz
    have e1 : L2Filtration.integratedDegree (fun T => conePairing (L2Filtration.ofLatticeElement T) (S.res.resInProof u)) (S.res.resInProof z) =
        L2Filtration.integratedDegree (fun T => conePairing (L2Filtration.ofLatticeElement (S.res.red T)) (S.res.resInProof u)) z := by
      unfold L2Filtration.integratedDegree
      simp only [DepSubalgebraEndDegreeDepData.resEqRed, S.res.redEqTop]
    have e2 : L2Filtration.integratedDegree (fun T => -conePairing (L2Filtration.ofLatticeElement T) u') z = -L2Filtration.integratedDegree (fun T => conePairing (L2Filtration.ofLatticeElement T) u') z := by
      unfold L2Filtration.integratedDegree
      have hr : ∀ a : ℝ, -conePairing (L2Filtration.ofLatticeElement (z.step a)) u' - -conePairing (L2Filtration.ofLatticeElement ⊤) u' =
          -(conePairing (L2Filtration.ofLatticeElement (z.step a)) u' - conePairing (L2Filtration.ofLatticeElement ⊤) u') := fun a => by ring
      simp_rw [hr]
      rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg]
      ring
    have hm := ValBotLintegralLiminfLeTheory.degIdentityPairIdentityLe (f := fun T => conePairing (L2Filtration.ofLatticeElement (S.res.red T)) (S.res.resInProof u))
      (g := fun T => -conePairing (L2Filtration.ofLatticeElement T) u')
      (by simp only [DepSubalgebraEndDegreeDepData.redEqBot, L2Filtration.botEqZero, matrixEqZero_2])
      (by simp only [L2Filtration.botEqZero, matrixEqZero_2, neg_zero]) hz
      (fun a _ => pt (z.step a)) (fun a _ => by simp only [ftop, adjoinEqTop_4, sub_zero]; exact pt (z.step a))
    rw [matrixIdentity (S.res.resInProof u), L2Filtration.degIdentityTopIdentityGt, e1, matrixIdentity u', L2Filtration.degIdentityTopIdentityGt, ← e2]
    exact hm
  show conePairing (S.res.resInProof u) (S.res.resInProof y) ≤ -conePairing u' y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := radius u + radius u' + 1 with hK
  have hK0 : 0 < K := by have := valueNonneg u; have := valueNonneg u'; positivity
  obtain ⟨y₀, hy₀, hfin⟩ := Metric.dense_iff.mp L2Filtration.denseRangeInProof y (ε / K) (div_pos hε hK0)
  have hd : dist y₀ y < ε / K := hy₀
  have hd0Impl : 0 ≤ dist y₀ y := dist_nonneg
  have h0 := fin y₀ hfin
  have h1 := ZeroFreeHalfPlane.matrixLeDist (S.res.resInProof y) (S.res.resInProof y₀) (S.res.resInProof u)
  have hdr : dist (S.res.resInProof y) (S.res.resInProof y₀) ≤ dist y₀ y := by
    rw [dist_comm y₀]; exact DepSubalgebraEndDegreeDepData.distBound_9 S.res y y₀
  rw [(DepSubalgebraEndDegreeDepData.resIdentity_2 S.res u).2] at h1
  have h2 := ZeroFreeHalfPlane.matrixLeDist y y₀ u'
  rw [dist_comm y y₀] at h2
  have hnuImpl := valueNonneg u
  have h3 : dist (S.res.resInProof y) (S.res.resInProof y₀) * radius u ≤ dist y₀ y * radius u := mul_le_mul_of_nonneg_right hdr hnuImpl
  have h4 : dist y₀ y * K ≤ ε := by
    have := mul_le_mul_of_nonneg_left hd.le hK0.le
    rw [mul_div_cancel₀ _ hK0.ne'] at this
    linarith [mul_comm K (dist y₀ y)]
  rw [matrixIdentity (S.res.resInProof u) (S.res.resInProof y), matrixIdentity (S.res.resInProof u) (S.res.resInProof y₀)] at *
  rw [matrixIdentity u' y, matrixIdentity u' y₀] at *
  have h5 : dist y₀ y * K = dist y₀ y * radius u + dist y₀ y * radius u' + dist y₀ y := by rw [hK]; ring
  have h1Impl : conePairing (S.res.resInProof y) (S.res.resInProof u) - conePairing (S.res.resInProof y₀) (S.res.resInProof u) ≤
      dist (S.res.resInProof y) (S.res.resInProof y₀) * radius u := h1
  have h2' : conePairing y u' - conePairing y₀ u' ≤ dist y₀ y * radius u' := h2
  have h0Impl : conePairing (S.res.resInProof y₀) (S.res.resInProof u) ≤ -conePairing y₀ u' := h0
  have s1 : conePairing (S.res.resInProof y) (S.res.resInProof u) ≤ conePairing (S.res.resInProof y₀) (S.res.resInProof u) + dist y₀ y * radius u := by
    linarith [h1Impl, h3]
  have s2 : -conePairing y₀ u' ≤ -conePairing y u' + dist y₀ y * radius u' := by linarith [h2']
  have s3Impl : dist y₀ y * radius u + dist y₀ y * radius u' ≤ ε := by linarith [h4, h5, hd0Impl]
  show conePairing (S.res.resInProof y) (S.res.resInProof u) ≤ -conePairing y u' + ε
  linarith [s1, s2, s3Impl, h0Impl]

theorem polynomialIdentity_12 {u u' : h.W.M.F} (hu : QuantitativeImpl.QuantitativeCondition h u) (hu' : QuantitativeImpl.QuantitativeCondition h u') (ihInProof_2 : L2Filtration.IsOpposite u u') :
    L2Filtration.IsOpposite (S.polynomialIdentity u) (S.polynomialIdentity u') := by
  have hvImpl : conePairing (S.res.resInProof u) (S.res.resInProof u') ≤ -conePairing u' u' := matrixBound_136 S hu hu' ihInProof_2 u'
  have hk := (ihInProof_2.sEqStep u').1 ihInProof_2.constSmulConst
  unfold DepSubalgebraEndDegreeDepData.resInProof at hvImpl
  have key := (L2Filtration.matrixIdentity_18 (S.res.red (κ := Unit)) (fun U => S.res.finrankBoundPolynomialIdentity U) S.res.redEqTop u u').1
  have e : conePairing (L2Filtration.mapRankPreserving (S.res.red (κ := Unit)) (fun U => S.res.finrankBoundPolynomialIdentity U) S.res.redEqTop u)
      (L2Filtration.mapRankPreserving (S.res.red (κ := Unit)) (fun U => S.res.finrankBoundPolynomialIdentity U) S.res.redEqTop u') = conePairing u u' := by
    rw [matrixIdentity u' u] at hk
    linarith
  show L2Filtration.IsOpposite (S.res.resInProof u) (S.res.resInProof u')
  unfold DepSubalgebraEndDegreeDepData.resInProof
  exact ihInProof_2.isometryOfDistEq _ _ _ (L2Filtration.distIdentity_50 _ _ _ e)

theorem resEqMatrix {u u' y : h.W.M.F} (hu : QuantitativeImpl.QuantitativeCondition h u) (hu' : QuantitativeImpl.QuantitativeCondition h u') (ihInProof_2 : L2Filtration.IsOpposite u u')
    (hk : L2Filtration.PairingsCancelOnSteps u u' y) :
    L2Filtration.PairingsCancelOnSteps (S.polynomialIdentity u) (S.polynomialIdentity u') (S.polynomialIdentity y) ∧ conePairing (S.polynomialIdentity y) (S.polynomialIdentity u) = conePairing y u ∧
      S.polynomialIdentity (y ⊞₂ u) = S.polynomialIdentity y ⊞₂ S.polynomialIdentity u := by
  have hr : L2Filtration.IsOpposite (S.res.resInProof u) (S.res.resInProof u') := polynomialIdentity_12 S hu hu' ihInProof_2
  show L2Filtration.PairingsCancelOnSteps (S.res.resInProof u) (S.res.resInProof u') (S.res.resInProof y) ∧ conePairing (S.res.resInProof y) (S.res.resInProof u) = conePairing y u ∧
    S.res.resInProof (y ⊞₂ u) = S.res.resInProof y ⊞₂ S.res.resInProof u
  unfold DepSubalgebraEndDegreeDepData.resInProof at hr ⊢
  have key : ∀ a b : h.W.M.F, conePairing a b ≤ conePairing (L2Filtration.mapRankPreserving (S.res.red (κ := Unit)) (fun U => S.res.finrankBoundPolynomialIdentity U) S.res.redEqTop a)
      (L2Filtration.mapRankPreserving (S.res.red (κ := Unit)) (fun U => S.res.finrankBoundPolynomialIdentity U) S.res.redEqTop b) :=
    fun a b => (L2Filtration.matrixIdentity_18 _ (fun U => S.res.finrankBoundPolynomialIdentity U) S.res.redEqTop a b).1
  have hk0Impl := (ihInProof_2.sEqStep y).1 hk
  have hle := hr.matrixNonpos (L2Filtration.mapRankPreserving (S.res.red (κ := Unit)) (fun U => S.res.finrankBoundPolynomialIdentity U) S.res.redEqTop y)
  have h1 := key y u
  have h2 := key y u'
  have hip : conePairing (L2Filtration.mapRankPreserving (S.res.red (κ := Unit)) (fun U => S.res.finrankBoundPolynomialIdentity U) S.res.redEqTop y)
      (L2Filtration.mapRankPreserving (S.res.red (κ := Unit)) (fun U => S.res.finrankBoundPolynomialIdentity U) S.res.redEqTop u) = conePairing y u := by linarith
  refine ⟨(hr.sEqStep _).2 (by linarith), hip, ?_⟩
  exact L2Filtration.distIdentityEq _ (fun U => S.res.finrankBoundPolynomialIdentity U) S.res.redEqTop y u hip

end ArtinLSeries.LamDenseIsDenseLamData.FtopDenseIffTheory
