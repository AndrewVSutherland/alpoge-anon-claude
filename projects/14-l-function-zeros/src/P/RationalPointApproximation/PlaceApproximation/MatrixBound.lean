module

public import P.RationalPointApproximation.PlaceApproximation.MatrixIdentity
public import P.RationalPointApproximation.PlaceApproximation.IndepCondition
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.BinaryFormInterpolation.RationalMapPullbacks.ResEqConst
public import P.GaloisReductionEstimates.RationalPointHeights.DistLeLab
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoGtMatrix
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.SubmoduleSystems.L2Filtrations.TendstoGeAtTop

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.ToExtBlockTheory

open MeasureTheory Set
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L}

theorem matrixIdentity_1256 {cp : ExtSpecSubgroupEquivToExtData h.toExt} (S : LamDenseIsDenseLamData h cp p) {x z : h.W.M.F} (hxz : x.firstMoment = z.firstMoment)
    {v : h.W.M.F} {R : ℝ} (hvImpl : L2Filtration.LowStepFtopData v R) (hfin : (range v.step).Finite) :
    conePairing (S.polynomialIdentity x) (S.polynomialIdentity v) - conePairing (S.polynomialIdentity z) (S.polynomialIdentity v) =
      ∫ a, (conePairing (L2Filtration.ofLatticeElement (S.res.red (v.step a))) (S.polynomialIdentity x) - conePairing (L2Filtration.ofLatticeElement (S.res.red (v.step a))) (S.polynomialIdentity z)) := by
  have hmxImpl : (S.polynomialIdentity x).firstMoment = x.firstMoment := (S.res.resIdentity_2 x).1
  have mulRightInProof : (S.polynomialIdentity z).firstMoment = z.firstMoment := (S.res.resIdentity_2 z).1
  have hanti : Antitone (S.polynomialIdentity v).step := (S.polynomialIdentity v).anti
  have hfr : (range (S.polynomialIdentity v).step).Finite := by
    have : range (S.polynomialIdentity v).step = S.res.red '' range v.step := by
      ext T; simp [S.res.resEqRed]
    rw [this]; exact hfin.image _
  have low : ∀ a ≤ -R, (S.polynomialIdentity v).step a = ⊤ := fun a ha => by
    rw [DepSubalgebraEndDegreeDepData.resEqRed, hvImpl.low a ha]; exact S.res.redEqTop
  have high : ∀ a ≥ R + 1, (S.polynomialIdentity v).step a = ⊥ := fun a ha => by
    rw [DepSubalgebraEndDegreeDepData.resEqRed, hvImpl.high a (by linarith)]; exact DepSubalgebraEndDegreeDepData.redEqBot S.res
  have i1Impl := integrableGtSub hanti hfr low high (fun T => conePairing (L2Filtration.ofLatticeElement T) (S.polynomialIdentity x))
    (by simp only [L2Filtration.botEqZero, matrixEqZero_2])
  have i2Impl := integrableGtSub hanti hfr low high (fun T => conePairing (L2Filtration.ofLatticeElement T) (S.polynomialIdentity z))
    (by simp only [L2Filtration.botEqZero, matrixEqZero_2])
  rw [matrixIdentity (S.polynomialIdentity x), matrixIdentity (S.polynomialIdentity z), L2Filtration.degIdentityTopIdentityGt (S.polynomialIdentity v) (S.polynomialIdentity x),
    L2Filtration.degIdentityTopIdentityGt (S.polynomialIdentity v) (S.polynomialIdentity z), L2Filtration.degIdentity_2 i1Impl, L2Filtration.degIdentity_2 i2Impl,
    ← integral_sub i1Impl i2Impl]
  congr 1
  funext a
  simp only [DepSubalgebraEndDegreeDepData.resEqRed, L2Filtration.topIdentity_3, hmxImpl, mulRightInProof, hxz]
  split_ifs <;> ring

theorem matrixBound_44 {cp : ExtSpecSubgroupEquivToExtData h.toExt} (S : LamDenseIsDenseLamData h cp p) {x z w : h.W.M.F} {R c : ℝ} (hR : 0 ≤ R)
    (hw : L2Filtration.LowStepFtopData w R) (hxz : x.firstMoment = z.firstMoment) (hc : 0 ≤ c)
    (step : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨
      S.b x (S.isUnitIffEval (L2Filtration.ofLatticeElement (w.step a))) ≤ S.b z (S.isUnitIffEval (L2Filtration.ofLatticeElement (w.step a))) + c) :
    conePairing (S.polynomialIdentity x) (S.polynomialIdentity w) ≤ conePairing (S.polynomialIdentity z) (S.polynomialIdentity w) + 2 * R * c := by
  have hMultiplicityEqBy : totalRank (S.R.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact S.res.hOneIdentity_5
  have hmM : totalRank (h.W.M.Sub Unit) = 1 := S.surjectiveIffValuation.totalRank_eq_one
  have hmxImpl : (S.polynomialIdentity x).firstMoment = x.firstMoment := (S.res.resIdentity_2 x).1
  have mulRightInProof : (S.polynomialIdentity z).firstMoment = z.firstMoment := (S.res.resIdentity_2 z).1
  have hχ : ∀ a, conePairing (L2Filtration.ofLatticeElement (S.res.red (w.step a))) (S.polynomialIdentity x) -
      conePairing (L2Filtration.ofLatticeElement (S.res.red (w.step a))) (S.polynomialIdentity z) ≤ c := by
    intro a
    rcases step a with ht | hb | s
    · rw [ht, S.res.redEqTop, L2Filtration.topIdentity_3, L2Filtration.topIdentity_3, hmxImpl, mulRightInProof, hxz, sub_self]; exact hc
    · rw [hb, DepSubalgebraEndDegreeDepData.redEqBot, L2Filtration.botEqZero, matrixEqZero_2, matrixEqZero_2, sub_self]; exact hc
    have e1 := LamDenseIsDenseLamData.matrixIdentity_336 S.res x (w.step a)
    have e2 := LamDenseIsDenseLamData.matrixIdentity_336 S.res z (w.step a)
    change S.detEqFromCols.surjectiveIffValuation.b x (S.detEqFromCols.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement (w.step a))) ≤
      S.detEqFromCols.surjectiveIffValuation.b z (S.detEqFromCols.surjectiveIffValuation.isUnitIffEval (L2Filtration.ofLatticeElement (w.step a))) + c at s
    rw [e1, e2, L2Filtration.matrixIdentity_23 hMultiplicityEqBy, L2Filtration.matrixIdentity_23 hMultiplicityEqBy] at s
    change conePairing (S.polynomialIdentity x) _ - (S.polynomialIdentity x).firstMoment * _ ≤ conePairing (S.polynomialIdentity z) _ - (S.polynomialIdentity z).firstMoment * _ + c at s
    rw [hmxImpl, mulRightInProof, hxz, matrixIdentity (S.polynomialIdentity x), matrixIdentity (S.polynomialIdentity z)] at s
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := radius x + radius z + 2 * c + 1 with hK
  have hK0 : 0 < K := by have := valueNonneg x; have := valueNonneg z; positivity
  set δ : ℝ := ε / K with hAddIdentity_8
  have hδ : 0 < δ := div_pos hε hK0
  set v : h.W.M.F := w.discretize δ 0 hδ with hvdef
  have hvImpl : L2Filtration.LowStepFtopData v (R + δ) := hw.inlBound hδ
  have hfin : (range v.step).Finite := hw.rangeInlBound_2 hδ
  have hstepImpl : ∀ a, ∃ b, v.step a = w.step b := fun a => ⟨_, rfl⟩
  have I := matrixIdentity_1256 S hxz hvImpl hfin
  have J := L2Filtration.LowStepFtopData.tailLeENNReal hvImpl (by positivity) hfin
    (fun T => conePairing (L2Filtration.ofLatticeElement (S.res.red T)) (S.polynomialIdentity x) - conePairing (L2Filtration.ofLatticeElement (S.res.red T)) (S.polynomialIdentity z))
    (by simp only [DepSubalgebraEndDegreeDepData.redEqBot, L2Filtration.botEqZero, matrixEqZero_2, sub_self])
    (by simp only [S.res.redEqTop, L2Filtration.topIdentity_3, hmxImpl, mulRightInProof, hxz, sub_self])
    (c := c) (fun a => by obtain ⟨b, hb⟩ := hstepImpl a; rw [hb]; exact hχ b)
  have hd : dist (S.polynomialIdentity w) (S.polynomialIdentity v) ≤ δ := by
    refine (S.res.distBound_9 w v).trans ?_
    have := L2Filtration.IntegralMapAemeasurableTheory.distLeMul hδ (θ := 0) w
    rwa [hmM, Real.sqrt_one, mul_one] at this
  have l1 := ZeroFreeHalfPlane.matrixLeDist (S.polynomialIdentity w) (S.polynomialIdentity v) (S.polynomialIdentity x)
  have l2Impl := ZeroFreeHalfPlane.matrixLeDist (S.polynomialIdentity v) (S.polynomialIdentity w) (S.polynomialIdentity z)
  rw [dist_comm] at l2Impl
  rw [(S.res.resIdentity_2 x).2] at l1
  rw [(S.res.resIdentity_2 z).2] at l2Impl
  rw [matrixIdentity (S.polynomialIdentity x) (S.polynomialIdentity w), matrixIdentity (S.polynomialIdentity z) (S.polynomialIdentity w)]
  rw [matrixIdentity (S.polynomialIdentity x) (S.polynomialIdentity v), matrixIdentity (S.polynomialIdentity z) (S.polynomialIdentity v)] at I
  have hx0 := valueNonneg x
  have hz0Impl := valueNonneg z
  have m1 : dist (S.polynomialIdentity w) (S.polynomialIdentity v) * radius x ≤ δ * radius x := mul_le_mul_of_nonneg_right hd hx0
  have prodEqMul : dist (S.polynomialIdentity w) (S.polynomialIdentity v) * radius z ≤ δ * radius z := mul_le_mul_of_nonneg_right hd hz0Impl
  have hTrdegEqBy : δ * K = ε := by rw [hAddIdentity_8]; field_simp
  have : δ * radius x + δ * radius z + 2 * δ * c ≤ ε := by
    rw [← hTrdegEqBy, hK]; nlinarith
  nlinarith [I, J]

end ArtinLSeries.PlaceApproximation.ToExtBlockTheory
