module

public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
import P.RationalPointApproximation.FamilyOperations.SupportMonomialLeDist3
import P.RationalPointApproximation.FamilyOperations.OneLeLog
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.ResidueGeometry.UnipotentAveraging.ExpMemC
import P.ResidueGeometry.ResidueFamilies.CompletionIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.HsoneDivLtDivOfPosRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private theorem sumBound_72 {A : ArithmeticGaussianGeometry} {k : ℕ} (D : BinaryForms.Data A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    radius (D.saturatedFiltration.fiber p) ≤ ∑ v, radius (D.z v) := by
  let D' : BinaryForms.Data A.M k :=
    { g := D.g, det := D.det, pairwise_point_ne := D.pairwise_point_ne, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => ResidueGeometry.ExpectSumCommExpectConstTheory.ceilNonpos }
  have hCardLeR : D'.sumR = 0 := by simp [BinaryForms.Data.sumR, D']
  have hm : totalRank (A.M.Sub Unit) = 1 := ResidueGeometry.subEqOne A
  have hctr : radius (D'.saturatedFiltration.fiber p).shiftByNegFirstMoment ≤ 0 := by
    have h := IsCoprimePadicValIntTheory.rBound_2 (D'.onePointInfty hp)
    rwa [hCardLeR, Nat.cast_zero] at h
  have spanUniv_33 : (D'.saturatedFiltration.fiber p).firstMoment = 0 := by
    rw [D'.sumIdentity_3 hp]
    simp [D', L2Filtration.valueEqZero_6]
  have hsq := L2Filtration.powIdentity_3 hm (D'.saturatedFiltration.fiber p)
  have h0 : radius (D'.saturatedFiltration.fiber p) = 0 := by
    have hc0 : radius (D'.saturatedFiltration.fiber p).shiftByNegFirstMoment = 0 := le_antisymm hctr (valueNonneg _)
    rw [hc0, spanUniv_33] at hsq
    have h2 : radius (D'.saturatedFiltration.fiber p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := BinaryForms.distBound_11 D D' rfl p hp
  calc radius (D.saturatedFiltration.fiber p) ≤ dist (D.saturatedFiltration.fiber p) (D'.saturatedFiltration.fiber p) + radius (D'.saturatedFiltration.fiber p) := ResidueGeometry.InjInjectivePadicValNatData.distBound_65 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, radius (D.z v) := rfl

private theorem stepIdentityStepBoundGe {w : ZeroFreeHalfPlane.PairMemDomUpperData} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : StepCondition u (R / t)) : (t • u).truncate (R : ℝ≥0) = t • u := by
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply L2Filtration.ext
  funext a
  rw [L2Filtration.stepIdentity, L2Filtration.stepBoundInProof (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ ht0Impl, neg_mul, div_mul_cancel₀ _ ht0Impl.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) ht0Impl

private theorem distBound_97 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : StepCondition u (R / t)) (hud : dist u x ≤ o) :
    dist (BinaryForms.roundedTruncation R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have eRImpl : dist ((t • x).truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R (t • x)) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • x).truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).truncate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [stepIdentityStepBoundGe ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (BinaryForms.roundedTruncation R (t • x)) ((t • x).truncate (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (BinaryForms.roundedTruncation R (t • x)) ((t • x).truncate (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem stepConditionR {w : ZeroFreeHalfPlane.PairMemDomUpperData} {u : w.A.M.F} {R R' : ℝ} (hu : StepCondition u R) (h : R ≤ R') :
    StepCondition u R' := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt h ha)⟩
  rw [← h1]
  exact u.anti (by linarith)

private theorem artinLSeriesLe (v : SpecAlgebraicClosureCarrier) : (3 : ℝ) ≤ padicIntDistinct v ∧ (padicIntDistinct v : ℝ) ≤ 4 := by
  cases v <;> norm_num [padicIntDistinct]

private theorem gcdCondition_2 : GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

private theorem hLeAdd {C₀ ϖ intermediateFieldSubmatrix CharZeroSubmoduleCondition M L unpairPair MatrixDetCondition_4 hSumEqBy sumBound_17 : ℝ} (hϖ : 1 ≤ ϖ) (hL : 0 ≤ L)
    (hSumBoundNonneg : 0 ≤ sumBound_17) (injectiveAlgebraMap_25 : unpairPair * Real.log (6 * unpairPair) = L * ϖ) (hSLeMul_2 : hSumEqBy ≤ ϖ * intermediateFieldSubmatrix + 3 * ϖ * CharZeroSubmoduleCondition)
    (hSumBoundLePow : sumBound_17 ≤ 75 * ϖ ^ 2 * M ^ 2)
    (hDF : MatrixDetCondition_4 ≤ hSumEqBy + C₀ * 3 * Real.log (2 * 2) * sumBound_17 + C₀ * 3 * unpairPair * Real.log (2 * 3 * unpairPair)) :
    MatrixDetCondition_4 / (3 * ϖ) ≤ intermediateFieldSubmatrix / 3 + CharZeroSubmoduleCondition + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L := by
  have hValueNeZero_16 : 0 < ϖ := by linarith
  have hC0Impl : 0 ≤ |C₀| := abs_nonneg C₀
  have hLogEqBy_4 : Real.log (2 * 2) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 2 by norm_num)
    linarith
  have hLogIdentity_45 : 0 ≤ Real.log (2 * 2) := Real.log_nonneg (by norm_num)
  have coefficientNormInProof : C₀ * 3 * Real.log (2 * 2) * sumBound_17 ≤ |C₀| * 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
    have h1 : C₀ * (3 * Real.log (2 * 2) * sumBound_17) ≤ |C₀| * (3 * Real.log (2 * 2) * sumBound_17) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
    have h2 : 3 * Real.log (2 * 2) * sumBound_17 ≤ 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
      have h3 : Real.log (2 * 2) * sumBound_17 ≤ 3 * (75 * ϖ ^ 2 * M ^ 2) :=
        mul_le_mul hLogEqBy_4 hSumBoundLePow hSumBoundNonneg (by norm_num)
      linarith
    have h4 : |C₀| * (3 * Real.log (2 * 2) * sumBound_17) ≤ |C₀| * (3 * 3 * (75 * ϖ ^ 2 * M ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 hC0Impl
    linarith
  have hLogIdentity_243 : Real.log (2 * 3 * unpairPair) = Real.log (6 * unpairPair) := by norm_num
  have hT2Impl : C₀ * 3 * unpairPair * Real.log (2 * 3 * unpairPair) ≤ |C₀| * 3 * (L * ϖ) := by
    rw [hLogIdentity_243, mul_assoc, injectiveAlgebraMap_25]
    have : 0 ≤ 3 * (L * ϖ) := by positivity
    calc C₀ * 3 * (L * ϖ) = C₀ * (3 * (L * ϖ)) := by ring
      _ ≤ |C₀| * (3 * (L * ϖ)) := mul_le_mul_of_nonneg_right (le_abs_self C₀) this
      _ = |C₀| * 3 * (L * ϖ) := by ring
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem aevalMembershipBound {C₀ ϖ aevalMembership_48 aevalMembership δ intermediateFieldSubmatrix CharZeroSubmoduleCondition M L Dc : ℝ} (hϖ : 1 ≤ ϖ) (hAevalMembershipLeOne : 0 ≤ aevalMembership) (hδ : 0 ≤ δ)
    (hsC : 0 ≤ intermediateFieldSubmatrix) (hPowBound_77 : 0 ≤ CharZeroSubmoduleCondition) (hL : 0 ≤ L) (hM : 0 ≤ ϖ * M ^ 2)
    (hDrestrict : Dc ≤ intermediateFieldSubmatrix / 3 + CharZeroSubmoduleCondition + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L) :
    3 * (aevalMembership_48 + (4 * aevalMembership + δ) + 5 / ϖ) + δ ≤ 3 * aevalMembership_48 + (700 * |C₀| + 100) * (aevalMembership + δ + 1 / ϖ) ∧
    3 * Dc + CharZeroSubmoduleCondition ≤ intermediateFieldSubmatrix + (700 * |C₀| + 100) * (ϖ * M ^ 2 + L + CharZeroSubmoduleCondition) ∧
    3 * ((4 * aevalMembership + δ) + 10 / ϖ) + δ ≤ (700 * |C₀| + 100) * (aevalMembership + δ + 1 / ϖ) ∧
    Dc ≤ (700 * |C₀| + 100) * (intermediateFieldSubmatrix + ϖ * M ^ 2 + L + CharZeroSubmoduleCondition) := by
  have hC0Impl : 0 ≤ |C₀| := abs_nonneg C₀
  have hu : 0 ≤ 1 / ϖ := by positivity
  have h5 : 5 / ϖ = 5 * (1 / ϖ) := by ring
  have h10Impl : 10 / ϖ = 10 * (1 / ϖ) := by ring
  have hp1 : 0 ≤ |C₀| * (aevalMembership + δ + 1 / ϖ) := by positivity
  have hp2 : 0 ≤ |C₀| * (ϖ * M ^ 2) := mul_nonneg hC0Impl hM
  have hp3 : 0 ≤ |C₀| * L := mul_nonneg hC0Impl hL
  have hPowEqZeroLe : 0 ≤ |C₀| * CharZeroSubmoduleCondition := mul_nonneg hC0Impl hPowBound_77
  have hPBound : 0 ≤ |C₀| * intermediateFieldSubmatrix := mul_nonneg hC0Impl hsC
  rw [h5, h10Impl]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem oneLeUnpairPair : ∃ C₀ : ℝ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (mvPolynomialInProof_7 : Fin 3 → w.A.M.F) (unpairPair : ℕ)
    (hz : ∀ v, BinaryForms.IsIntegerStepWithin (mvPolynomialInProof_7 v) unpairPair), (∀ v, w.A.IsFiniteStepGenerated (mvPolynomialInProof_7 v)) → 1 ≤ unpairPair →
    w.d.D ((FamilyOperations.dataInProof injectiveInProof_2 mvPolynomialInProof_7 unpairPair hz).saturatedFiltration.fiber (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) ≤
      ∑ v, w.d.D (mvPolynomialInProof_7 v) + C₀ * 3 * Real.log (2 * 2) * ∑ v, radius (mvPolynomialInProof_7 v) ^ 2 +
        C₀ * 3 * unpairPair * Real.log (2 * 3 * unpairPair) := by
  obtain ⟨C₀, hC₀⟩ := ArtinLSeries.NodeInterpolation.TaylorMatrix.oneLeLog_18
  refine ⟨C₀, fun w mvPolynomialInProof_7 unpairPair hz hfin sqrtInProof_23 => ?_⟩
  have hgzImpl : ∀ v : Fin 3, (FamilyOperations.dataInProof injectiveInProof_2 mvPolynomialInProof_7 unpairPair hz).g v =
      intMatrixCast ℚ (ArtinLSeries.NodeInterpolation.zMod_9 ((![0, 1, 2] : Fin 3 → ℤ) v)) := fun v => rfl
  have honeImpl : ∀ v : Fin 3, (ArtinLSeries.NodeInterpolation.zMod_9 ((![0, 1, 2] : Fin 3 → ℤ) v)).det = 1 := fun v => by
    simp [ArtinLSeries.NodeInterpolation.zMod_9, Matrix.det_fin_two]
  have hbdImpl : ∀ v : Fin 3, maxEntryNatAbs (ArtinLSeries.NodeInterpolation.zMod_9 ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold maxEntryNatAbs
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases v <;> fin_cases i <;> fin_cases l <;> simp [ArtinLSeries.NodeInterpolation.zMod_9]
  let E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData w.A 3 := ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData.mk (FamilyOperations.dataInProof injectiveInProof_2 mvPolynomialInProof_7 unpairPair hz)
    (fun v => ArtinLSeries.NodeInterpolation.zMod_9 ((![0, 1, 2] : Fin 3 → ℤ) v)) hgzImpl honeImpl hfin 2 hbdImpl
  have hsone := hC₀ w.A w.d 3 E ![0, 1, 2] 2 unpairPair (by norm_num) injectiveInProof_2 (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) sqrtInProof_23
  have hoff : (FamilyOperations.dataInProof injectiveInProof_2 mvPolynomialInProof_7 unpairPair hz).subalgebraMvPolynomial ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [BinaryForms.Data.natDegreeNeEval, hgzImpl]
    fin_cases v <;> simp [ArtinLSeries.NodeInterpolation.zMod_9]
  have hOnePointEqGam : (FamilyOperations.dataInProof injectiveInProof_2 mvPolynomialInProof_7 unpairPair hz).saturatedFiltration.fiber (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = E.ringHomBound (1, 0) := by
    rw [show (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = ((1 : ℚ), (0 : ℚ)) by simp]
    exact BinaryForms.Data.stepIdentityUnusedVariablesEq _ hoff
  rw [hOnePointEqGam]
  push_cast at hsone
  exact hsone

private theorem famLeAdd {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] (ϖ : ℝ≥0) (hϖ : 1 ≤ ϖ) (unpairPair : ℕ)
    (y : Fin 3 → FamImpl w Γ) (X₀ : MixedSampleSpace → Γ) (hValuationIdentity_3 : IsUniformLocal X₀) {R o b : ℝ} (D : Fin 3 → ℝ)
    (hy : ∀ v, RationalPointInProof (y v) R (D v) o) (hR : R ≤ unpairPair / ϖ) (hb : ∀ v, radius ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ b) :
    radius ((FamImpl.smul 3 (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ unpairPair y)).Y X₀) ≤ 3 * (2 * (ϖ * o) + 1 + b) / ϖ := by
  have hOneStrictBound_5 : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by linarith
  have hNNRealIdentity_2 : (0 : ℝ≥0) < ϖ := by exact_mod_cast hValueNeZero_16
  show radius ((3 : ℝ≥0) • FamilyOperations.relationsInProof injectiveInProof_2 (1, 0) ϖ unpairPair y X₀) ≤ _
  unfold FamilyOperations.relationsInProof
  rw [valuationIdentity_3, valuationIdentity_3]
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hp : (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) ≠ 0 := by simp
  have hctr := L2Filtration.powIdentity_3 hm ((FamilyOperations.supportMonomialData_2 injectiveInProof_2 ϖ unpairPair y X₀).saturatedFiltration.fiber (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)))
  have hInjectiveBound : radius ((FamilyOperations.supportMonomialData_2 injectiveInProof_2 ϖ unpairPair y X₀).saturatedFiltration.fiber (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).shiftByNegFirstMoment ≤
      radius ((FamilyOperations.supportMonomialData_2 injectiveInProof_2 ϖ unpairPair y X₀).saturatedFiltration.fiber (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) := by
    refine (pow_le_pow_iff_left₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ((FamilyOperations.supportMonomialData_2 injectiveInProof_2 ϖ unpairPair y X₀).saturatedFiltration.fiber (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).firstMoment]
  have hG := sumBound_72 (FamilyOperations.supportMonomialData_2 injectiveInProof_2 ϖ unpairPair y X₀) hp
  have hlab : ∀ v, radius ((FamilyOperations.supportMonomialData_2 injectiveInProof_2 ϖ unpairPair y X₀).z v) ≤ 2 * (ϖ * o) + 1 + b := by
    intro v
    show radius (BinaryForms.roundedTruncation unpairPair ((ϖ : ℝ≥0) • (y v).Y X₀)) ≤ _
    obtain ⟨u, hu, hud⟩ := hy v X₀ hValuationIdentity_3
    have hd := distBound_97 hNNRealIdentity_2 (stepConditionR hu.range hR) hud
    have h1 := ResidueGeometry.InjInjectivePadicValNatData.distBound_65 (BinaryForms.roundedTruncation unpairPair ((ϖ : ℝ≥0) • (y v).Y X₀)) ((ϖ : ℝ≥0) • (y v).Y X₀)
    linarith [hb v]
  rw [Fin.sum_univ_three] at hG
  have hsum := add_le_add (add_le_add (hlab 0) (hlab 1)) (hlab 2)
  have key : radius ((FamilyOperations.supportMonomialData_2 injectiveInProof_2 ϖ unpairPair y X₀).saturatedFiltration.fiber (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).shiftByNegFirstMoment ≤
      3 * (2 * (ϖ * o) + 1 + b) := by linarith
  simp only [Int.cast_one, Int.cast_zero] at key
  push_cast
  rw [le_div_iff₀ hValueNeZero_16]
  have e : (3 : ℝ) * ((3 * (ϖ : ℝ))⁻¹ *
      radius ((FamilyOperations.supportMonomialData_2 injectiveInProof_2 ϖ unpairPair y X₀).saturatedFiltration.fiber ((1 : ℚ), (0 : ℚ))).shiftByNegFirstMoment) * ϖ =
      radius ((FamilyOperations.supportMonomialData_2 injectiveInProof_2 ϖ unpairPair y X₀).saturatedFiltration.fiber ((1 : ℚ), (0 : ℚ))).shiftByNegFirstMoment := by
    field_simp
  rw [e]
  exact key

private theorem aevalMembershipBound_2 {C₀ ϖ ν aevalMembership δ : ℝ} (hϖ : 1 ≤ ϖ) (hν : 0 ≤ ν) (hAevalMembershipLeOne : 0 ≤ aevalMembership)
    (hδ1 : δ ≤ 1) : 3 * (2 * (ϖ * (4 * aevalMembership + δ)) + 1 + 4 * ϖ * ν) / ϖ ≤ (700 * |C₀| + 100) * (ν + aevalMembership + 1) := by
  have hValueNeZero_16 : 0 < ϖ := by linarith
  have hC0Impl : 0 ≤ |C₀| := abs_nonneg C₀
  rw [div_le_iff₀ hValueNeZero_16]
  have h1 : 0 ≤ |C₀| * (ν + aevalMembership + 1) * ϖ := by positivity
  have h2 : ϖ * δ ≤ ϖ := by nlinarith
  nlinarith [mul_nonneg hValueNeZero_16.le hν, mul_nonneg hValueNeZero_16.le hAevalMembershipLeOne]

theorem unpairPairLeAevalMembership : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) {Γ : Type} [Fintype Γ] {S S₁ δ : ℝ}, ElimBoundHRData S S₁ δ →
    ∀ (ϖ : ℝ≥0), 1 ≤ ϖ → ∀ (unpairPair : ℕ) (z : SpecAlgebraicClosureCarrier → FamImpl w Γ) (SizedSubringUnivDescPochhammerClass : SpecAlgebraicClosureCarrier → ℝ) {subringInProof_27 aevalMembership ν : ℝ},
    0 ≤ subringInProof_27 → 0 ≤ aevalMembership → 0 ≤ ν → (∀ i, 0 ≤ SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i)) →
    (∀ i, RationalPointInProof (z (artinLSeriesFilter_2 i)) subringInProof_27 (SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i)) aevalMembership) → (∀ i, submoduleInProof_46 (z (artinLSeriesFilter_2 i)) ≤ ν) →
    (ϖ : ℝ) * (4 * subringInProof_27 + 4 * aevalMembership + 2) + 4 ≤ unpairPair → (unpairPair : ℝ) / ϖ + 4 * subringInProof_27 + 4 * aevalMembership + 10 ≤ S₁ →
    C * (∑ i, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i) + ϖ * (ν + aevalMembership + 1) ^ 2 + unpairPair * Real.log (6 * unpairPair) / ϖ +
      S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 →
    RationalPointInProof (famInProof_3 ϖ unpairPair z) (3 * (unpairPair / ϖ) + C * (aevalMembership + δ + 1 / ϖ))
            (∑ i, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i) +
              C * (ϖ * (ν + aevalMembership + 1) ^ 2 + unpairPair * Real.log (6 * unpairPair) / ϖ + S₁ ^ 6 * Real.log S))
            (C * (aevalMembership + δ + 1 / ϖ)) ∧
      submoduleInProof_46 (famInProof_3 ϖ unpairPair z) ≤ C * (ν + aevalMembership + 1) := by
  obtain ⟨C₀, hC₀⟩ := oneLeUnpairPair
  refine ⟨700 * |C₀| + 100, by linarith [abs_nonneg C₀], ?_⟩
  intro w Γ _ S S₁ δ hr ϖ hϖ unpairPair z SizedSubringUnivDescPochhammerClass subringInProof_27 aevalMembership ν toExtInProof_20 hAevalMembershipLeOne hν hDz hzr hznImpl houseCoeff hS₁ hS
  have hC0Impl : 0 ≤ |C₀| := abs_nonneg C₀
  have hOneStrictBound_5 : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by linarith
  have hPowEqPowPos_12 : (10 : ℝ) ^ 9 ≤ S₁ := hr.hPowBound_6
  have hSBound_3 : (100 : ℝ) ≤ S := hr.hPowLeS
  have hδ1 : δ ≤ 1 := hr.hOneBound
  have hValueNonneg : 0 ≤ δ := le_trans (by positivity) hr.hLe_9
  have hUnpairPairIdentity_4 : (4 : ℝ) ≤ unpairPair := by nlinarith
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hPowBound_77 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogBound_40
  have hLogLePow_15 : 0 ≤ Real.log (6 * unpairPair) := Real.log_nonneg (by linarith)
  have integerInProof_27 : 0 ≤ (unpairPair : ℝ) * Real.log (6 * unpairPair) / ϖ := by positivity
  have hM0Impl : 0 ≤ (ϖ : ℝ) * (ν + aevalMembership + 1) ^ 2 := by positivity
  have algebraMapInProof_149 := fun i : Fin 3 => artinLSeriesLe (artinLSeriesFilter_2 i)
  have hRangeEqSumNonneg : 0 ≤ ∑ i, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(algebraMapInProof_149 i).1]) (hDz i)
  have hFactorialBoundDistinct : 0 ≤ ∑ i, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i) + ϖ * (ν + aevalMembership + 1) ^ 2 +
      unpairPair * Real.log (6 * unpairPair) / ϖ + S₁ ^ 6 * Real.log S := by linarith
  have hbig : ∑ i, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i) + ϖ * (ν + aevalMembership + 1) ^ 2 + unpairPair * Real.log (6 * unpairPair) / ϖ +
      S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 :=
    le_trans (le_mul_of_one_le_left hFactorialBoundDistinct (by linarith)) hS
  have hSubringEqBy_16 : subringInProof_27 ≤ S₁ := by
    have : 0 ≤ (unpairPair : ℝ) / ϖ := by positivity
    linarith
  have hPowEqBy_704 : ∀ i, SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i) ≤ S / 10 ^ 9 := by
    intro i
    have h1 : SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i) ≤ (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i) :=
      le_mul_of_one_le_left (hDz i) (by linarith [(algebraMapInProof_149 i).1])
    have h2 : (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i) ≤ ∑ j, (padicIntDistinct (artinLSeriesFilter_2 j) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 j) :=
      Finset.single_le_sum (f := fun j => (padicIntDistinct (artinLSeriesFilter_2 j) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 j))
        (fun j _ => mul_nonneg (by linarith [(algebraMapInProof_149 j).1]) (hDz j)) (Finset.mem_univ i)
    linarith
  let y : Fin 3 → FamImpl w Γ := fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (z (artinLSeriesFilter_2 i))
  have hyR : ∀ i, RationalPointInProof (y i) (4 * subringInProof_27 + δ) ((padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i) + S₁ ^ 6 * Real.log S)
      (4 * aevalMembership + δ) := by
    intro i
    have h := FamilyOperations.rationalPointSmul hr (padicIntDistinct (artinLSeriesFilter_2 i)) (by linarith [(algebraMapInProof_149 i).2]) hSubringEqBy_16 (hPowEqBy_704 i) (hzr i)
    have hR' : (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * subringInProof_27 ≤ 4 * subringInProof_27 := mul_le_mul_of_nonneg_right (algebraMapInProof_149 i).2 toExtInProof_20
    have ho' : (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * aevalMembership ≤ 4 * aevalMembership := mul_le_mul_of_nonneg_right (algebraMapInProof_149 i).2 hAevalMembershipLeOne
    exact FamilyOperations.rationalPoint h (by linarith) le_rfl (by linarith)
  have hMulEqMulLeMulOfNonnegLeft_23 : (ϖ : ℝ) * δ ≤ ϖ * 1 := mul_le_mul_of_nonneg_left hδ1 hValueNeZero_16.le
  have hConstL : (ϖ : ℝ) * ((4 * subringInProof_27 + δ) + (4 * aevalMembership + δ)) + 4 ≤ unpairPair := by linarith
  have matroidInProof_2 : 4 * subringInProof_27 + δ ≤ unpairPair / ϖ := by
    rw [le_div_iff₀ hValueNeZero_16]
    have : (4 * subringInProof_27 + δ) * ϖ ≤ (4 * subringInProof_27 + 4 * aevalMembership + 2) * ϖ :=
      mul_le_mul_of_nonneg_right (by linarith) hValueNeZero_16.le
    linarith
  rcases em (∃ X₀ : MixedSampleSpace → Γ, IsUniformLocal X₀) with ⟨X₀, hValuationIdentity_3⟩ | hno
  swap
  · refine ⟨fun X hX => absurd ⟨X, hX⟩ hno, ?_⟩
    have h0 : submoduleInProof_46 (famInProof_3 ϖ unpairPair z) = 0 := by simp [FamilyOperations.submoduleInProof_46, hno]
    rw [h0]
    positivity
  obtain ⟨mvPolynomialInProof_7, hz, hfin, hMvPolynomialHdist, hdist, hPolynomialMembership⟩ := IsCoprimeIffGcdEqOneSqrtOneTheory.supportMonomialLeDist_5 (k := 3) (by norm_num) injectiveInProof_2 hϖ
    (R₀ := unpairPair) (z := y) (fun i => (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i) + S₁ ^ 6 * Real.log S) hyR hConstL X₀ hValuationIdentity_3
  have hc := hPolynomialMembership (1, 0) gcdCondition_2
  simp only [Nat.cast_ofNat] at hc
  have hsmImpl : ∀ v, radius ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ 4 * ϖ * ν := by
    intro v
    have h2 : radius ((ϖ : ℝ≥0) • (y v).Y X₀) = ϖ * (padicIntDistinct (artinLSeriesFilter_2 v) * radius ((z (artinLSeriesFilter_2 v)).Y X₀)) := by
      show radius (ϖ • (padicIntDistinct (artinLSeriesFilter_2 v) • (z (artinLSeriesFilter_2 v)).Y X₀)) = _
      rw [valuationIdentity_3, valuationIdentity_3]
    have h3 : radius ((z (artinLSeriesFilter_2 v)).Y X₀) ≤ ν := by rw [← FamilyOperations.submoduleIdentity_5 _ X₀ hValuationIdentity_3]; exact hznImpl v
    have h5 : (padicIntDistinct (artinLSeriesFilter_2 v) : ℝ) * radius ((z (artinLSeriesFilter_2 v)).Y X₀) ≤ 4 * ν :=
      calc (padicIntDistinct (artinLSeriesFilter_2 v) : ℝ) * radius ((z (artinLSeriesFilter_2 v)).Y X₀) ≤ 4 * radius ((z (artinLSeriesFilter_2 v)).Y X₀) :=
            mul_le_mul_of_nonneg_right (algebraMapInProof_149 v).2 (valueNonneg _)
        _ ≤ 4 * ν := by linarith
    rw [h2]
    calc (ϖ : ℝ) * (padicIntDistinct (artinLSeriesFilter_2 v) * radius ((z (artinLSeriesFilter_2 v)).Y X₀)) ≤ ϖ * (4 * ν) :=
          mul_le_mul_of_nonneg_left h5 hValueNeZero_16.le
      _ = 4 * ϖ * ν := by ring
  have hMulEqMulNonneg_42 : 0 ≤ (ϖ : ℝ) * ν := mul_nonneg hValueNeZero_16.le hν
  have hAevalMembershipEqMulNonneg : 0 ≤ (ϖ : ℝ) * aevalMembership := mul_nonneg hValueNeZero_16.le hAevalMembershipLeOne
  have hMvPolynomialEqBy_19 : ∀ v, radius (mvPolynomialInProof_7 v) ≤ 5 * ϖ * (ν + aevalMembership + 1) := by
    intro v
    have h1 := ResidueGeometry.InjInjectivePadicValNatData.distBound_65 (mvPolynomialInProof_7 v) ((ϖ : ℝ≥0) • (y v).Y X₀)
    have h4 := hdist v
    have h6Impl := hsmImpl v
    linarith
  have sqrtInProof_23 : 1 ≤ unpairPair := by exact_mod_cast (show (1 : ℝ) ≤ unpairPair by linarith)
  have hF := hC₀ w mvPolynomialInProof_7 unpairPair hz hfin sqrtInProof_23
  have hSLeMul_2 : ∑ v, w.d.D (mvPolynomialInProof_7 v) ≤ ϖ * ∑ i, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 i) +
      3 * ϖ * (S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (mvPolynomialInProof_7 v) ≤ ∑ v, (ϖ : ℝ) * ((padicIntDistinct (artinLSeriesFilter_2 v) : ℝ) * SizedSubringUnivDescPochhammerClass (artinLSeriesFilter_2 v) + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => hMvPolynomialHdist v
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp
          ring
  have hSumBoundLePow : ∑ v, radius (mvPolynomialInProof_7 v) ^ 2 ≤ 75 * ϖ ^ 2 * (ν + aevalMembership + 1) ^ 2 := by
    calc ∑ v, radius (mvPolynomialInProof_7 v) ^ 2 ≤ ∑ _v : Fin 3, (5 * ϖ * (ν + aevalMembership + 1)) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (valueNonneg _) (hMvPolynomialEqBy_19 v) 2
      _ = _ := by simp; ring
  have hMvPolynomialEqSumNonneg : 0 ≤ ∑ v, radius (mvPolynomialInProof_7 v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have injectiveAlgebraMap_25 : (unpairPair : ℝ) * Real.log (6 * unpairPair) = (unpairPair * Real.log (6 * unpairPair) / ϖ) * ϖ := by
    field_simp
  have hHsone := hLeAdd hOneStrictBound_5 integerInProof_27 hMvPolynomialEqSumNonneg injectiveAlgebraMap_25 hSLeMul_2 hSumBoundLePow hF
  obtain ⟨hA1, hA2, hA3, frameInProof_4⟩ := aevalMembershipBound (aevalMembership_48 := unpairPair / ϖ) hOneStrictBound_5 hAevalMembershipLeOne hValueNonneg hRangeEqSumNonneg hPowBound_77 integerInProof_27 hM0Impl hHsone
  have h5 : 5 / (ϖ : ℝ) ≤ 5 := by
    rw [div_le_iff₀ hValueNeZero_16]
    linarith
  have hcR : (unpairPair : ℝ) / ϖ + (4 * aevalMembership + δ) + 5 / ϖ ≤ S₁ := by linarith
  have h3 := FamilyOperations.rationalPointSmul hr 3 (by norm_num; linarith) hcR (by linarith) hc
  refine ⟨FamilyOperations.rationalPoint h3 hA1 hA2 hA3, ?_⟩
  rw [FamilyOperations.submoduleIdentity_5 _ X₀ hValuationIdentity_3]
  exact le_trans (famLeAdd ϖ hϖ unpairPair y X₀ hValuationIdentity_3 _ hyR matroidInProof_2 hsmImpl) (aevalMembershipBound_2 hOneStrictBound_5 hν hAevalMembershipLeOne hδ1)

end ArtinLSeries.RampProfiles.HsoneDivLtDivOfPosRightTheory
