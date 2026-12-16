module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
import P.RationalPointApproximation.FamilyOperations.PointsHy
import P.RationalPointApproximation.FamilyOperations.CastFin
import P.RationalPointApproximation.RationalPointSteps.SupportMonomialLeDist2
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.GaussianGeometryEstimates.PrimeResidueTransfer.BoxCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixBound
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FullImpl.DivLtDivOfPosRightBotUniqueTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem quantitativeInProof_20 {L : Type} [CompleteRankLattice L] {x : L2Filtration L} {R : ℝ} (h : StepCondition x R) : x.LowStepFtopData R :=
  ⟨fun _ ha => top_unique (h.1 ▸ x.anti ha), h.2⟩

private theorem stepCondition_24 {L : Type} [CompleteRankLattice L] {x : L2Filtration L} {R : ℝ} (h : x.LowStepFtopData R) : StepCondition x R :=
  ⟨h.low _ le_rfl, h.high⟩

private theorem topLeIffAnti {z : w.A.M.F} {R R' : ℕ} (h : BinaryForms.IsIntegerStepWithin z R) (hR : R ≤ R') :
    BinaryForms.IsIntegerStepWithin z R' := by
  have hR' : (R : ℝ) ≤ R' := by exact_mod_cast hR
  refine ⟨h.1, top_unique (h.2.1 ▸ z.anti (by linarith)), bot_unique (h.2.2 ▸ z.anti (by linarith))⟩

private theorem topUniqueAnti {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : StepCondition u (R / t)) : (t • u).LowStepFtopData (R : ℝ≥0) := by
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  have hc : (t • u).truncate (R : ℝ≥0) = t • u := by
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
  have := L2Filtration.lowIteEqLeft (t • u) (R : ℝ≥0)
  rwa [hc] at this


private theorem univSupLeNatAbs_2 (a : ℤ) : maxEntryNatAbs (matrixInProof_13 a) ≤ 1 + a.natAbs := by
  unfold maxEntryNatAbs
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_13]

private theorem dataLeLog {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt)
    (y : Fin k → w.A.M.F) (N : ℕ) (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) N) (hf : ∀ v, w.A.IsFiniteStepGenerated (y v)) :
    w.A.IsFiniteStepGenerated ((dataInProof hν y N hy).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) ∧
    w.d.D ((dataInProof hν y N hy).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
      ((k : ℝ) * N) ^ 2 * ht pt + 2000 * ((k : ℝ) * N) ^ 2 *
        Real.log (2 * (Finset.univ.sup fun v => maxEntryNatAbs (matrixInProof_13 (ν v)) : ℕ) * ((k : ℝ) * N)) := by
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 hptImpl.1
  have hMatrixDistinct_7 : ∀ v, matrixInProof_13 (ν v) 0 0 * pt.1 + matrixInProof_13 (ν v) 0 1 * pt.2 ≠ 0 := fun v => by
    have := hptImpl.2 v
    simp only [matrixInProof_13, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    intro h
    apply this
    linarith
  let E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData w.A k := ZeroFreeHalfPlane.castFin (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v))
    (pairwiseNeOnePoint hν) y N hy hf (Finset.univ.sup fun v => maxEntryNatAbs (matrixInProof_13 (ν v)))
    (fun v => Finset.le_sup (f := fun v => maxEntryNatAbs (matrixInProof_13 (ν v))) (Finset.mem_univ v))
  have hoff : E.subalgebraMvPolynomial (atTopElim pt) := ZeroFreeHalfPlane.zeroNeOneMatrix (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) hp hMatrixDistinct_7 y N hy
  have hE : dataInProof hν y N hy = E.toData := rfl
  have hCardLeR : (E.sumR : ℝ) = k * N :=
    ZeroFreeHalfPlane.mulIdentity_74 (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) y N hy
  have key := w.bGt.clsInProof E pt hp hoff
  have hq : ((pt.1 : ℚ), (pt.2 : ℚ)) = atTopElim pt := rfl
  rw [hE, hq, BinaryForms.Data.stepIdentityUnusedVariablesEq E.toData hoff]
  refine ⟨ArithmeticGaussianGeometry.imageSubset E.toData hf (atTopElim pt), ?_⟩
  rw [hCardLeR] at key
  exact key

private theorem dLeLam {z r u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {G D e o : ℝ}
    (hr : IsRat w.d r G D) (hDistLeE : dist r z ≤ e) (hu : StepCondition u (R / t)) (hDistLeO : dist u z ≤ o) :
    ∃ y, w.A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y (2 * R + 1) ∧ w.d.D y ≤ t * D ∧
      dist (BinaryForms.roundedTruncation R (t • z)) y ≤ 3 + 3 * (t * e) + 2 * (t * o) := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hs := ZeroFreeHalfPlane.IsRat.isRatInProof hr t
  have hc := IsRat.inlConditionLeDist w.bGt hs (R : ℝ≥0)
  set c := (t • r).truncate (R : ℝ≥0) with hCEqAdd
  set m := |c.firstMoment| with hMEqAdd
  have hcR : StepCondition c R := by simpa using stepCondition_24 (L2Filtration.lowIteEqLeft (t • r) (R : ℝ≥0))
  have hMultiplicityEqBy : m ≤ R := (StepCondition.filterLeB hcR hm).2
  have hW : c.shiftByNegFirstMoment.LowStepFtopData ((R : ℝ≥0) + m) := quantitativeInProof_20 hc.range
  obtain ⟨y, hfy, hLogBound_51, hDy, hdy⟩ := ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition.supportMonomialLeDist w.d hc.fin hW 1
  rw [one_smul] at hdy
  have hce : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ + 1 ≤ 2 * R + 1 := by
    have : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ ≤ 2 * R := by
      apply Nat.ceil_le.2
      push_cast
      linarith
    omega
  have hzr : dist (t • z) (t • r) ≤ t * e := by
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left hDistLeE t.2
  have hzu : dist (t • z) (t • u) ≤ t * o := by
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left hDistLeO t.2
  have a1 : dist (BinaryForms.roundedTruncation R (t • z)) ((t • z).truncate (R : ℝ≥0)) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • z).truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    rw [dist_comm]
    exact h1
  have a2 : dist ((t • z).truncate (R : ℝ≥0)) c ≤ t * e := by
    have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul (t • z) (t • r)
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hzr
  have htrImpl : (t • r).firstMoment = 0 := hs.mean
  have a3 : dist c c.shiftByNegFirstMoment ≤ 2 * (t * e + t * o) := by
    rw [ArithmeticProofFramework.Ultralimits.TransIsBigOCeilLtAddOneTheory.distIdentity_7 hm]
    have h1 := L2Filtration.subLeDist_2 hm c (t • r)
    rw [htrImpl, sub_zero] at h1
    have h2 := L2Filtration.distBound_53 (x := t • r) (topUniqueAnti ht hu)
    have h3 : dist (t • r) (t • u) ≤ t * e + t * o := by
      calc dist (t • r) (t • u) ≤ dist (t • r) (t • z) + dist (t • z) (t • u) := dist_triangle _ _ _
        _ ≤ t * e + t * o := by rw [dist_comm (t • r)]; linarith
    rw [dist_comm] at h1
    linarith
  have a4Impl : dist c.shiftByNegFirstMoment y ≤ 2 := by rw [dist_comm]; exact hdy
  refine ⟨y, hfy, topLeIffAnti hLogBound_51 hce, ?_, ?_⟩
  · calc w.d.D y ≤ (1 : ℝ≥0) * w.d.D c.shiftByNegFirstMoment := hDy
      _ ≤ t * D := by simpa using hc.ht
  · have := dist_triangle4 (BinaryForms.roundedTruncation R (t • z)) ((t • z).truncate (R : ℝ≥0)) c y
    have := dist_triangle c c.shiftByNegFirstMoment y
    linarith

private theorem hLeAdd {k t G a N Hn h S D : ℝ} (hk1Impl : 1 ≤ k) (hka : k ≤ a) (haG : a ≤ G)
    (hG : 216010 ≤ G) (ht1Impl : 1 ≤ t) (inlInr : 0 ≤ N) (hN : N ≤ 3 * G ^ 4) (hHnNonneg : 0 ≤ Hn) (hHn : Hn ≤ 2 * G)
    (listHeightLog : 0 ≤ h) (hh : h ≤ a) (hS : S ≤ k * t * G ^ 20)
    (hD : D ≤ S + (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N))) :
    3 * ((k * t)⁻¹ * D) ≤ G ^ 30 := by
  have hG1Impl : 1 ≤ G := by linarith
  have hG0Impl : 0 ≤ G := by linarith
  have hk0Impl : 0 ≤ k := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe_4 : 1 ≤ k * t := by nlinarith
  have hLamEqLtOfLtOfLe : 0 < k * t := by linarith
  have hKMembership_2 : k ≤ G := hka.trans haG
  have hFInProof_3 : h ≤ G := hh.trans haG
  have hMulEqMulNonneg_31 : 0 ≤ k * N := mul_nonneg hk0Impl inlInr
  have hkN : k * N ≤ 3 * G ^ 5 := by
    calc k * N ≤ G * (3 * G ^ 4) := mul_le_mul hKMembership_2 hN inlInr hG0Impl
      _ = 3 * G ^ 5 := by ring
  have hPowEqBy_199 : (k * N) ^ 2 ≤ 9 * G ^ 10 := by
    calc (k * N) ^ 2 ≤ (3 * G ^ 5) ^ 2 := pow_le_pow_left₀ hMulEqMulNonneg_31 hkN 2
      _ = 9 * G ^ 10 := by ring
  have hP1 : (k * N) ^ 2 * h ≤ 9 * G ^ 11 := by
    calc (k * N) ^ 2 * h ≤ (9 * G ^ 10) * G := mul_le_mul hPowEqBy_199 hFInProof_3 listHeightLog (by positivity)
      _ = 9 * G ^ 11 := by ring
  have hP2 : 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 216000 * G ^ 16 := by
    have e1 : 2 * Hn * (k * N) ≤ 2 * (2 * G) * (3 * G ^ 5) :=
      mul_le_mul (by linarith) hkN hMulEqMulNonneg_31 (by positivity)
    calc 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 2000 * (9 * G ^ 10) * (2 * (2 * G) * (3 * G ^ 5)) := by
          gcongr
      _ = 216000 * G ^ 16 := by ring
  have hPowEqPowLePowRight_54 : G ^ 11 ≤ G ^ 16 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hPowEqLeSelfPow_18 : 216009 * G ^ 16 ≤ G ^ 20 := by
    have : G ^ 20 = G ^ 4 * G ^ 16 := by ring
    have h4 : 216009 ≤ G ^ 4 := le_trans (by linarith) (le_self_pow₀ hG1Impl (by norm_num : 4 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hPowEqLeSelfPow_16 : 6 * G ^ 20 ≤ G ^ 30 := by
    have : G ^ 30 = G ^ 10 * G ^ 20 := by ring
    have h10Impl : 6 ≤ G ^ 10 := le_trans (by linarith) (le_self_pow₀ hG1Impl (by norm_num : 10 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right h10Impl (by positivity)
  set P := (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) with hPdef
  have hP0 : 0 ≤ P := by positivity
  have hPle : P ≤ 216009 * G ^ 16 := by linarith
  have hDle : D ≤ k * t * G ^ 20 + P := by linarith
  have coneInProof_46 : (k * t)⁻¹ * P ≤ P := by
    rw [inv_mul_le_iff₀ hLamEqLtOfLtOfLe]
    nlinarith
  have hfin : (k * t)⁻¹ * D ≤ 2 * G ^ 20 := by
    calc (k * t)⁻¹ * D ≤ (k * t)⁻¹ * (k * t * G ^ 20 + P) :=
          mul_le_mul_of_nonneg_left hDle (inv_nonneg.2 hLamEqLtOfLtOfLe.le)
      _ = G ^ 20 + (k * t)⁻¹ * P := by field_simp
      _ ≤ 2 * G ^ 20 := by linarith
  linarith


theorem rationalPointFam_2 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (hkT : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (hptImpl : GcdCondition ν pt) (heightLeFinrank : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (realInProof_49 : (t : ℝ) ≤ sc.G) (R : ℕ) (isOfFinAddOrderInProof_5 : (R : ℝ) ≤ sc.G ^ 4)
    (z : Fin k → FamImpl w Γ) {o : ℝ} (ho : ∀ v, CoeffCondition_3 (z v) (R / t) o)
    (hz : ∀ v, FamilyOperations.RationalPointInProof (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) :
    FamilyOperations.RationalPointInProof (FamImpl.smul 3 (aevalEqAlgebraMap hν pt t R z)) (sc.G ^ 4) (sc.G ^ 30) (3 * (3 * o + 20 / sc.T)) := by
  classical
  intro X hX
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  obtain ⟨coefficientNormInProof_3, -, -⟩ := hscImpl
  have coefficientNormInProof : (216010 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (216010 : ℝ) ≤ 10 ^ 6)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 6 ≤ 5000))) coefficientNormInProof_3
  clear coefficientNormInProof_3
  have hk0Impl : 0 < k := by omega
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk0Impl
  have normAddLe : (0 : ℝ) < (t : ℝ) := by linarith
  have ht0Impl : (0 : ℝ≥0) < t := by exact_mod_cast normAddLe
  choose r hr hDistLeE using fun v => hz v X hX
  choose u hu hDistLeO using fun v => ho v X hX
  have hONonneg_2 : 0 ≤ o := le_trans dist_nonneg (hDistLeO ⟨0, hk0Impl⟩)
  choose y hfy hLogBound_51 hDy hdy using fun v => dLeLam ht0Impl (hr v) (hDistLeE v) (hu v) (hDistLeO v)
  obtain ⟨onePointData, hcomapEq⟩ := dataLeLog hν hptImpl y (2 * R + 1) hLogBound_51 hfy
  have hq0Impl : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    obtain ⟨hg, -⟩ := hptImpl
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D', hD'⟩ : ∃ D', D' = dataInProof hν y (2 * R + 1) hLogBound_51 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = supportMonomialData_2 hν t R z X := ⟨_, rfl⟩
  rw [← hD'] at onePointData hcomapEq
  have cInProof_3 : BinaryForms.IsIntegerStepWithin (D'.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) D'.sumR := BinaryForms.Data.onePointInfty D' hq0Impl
  have hCardLeR : (D'.sumR : ℝ) = k * ((2 * R + 1 : ℕ) : ℝ) := by
    rw [hD']
    exact ZeroFreeHalfPlane.mulIdentity_74 (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) y _ hLogBound_51
  have hF1Impl := IsRat.isMaximalIffAlgebraMap w.bGt onePointData (ZeroFreeHalfPlane.leBotIffLtCeil cInProof_3)
  have hMap_2 := ZeroFreeHalfPlane.IsRat.isRatInProof hF1Impl (((k : ℝ≥0) * t)⁻¹)
  have hmapSpan := ZeroFreeHalfPlane.IsRat.isRatInProof hMap_2 3
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have hcoe : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  have hLamEqLtOfLtOfLe : (0 : ℝ) < k * t := mul_pos hValueEqZero_15 normAddLe
  have hG : (216010 : ℝ) ≤ sc.G := by linarith
  have subgroupInProof_13 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨_, hmapSpan.mono ?_ ?_, ?_⟩
  · rw [hcoe, h3]
    have spanUniv_33 : |(D'.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).firstMoment| ≤ D'.sumR :=
      (StepCondition.filterLeB (ZeroFreeHalfPlane.leBotIffLtCeil cInProof_3) hm).2
    have hR0Impl : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    calc 3 * (((k : ℝ) * t)⁻¹ * ((D'.sumR : ℝ) + |(D'.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).firstMoment|))
        ≤ 3 * (((k : ℝ) * t)⁻¹ * (2 * (k * (2 * R + 1)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hLamEqLtOfLtOfLe.le)
          rw [hCardLeR] at spanUniv_33 ⊢
          push_cast at spanUniv_33 ⊢
          linarith
      _ = 6 * (2 * R + 1) / t := by field_simp; ring
      _ ≤ sc.G ^ 4 := by
          rw [div_le_iff₀ normAddLe]
          have : sc.G ^ 4 * 18 ≤ sc.G ^ 4 * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
  · rw [hcoe, h3]
    set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with ha
    have haTImpl : a ≤ sc.T := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have haG : a ≤ sc.G := by linarith
    have hsup : ((Finset.univ.sup fun v => maxEntryNatAbs (matrixInProof_13 (ν v)) : ℕ) : ℝ) ≤ 2 * sc.G := by
      obtain ⟨v, -, hvImpl⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
        ⟨⟨0, hk0Impl⟩, Finset.mem_univ _⟩ fun v => maxEntryNatAbs (matrixInProof_13 (ν v))
      rw [hvImpl]
      have h1 : ((maxEntryNatAbs (matrixInProof_13 (ν v)) : ℕ) : ℝ) ≤ ((1 + (ν v).natAbs : ℕ) : ℝ) := by
        exact_mod_cast univSupLeNatAbs_2 (ν v)
      have h2 : (((ν v).natAbs : ℕ) : ℝ) = |(ν v : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast at h1
      rw [h2] at h1
      have := heightLeFinrank.1 v
      linarith
    have hDivNonnegIdentity : 0 ≤ ht pt := by unfold ht; exact Real.log_natCast_nonneg _
    have hByIdentity_306 : ht pt ≤ a := by
      unfold ht
      refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
      have h1 : (((pt.1).natAbs : ℕ) : ℝ) = |(pt.1 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h2 : (((pt.2).natAbs : ℕ) : ℝ) = |(pt.2 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [Nat.cast_max, h1, h2]
      exact max_le heightLeFinrank.2.1 heightLeFinrank.2.2
    have hS : ∑ v, w.d.D (y v) ≤ k * t * sc.G ^ 20 := by
      calc ∑ v, w.d.D (y v) ≤ ∑ _v : Fin k, (t : ℝ) * sc.G ^ 20 := Finset.sum_le_sum fun v _ => hDy v
        _ = k * t * sc.G ^ 20 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hN : (((2 * R + 1 : ℕ) : ℕ) : ℝ) ≤ 3 * sc.G ^ 4 := by push_cast; linarith
    have differentiableOnEqExp : Real.log (2 * ((Finset.univ.sup fun v => maxEntryNatAbs (matrixInProof_13 (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) ≤ 2 * ((Finset.univ.sup fun v => maxEntryNatAbs (matrixInProof_13 (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) := Real.log_le_self (by positivity)
    have hD2Impl : w.d.D (D'.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 * ht pt + 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 *
        (2 * ((Finset.univ.sup fun v => maxEntryNatAbs (matrixInProof_13 (ν v)) : ℕ) : ℝ) * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) := by
      refine hcomapEq.trans ?_
      have : 0 ≤ 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      nlinarith
    exact hLeAdd (by exact_mod_cast (by omega : 1 ≤ k)) hkT haG hG (by linarith) (Nat.cast_nonneg _) hN
      (Nat.cast_nonneg _) hsup hDivNonnegIdentity hByIdentity_306 hS hD2Impl
  · have hY : (FamImpl.smul 3 (aevalEqAlgebraMap hν pt t R z)).Y X =
        (3 : ℝ≥0) • (((k : ℝ≥0) * t)⁻¹ • (D.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment) := by
      rw [hD]; rfl
    have hgg : D'.g = D.g := by rw [hD', hD]; rfl
    have hSupportMonomialIdentity_4 : ∀ v, D'.z v = y v := fun v => by rw [hD']; rfl
    have hzDImpl : ∀ v, D.z v = BinaryForms.roundedTruncation R (t • (z v).Y X) := fun v => by rw [hD]; rfl
    have hd1Impl := BinaryForms.distBound_11 D' D hgg _ hq0Impl
    have hd2Impl : ∑ v, dist (D'.z v) (D.z v) ≤ k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
      calc _ ≤ ∑ _v : Fin k, (3 + 3 * ((t : ℝ) * (1 / sc.T)) + 2 * ((t : ℝ) * o)) :=
            Finset.sum_le_sum fun v _ => by rw [hSupportMonomialIdentity_4, hzDImpl, dist_comm]; exact hdy v
        _ = k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hD3EqAdd := L2Filtration.distBound_2 hm (D'.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) (D.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
    rw [hY, ArithmeticProofFramework.RadialMetricAction.distIdentity, ArithmeticProofFramework.RadialMetricAction.distIdentity, hcoe, h3]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3)
    have hT0Impl : (0 : ℝ) < sc.T := by linarith
    have e1 : ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) = 3 / t + 3 / sc.T + 2 * o := by
      field_simp
    have e2 : (3 : ℝ) / t ≤ 3 / sc.T := div_le_div_of_nonneg_left (by norm_num) hT0Impl htT
    have e3Impl : (0 : ℝ) ≤ 1 / sc.T := by positivity
    calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) :=
          mul_le_mul_of_nonneg_left (hD3EqAdd.trans (hd1Impl.trans hd2Impl)) (inv_nonneg.2 hLamEqLtOfLtOfLe.le)
      _ ≤ 3 * o + 20 / sc.T := by
          rw [e1]
          have : (3 : ℝ) / sc.T + 3 / sc.T ≤ 20 / sc.T := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hT0Impl.le
          linarith


end ArtinLSeries.FullImpl.DivLtDivOfPosRightBotUniqueTheory
