module

public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.RationalPointApproximation.L2FiltrationBounds.ExistsSupportMonomialZIdentity
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.JointRankMeasure
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.DivLtDivOfPosRightDTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem stepIdentityStepBoundGe {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R A : ℕ} (hA : R ≤ A)
    (hu : StepCondition u (R / t)) : (t • u).truncate (A : ℝ≥0) = t • u := by
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  have hRA : (R : ℝ) ≤ A := by exact_mod_cast hA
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

theorem distLeOne {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : StepCondition u (R / t)) (hud : dist u y ≤ o) :
    dist (BinaryForms.roundedTruncation R (t • y)) (t • y) ≤ 2 * (t * o) + 1 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have eRImpl : dist ((t • y).truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R (t • y)) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • y).truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).truncate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [stepIdentityStepBoundGe ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h4 := dist_triangle4 (BinaryForms.roundedTruncation R (t • y)) ((t • y).truncate (R : ℝ≥0)) (t • u) (t • y)
  linarith [dist_comm (BinaryForms.roundedTruncation R (t • y)) ((t • y).truncate (R : ℝ≥0)), dist_comm (t • u) (t • y)]

theorem unfoldAddIdentityEq_2 {x y : w.A.M.F} (hy : y.firstMoment = 0) : (x ⊞₂ y).shiftByNegFirstMoment = x.shiftByNegFirstMoment ⊞₂ y := by
  unfold L2Filtration.shiftByNegFirstMoment
  rw [L2Filtration.natAbsIdentity_2, L2Filtration.addIdentity, hy, add_zero]

end ArtinLSeries.DivLtDivOfPosRightDTheory

namespace ArtinLSeries.ShiftedCoefficientFamilies

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.DivLtDivOfPosRightDTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem subInProof_123 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R₀ : ℕ} (ρ : Fin k → ℕ) (z : Fin k → FamImpl w Γ) {o : ℝ}
    (hz : ∀ v, CoeffCondition_3 (z v) (R / t) o) (iooCarrier_4 : ∀ v, CoeffCondition_3 (distDistBound (ρ v : ℝ≥0) id (z v)) (R / t) o)
    (hF : CoeffCondition_3 (FamImpl.filterLocal (w := w) (Γ := Γ) 1) (R₀ / t) o) :
    CondSuccCondition (aevalEqAlgebraMap hν pt t R fun v => distDistBound (ρ v : ℝ≥0) id (z v))
      (distDistBound (((∑ v, ρ v : ℕ) : ℝ≥0) / k) id (aevalEqAlgebraMap hν pt t R z))
      (10 * (1 + ∑ v, (ρ v : ℝ)) * o + 100 * (1 + ∑ v, (ρ v : ℝ)) / t) := by
  classical
  intro X hX
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have zeroLeCardDistinct : (0 : ℝ) < k * t := mul_pos hk0Impl ht0Impl
  set F : w.A.M.F := entropyFiltration w.A.toGaussianGeometry X with hArgIdentity
  set S : ℝ := ∑ v, (ρ v : ℝ) with hSdef
  set submoduleInProof_106 : ℝ≥0 := ((∑ v, ρ v : ℕ) : ℝ≥0) with submoduleInProof_714
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hSn : (submoduleInProof_106 : ℝ) = S := by rw [submoduleInProof_714, hSdef]; push_cast; rfl
  have hρ : ∀ v, ((ρ v : ℝ≥0) : ℝ) = (ρ v : ℝ) := fun v => NNReal.coe_natCast _
  choose u hu hud using fun v => hz v X hX
  choose u' hu' hHuQuantitative using fun v => iooCarrier_4 v X hX
  obtain ⟨u₀, minimalPeriodInProof, hDInProof_5⟩ := hF X hX
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have hInlIdentity_8 : (FamImpl.filterLocal (w := w) (Γ := Γ) 1).Y X = F := by
    rw [show (FamImpl.filterLocal (w := w) (Γ := Γ) 1).Y X = (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X from rfl, one_smul]
  have hDInProof_3 : ∀ v, (distDistBound (ρ v : ℝ≥0) id (z v)).Y X = (z v).Y X ⊞₂ (ρ v : ℝ≥0) • F := fun v => rfl
  have isHomogeneousGt : F.firstMoment = 0 := by
    have h := FamImpl.valueEqZero_61 (w := w) (Γ := Γ) 1 X hX
    rwa [one_smul] at h
  have e3Impl : dist (BinaryForms.roundedTruncation R₀ (t • F)) (t • F) ≤ 2 * (t * o) + 1 := by
    have h := distLeOne ht minimalPeriodInProof hDInProof_5
    rwa [hInlIdentity_8] at h
  obtain ⟨c, hcz, hTotalDegreeLePow⟩ := ArtinLSeries.InvInvInvNeZeroTheory.existsSupportMonomialZIdentity (w := w) X hX ht R₀
  obtain ⟨D, hD⟩ : ∃ D, D = supportMonomialData_2 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D'', hD''⟩ : ∃ D, D = supportMonomialData_2 hν t R (fun v => distDistBound (ρ v : ℝ≥0) id (z v)) X := ⟨_, rfl⟩
  have hzDImpl : ∀ v, D.z v = BinaryForms.roundedTruncation R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have hDEqSupportMonomial : ∀ v, D''.z v = BinaryForms.roundedTruncation R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) := fun v => by
    rw [hD'']; rfl
  have hAlgebraicIndependentEqBy : D''.g = D.g := by rw [hD, hD'']; rfl
  have hint : ∀ v, BinaryForms.IsIntegerStepWithin (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) (D.R v + ρ v * c.R) := by
    intro v
    have h1 := (supportMonomialIff).2 (D.int v)
    have h2 := (supportMonomialIff).2 (c.int.smul (ρ v))
    have h3 := StepLogCondition.box one_pos h1 h2
    rw [← Nat.cast_add] at h3
    exact (supportMonomialIff).1 h3
  let D' : BinaryForms.Data w.A.M k :=
    { D with z := fun v => D.z v ⊞₂ (ρ v : ℝ≥0) • c.z, R := fun v => D.R v + ρ v * c.R, int := hint }
  have edgeInProof_6 : ∀ v, L2Filtration.PairingsCancelOnSteps c.z c.z' (D.z v) := fun v => by
    rw [hzDImpl]; exact hTotalDegreeLePow _ ((z v).fix X hX) R
  have hlab : ∀ v, dist (D''.z v) (D'.z v) ≤ (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by
    intro v
    have e1 := distLeOne ht (hu' v) (hHuQuantitative v)
    have e2 := distLeOne ht (hu v) (hud v)
    rw [hDInProof_3 v] at e1
    have hs : t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F) = t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F) := by
      rw [ArithmeticProofFramework.RadialMetricAction.boxIdentity, smul_smul, smul_smul, mul_comm]
    have e4 : dist (t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F)) (D'.z v) ≤
        (2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1) := by
      show dist _ (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) ≤ _
      rw [hzDImpl, hcz]
      refine (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans (add_le_add ?_ ?_)
      · rw [dist_comm]; exact e2
      · rw [ArithmeticProofFramework.RadialMetricAction.distIdentity, dist_comm, hρ]
        exact mul_le_mul_of_nonneg_left e3Impl (Nat.cast_nonneg _)
    rw [hDEqSupportMonomial]
    calc _ ≤ dist (BinaryForms.roundedTruncation R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F))) (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) +
          dist (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) (D'.z v) := dist_triangle _ _ _
      _ ≤ (2 * (t * o) + 1) + ((2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1)) :=
          add_le_add e1 (by rw [hs]; exact e4)
      _ = (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by ring
  have hsum : ∑ v, dist (D''.z v) (D'.z v) ≤ (2 * k + S) * (2 * (t * o) + 1) := by
    calc _ ≤ ∑ v, (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := Finset.sum_le_sum fun v _ => hlab v
      _ = (2 * k + S) * (2 * (t * o) + 1) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  obtain ⟨hgcd, -⟩ := hptImpl
  have hq0Impl : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hgcd
    norm_num at hgcd
  have hd1Impl := BinaryForms.distBound_11 D'' D' hAlgebraicIndependentEqBy _ hq0Impl
  have prodMulDistribHprod := BinaryForms.sumIdentity_84 c D D' rfl edgeInProof_6 ρ (fun v => rfl) _ hq0Impl
  have hA : dist (D''.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) (D.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ submoduleInProof_106 • (t • F)) ≤
      (2 * k + 2 * S) * (2 * (t * o) + 1) := by
    have e2 : dist (D'.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) (D.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ submoduleInProof_106 • (t • F)) ≤
        S * (2 * (t * o) + 1) := by
      rw [prodMulDistribHprod]
      refine (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans ?_
      rw [dist_self, zero_add, ArithmeticProofFramework.RadialMetricAction.distIdentity, hcz, hSn]
      exact mul_le_mul_of_nonneg_left e3Impl hS
    have e5 := dist_triangle (D''.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
      (D.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ submoduleInProof_106 • (t • F))
    nlinarith [hd1Impl.trans hsum]
  have spanUniv_33 : (submoduleInProof_106 • (t • F)).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, L2Filtration.mulIdentity_2, isHomogeneousGt, mul_zero, mul_zero]
  have hscImpl : (submoduleInProof_106 / k) • F = ((k : ℝ≥0) * t)⁻¹ • (submoduleInProof_106 • (t • F)) := by
    rw [smul_smul, smul_smul]
    congr 1
    have subIff_4 : (t : ℝ≥0) ≠ 0 := ht.ne'
    have hknImpl : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have hL : (aevalEqAlgebraMap hν pt t R fun v => distDistBound (ρ v : ℝ≥0) id (z v)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D''.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment := by rw [hD'']; rfl
  have hR : (distDistBound (submoduleInProof_106 / k) id (aevalEqAlgebraMap hν pt t R z)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment ⊞₂ (submoduleInProof_106 / k) • F := by rw [hD]; rfl
  rw [hL, hR, hscImpl, ← ArithmeticProofFramework.RadialMetricAction.boxIdentity, ← unfoldAddIdentityEq_2 spanUniv_33, ArithmeticProofFramework.RadialMetricAction.distIdentity]
  have hξ : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [hξ]
  have key : ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) ≤
      10 * (1 + S) * o + 100 * (1 + S) / t := by
    rw [inv_mul_le_iff₀ zeroLeCardDistinct]
    have hx : (k : ℝ) * t * (10 * (1 + S) * o + 100 * (1 + S) / t) =
        10 * k * t * (1 + S) * o + 100 * k * (1 + S) := by field_simp
    rw [hx]
    have q1Impl : 0 ≤ (t : ℝ) * o := mul_nonneg ht0Impl.le ho
    have q2Impl : 0 ≤ S * ((t : ℝ) * o) := mul_nonneg hS q1Impl
    nlinarith [mul_nonneg (sub_nonneg.2 hk1Impl) q2Impl, mul_nonneg (sub_nonneg.2 hk1Impl) q1Impl,
      mul_nonneg (sub_nonneg.2 hk1Impl) hS, mul_nonneg hk0Impl.le q1Impl]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) :=
        mul_le_mul_of_nonneg_left ((L2Filtration.distBound_2 hm _ _).trans hA) (inv_nonneg.2 zeroLeCardDistinct.le)
    _ ≤ _ := key

end ArtinLSeries.ShiftedCoefficientFamilies
