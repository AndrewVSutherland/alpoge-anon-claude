module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
import P.RationalPointApproximation.FamilyOperations.CastFin
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtOneDistLeMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open FamilyOperations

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

theorem distLeAdd_67 {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (hCardLeR : R ≤ R') {o : ℝ}
    (hu : StepCondition u (R / t)) (hud : dist u y ≤ o) :
    dist (BinaryForms.roundedTruncation R (t • y)) (BinaryForms.roundedTruncation R' (t • y)) ≤ 2 * (t * o) + 2 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have eRImpl : dist ((t • y).truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R (t • y)) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • y).truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hDistEqBy_16 : dist ((t • y).truncate (R' : ℝ≥0)) (BinaryForms.roundedTruncation R' (t • y)) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • y).truncate (R' : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).truncate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [stepIdentityStepBoundGe ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • y).truncate (R' : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (L2Filtration.lipschitzWithGtLam (R' : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [stepIdentityStepBoundGe ht hCardLeR hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have cc : dist ((t • y).truncate (R : ℝ≥0)) ((t • y).truncate (R' : ℝ≥0)) ≤ 2 * (t * o) := by
    have := dist_triangle ((t • y).truncate (R : ℝ≥0)) (t • u) ((t • y).truncate (R' : ℝ≥0))
    rw [dist_comm (t • u)] at this
    linarith
  have h4 := dist_triangle4 (BinaryForms.roundedTruncation R (t • y)) ((t • y).truncate (R : ℝ≥0)) ((t • y).truncate (R' : ℝ≥0))
    (BinaryForms.roundedTruncation R' (t • y))
  linarith [dist_comm (BinaryForms.roundedTruncation R (t • y)) ((t • y).truncate (R : ℝ≥0))]

theorem subMulPos {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (hCardLeR : R ≤ R')
    (z : Fin k → FamImpl w Γ) {o : ℝ} (hz : ∀ v, CoeffCondition_3 (z v) (R / t) o) :
    CondSuccCondition (aevalEqAlgebraMap hν pt t R z) (aevalEqAlgebraMap hν pt t R' z) (4 * o + 4 / t) := by
  classical
  intro X hX
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have zeroLeCardDistinct : (0 : ℝ) < k * t := mul_pos hk0Impl ht0Impl
  have hu0 : ∀ v, ∃ u : w.A.M.F, StepCondition u (R / t) ∧ dist u ((z v).Y X) ≤ o := fun v => hz v X hX
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have hlab : ∀ v, dist (BinaryForms.roundedTruncation R (t • (z v).Y X)) (BinaryForms.roundedTruncation R' (t • (z v).Y X)) ≤
      2 * (t * o) + 2 := fun v => distLeAdd_67 ht hCardLeR (hu v) (hud v)
  obtain ⟨hg, -⟩ := hptImpl
  have hq0Impl : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = supportMonomialData_2 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = supportMonomialData_2 hν t R' z X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have hzDImpl : ∀ v, D.z v = BinaryForms.roundedTruncation R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have hSupportMonomialIdentity_4 : ∀ v, D'.z v = BinaryForms.roundedTruncation R' (t • (z v).Y X) := fun v => by rw [hD']; rfl
  have hd1Impl := BinaryForms.distBound_11 D D' hgg _ hq0Impl
  have hd2Impl : ∑ v, dist (D.z v) (D'.z v) ≤ k * (2 * (t * o) + 2) := by
    calc _ ≤ ∑ _v : Fin k, (2 * ((t : ℝ) * o) + 2) :=
          Finset.sum_le_sum fun v _ => by rw [hzDImpl, hSupportMonomialIdentity_4]; exact hlab v
      _ = k * (2 * (t * o) + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD3EqAdd := L2Filtration.distBound_2 hm (D.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (Rx : ℕ) (rangeNatDegree_2 : BinaryForms.Data w.A.M k), rangeNatDegree_2 = supportMonomialData_2 hν t Rx z X →
      (aevalEqAlgebraMap hν pt t Rx z).Y X = ((k : ℝ≥0) * t)⁻¹ • (rangeNatDegree_2.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment := by
    intro Rx rangeNatDegree_2 h
    rw [h]
    rfl
  rw [hY R D hD, hY R' D' hD', ArithmeticProofFramework.RadialMetricAction.distIdentity]
  have hNNRealIdentity_5 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) = 2 * o + 2 / t := by
    field_simp
  have h6Impl : (2 : ℝ) / t ≤ 4 / t := div_le_div_of_nonneg_right (by norm_num) ht0Impl.le
  rw [hNNRealIdentity_5]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) :=
        mul_le_mul_of_nonneg_left (hD3EqAdd.trans (hd1Impl.trans hd2Impl)) (inv_nonneg.mpr zeroLeCardDistinct.le)
    _ ≤ 4 * o + 4 / t := by rw [h5]; linarith

end ArtinLSeries.SqrtOneDistLeMulTheory
