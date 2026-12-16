module

public import P.RationalPointApproximation.FamilyOperations.PointsHy
import P.RationalPointApproximation.FamilyOperations.CastFin
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.DetNeZeroOnePoint
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtOneDistLeMulTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace IsGaloisMeasureTheoryTheory

theorem submoduleMatrixSupportMonomial_3 {Γ : Type} {Z : MixedSampleSpace → Γ} {y : w.A.M.F} (h : IsFixedByStabilizer Z y) (A : ℕ) (c : ℝ≥0) :
    IsFixedByStabilizer Z (BinaryForms.roundedTruncation A (c • y)) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e ⊢
  have e2 : w.A.toGaussianGeometry.actFiltration g (c • y) = c • y := by rw [GaussianGeometry.subgroupEquivNatAbsEq, e]
  calc w.A.toGaussianGeometry.actFiltration g (BinaryForms.roundedTruncation A (c • y))
      = BinaryForms.roundedTruncation A (w.A.toGaussianGeometry.actFiltration g (c • y)) := PerfectRingInfiniteTheory_2.appCone _ _ A _
    _ = BinaryForms.roundedTruncation A (c • y) := by rw [e2]

theorem distLeAdd_27 {x p : w.A.M.F} {A : ℕ} (hp : StepCondition p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (BinaryForms.roundedTruncation A x) p ≤ e + 1 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have h1 : dist (x.truncate (A : ℝ≥0)) (BinaryForms.roundedTruncation A x) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos (x.truncate (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hp' : StepCondition p ((A : ℝ≥0) : ℝ) := by simpa using hp
  have hc : p.truncate (A : ℝ≥0) = p := StepCondition.lamIdentity_2 hp'
  have h2 : dist (x.truncate (A : ℝ≥0)) p ≤ dist x p := by
    calc dist (x.truncate (A : ℝ≥0)) p = dist (x.truncate (A : ℝ≥0)) (p.truncate (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x p := by simpa using (L2Filtration.lipschitzWithGtLam (A : ℝ≥0)).dist_le_mul x p
  calc dist (BinaryForms.roundedTruncation A x) p ≤ dist (BinaryForms.roundedTruncation A x) (x.truncate (A : ℝ≥0)) + dist (x.truncate (A : ℝ≥0)) p :=
        dist_triangle _ _ _
    _ ≤ e + 1 := by rw [dist_comm (BinaryForms.roundedTruncation A x)]; linarith

theorem addIdentityNegAddRevEq (x y : w.A.M.F) : (x ⊞₂ y).shiftByNegFirstMoment = x.shiftByNegFirstMoment ⊞₂ y.shiftByNegFirstMoment := by
  show (x ⊞₂ y).shift (-(x ⊞₂ y).firstMoment) = x.shift (-x.firstMoment) ⊞₂ y.shift (-y.firstMoment)
  rw [L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq x (y.shift _), L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq y x,
    L2Filtration.natAbsIdentity, L2Filtration.addIdentity]
  congr 1
  ring

end IsGaloisMeasureTheoryTheory

theorem distLeAdd_38 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t)
    {R R' : ℕ} {ξ : Fin k → FamImpl w Γ} {y : Fin k → FamImpl w Δ} {o : ℝ} (hξ : ∀ v, CoeffCondition_3 (ξ v) (R / t) o)
    (hy : ∀ v, CoeffCondition_3 (y v) (R' / t) o) {B : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (hBX : IsUniformLocal (pairVariables B X)) :
    dist ((aevalEqAlgebraMap hν pt t R ξ).Y B ⊞₂ (aevalEqAlgebraMap hν pt t R' y).Y X)
      ((aevalEqAlgebraMap hν pt t (R + R') fun v =>
        add (comapSubmodule Prod.fst toFunInvFunMap_2 (ξ v)) (comapSubmodule Prod.snd toFunInvFunMap (y v))).Y (pairVariables B X)) ≤
      4 * o + 44 / t := by
  classical
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  have hSubtypeDistinct_3 : (t : ℝ) ≠ 0 := ht0Impl.ne'
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have hMatrixIdentity_3 : (k : ℝ) ≠ 0 := hk0Impl.ne'
  have zeroLeCardDistinct : (0 : ℝ) < k * t := mul_pos hk0Impl ht0Impl
  have hB : IsUniformLocal B := IsUniformLocal.comp hBX (toFunInvFunMap_2 (Γ := Γ) (Φ := Δ))
  have hX : IsUniformLocal X := IsUniformLocal.comp hBX (toFunInvFunMap (Φ := Γ) (Γ := Δ))
  choose u hu hud using fun v => hξ v B hB
  choose u' hu' hHuQuantitative using fun v => hy v X hX
  have e1 : ∀ A : ℕ, (t : ℝ) * ((A : ℝ) / t) = A := fun A => by field_simp
  have hp : ∀ v, StepCondition (t • u v) (R : ℝ) := fun v => by
    have h := (hu v).smul t
    rwa [e1] at h
  have hp' : ∀ v, StepCondition (t • u' v) (R' : ℝ) := fun v => by
    have h := (hu' v).smul t
    rwa [e1] at h
  have hpp : ∀ v, StepCondition (t • u v ⊞₂ t • u' v) ((R + R' : ℕ) : ℝ) := fun v => by
    push_cast
    exact (hp v).box (hp' v)
  have hx : ∀ v, dist (t • (ξ v).Y B) (t • u v) ≤ t * o := fun v => by
    rw [RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left (hud v) t.2
  have hx' : ∀ v, dist (t • (y v).Y X) (t • u' v) ≤ t * o := fun v => by
    rw [RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left (hHuQuantitative v) t.2
  have ha : ∀ v, dist (BinaryForms.roundedTruncation R (t • (ξ v).Y B)) (t • u v) ≤ t * o + 1 := fun v =>
    IsGaloisMeasureTheoryTheory.distLeAdd_27 (hp v) (hx v)
  have hb : ∀ v, dist (BinaryForms.roundedTruncation R' (t • (y v).Y X)) (t • u' v) ≤ t * o + 1 := fun v =>
    IsGaloisMeasureTheoryTheory.distLeAdd_27 (hp' v) (hx' v)
  have hc : ∀ v, dist (BinaryForms.roundedTruncation (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) (t • u v ⊞₂ t • u' v) ≤
      2 * (t * o) + 1 := fun v => by
    apply IsGaloisMeasureTheoryTheory.distLeAdd_27 (hpp v)
    rw [RadialMetricAction.boxIdentity]
    calc _ ≤ dist (t • (ξ v).Y B) (t • u v) + dist (t • (y v).Y X) (t • u' v) := RadialMetricAction.distBound _ _ _ _
      _ ≤ 2 * (t * o) := by linarith [hx v, hx' v]
  have hlab : ∀ v, dist (BinaryForms.roundedTruncation R (t • (ξ v).Y B) ⊞₂ BinaryForms.roundedTruncation R' (t • (y v).Y X))
      (BinaryForms.roundedTruncation (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ 4 * (t * o) + 3 := fun v => by
    have h1 := RadialMetricAction.distBound (BinaryForms.roundedTruncation R (t • (ξ v).Y B)) (BinaryForms.roundedTruncation R' (t • (y v).Y X))
      (t • u v) (t • u' v)
    have h2 := dist_triangle (BinaryForms.roundedTruncation R (t • (ξ v).Y B) ⊞₂ BinaryForms.roundedTruncation R' (t • (y v).Y X))
      (t • u v ⊞₂ t • u' v) (BinaryForms.roundedTruncation (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)))
    rw [dist_comm (t • u v ⊞₂ t • u' v)] at h2
    linarith [ha v, hb v, hc v]
  have hA : ∀ v, IsFixedByStabilizer B (BinaryForms.roundedTruncation R (t • (ξ v).Y B)) := fun v =>
    IsGaloisMeasureTheoryTheory.submoduleMatrixSupportMonomial_3 ((ξ v).fix B hB) R t
  have hFDivisibility : ∀ v, IsFixedByStabilizer X (BinaryForms.roundedTruncation R' (t • (y v).Y X)) := fun v =>
    IsGaloisMeasureTheoryTheory.submoduleMatrixSupportMonomial_3 ((y v).fix X hX) R' t
  have hs : ∀ v, BinaryForms.IsIntegerStepWithin (BinaryForms.roundedTruncation R (t • (ξ v).Y B) ⊞₂ BinaryForms.roundedTruncation R' (t • (y v).Y X)) (R + R') :=
    fun v => BinaryForms.IsIntegerStepWithin.castAddBox (BinaryForms.rangeStepIdentity R _) (BinaryForms.rangeStepIdentity R' _)
  have hq0Impl : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have f1 : pt.1 = 0 := by exact_mod_cast h1
    have f2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := hptImpl.1
    rw [f1, f2] at hg
    simp at hg
  set logDetEqMax : Fin k → FamImpl w (Γ × Δ) := fun v =>
    add (comapSubmodule Prod.fst toFunInvFunMap_2 (ξ v)) (comapSubmodule Prod.snd toFunInvFunMap (y v))
  have h10Impl : dist ((supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
        (fun v => BinaryForms.roundedTruncation R (t • (ξ v).Y B) ⊞₂ BinaryForms.roundedTruncation R' (t • (y v).Y X)) (R + R') hs).saturatedFiltration.fiber
          ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((supportMonomialData_2 hν t R ξ B).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
        (supportMonomialData_2 hν t R' y X).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
    FamilyOperations.distLeMul_21 hν hptImpl hBX (fun v => BinaryForms.rangeStepIdentity R _) (fun v => BinaryForms.rangeStepIdentity R' _) hs
      hA hFDivisibility
  have hd1Impl := BinaryForms.distBound_11 (supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v))
    (pairwiseNeOnePoint hν) (fun v => BinaryForms.roundedTruncation R (t • (ξ v).Y B) ⊞₂ BinaryForms.roundedTruncation R' (t • (y v).Y X)) (R + R') hs)
    (supportMonomialData_2 hν t (R + R') logDetEqMax (pairVariables B X)) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) hq0Impl
  have hz : ∀ v, (supportMonomialData_2 hν t (R + R') logDetEqMax (pairVariables B X)).z v =
      BinaryForms.roundedTruncation (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)) := fun v => rfl
  have hz0Impl : ∀ v, (supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
      (fun v => BinaryForms.roundedTruncation R (t • (ξ v).Y B) ⊞₂ BinaryForms.roundedTruncation R' (t • (y v).Y X)) (R + R') hs).z v =
      BinaryForms.roundedTruncation R (t • (ξ v).Y B) ⊞₂ BinaryForms.roundedTruncation R' (t • (y v).Y X) := fun v => rfl
  simp only [hz, hz0Impl] at hd1Impl
  have hd2Impl : ∑ v, dist (BinaryForms.roundedTruncation R (t • (ξ v).Y B) ⊞₂ BinaryForms.roundedTruncation R' (t • (y v).Y X))
      (BinaryForms.roundedTruncation (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ k * (4 * (t * o) + 3) := by
    calc _ ≤ ∑ _v : Fin k, (4 * ((t : ℝ) * o) + 3) := Finset.sum_le_sum fun v _ => hlab v
      _ = k * (4 * (t * o) + 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set hcoordEach := (supportMonomialData_2 hν t R ξ B).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))
  set NumberFieldLamCondition := (supportMonomialData_2 hν t R' y X).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))
  set hscalarImpl := (supportMonomialData_2 hν t (R + R') logDetEqMax (pairVariables B X)).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))
  set hMaxIdentity_28 := (supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
    (fun v => BinaryForms.roundedTruncation R (t • (ξ v).Y B) ⊞₂ BinaryForms.roundedTruncation R' (t • (y v).Y X)) (R + R') hs).saturatedFiltration.fiber
      ((pt.1 : ℚ), (pt.2 : ℚ))
  have hD3EqAdd := L2Filtration.distBound_2 hm (hcoordEach ⊞₂ NumberFieldLamCondition) hscalarImpl
  have htriImpl := dist_triangle (hcoordEach ⊞₂ NumberFieldLamCondition) hMaxIdentity_28 hscalarImpl
  rw [dist_comm (hcoordEach ⊞₂ NumberFieldLamCondition) hMaxIdentity_28] at htriImpl
  have coeffInProof_52 : dist (hcoordEach ⊞₂ NumberFieldLamCondition).shiftByNegFirstMoment hscalarImpl.shiftByNegFirstMoment ≤ 10 * k + k * (4 * (t * o) + 3) := by linarith
  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hs'
  have hsr : (s : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hs']
    push_cast
    ring
  show dist (s • hcoordEach.shiftByNegFirstMoment ⊞₂ s • NumberFieldLamCondition.shiftByNegFirstMoment) (s • hscalarImpl.shiftByNegFirstMoment) ≤ 4 * o + 44 / t
  rw [← RadialMetricAction.boxIdentity, RadialMetricAction.distIdentity, ← IsGaloisMeasureTheoryTheory.addIdentityNegAddRevEq, hsr]
  have h5 : ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) = 4 * o + 13 / t := by
    field_simp
    ring
  have h6Impl : (13 : ℝ) / t ≤ 44 / t := div_le_div_of_nonneg_right (by norm_num) ht0Impl.le
  calc ((k : ℝ) * t)⁻¹ * dist (hcoordEach ⊞₂ NumberFieldLamCondition).shiftByNegFirstMoment hscalarImpl.shiftByNegFirstMoment ≤ ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) :=
        mul_le_mul_of_nonneg_left coeffInProof_52 (inv_nonneg.mpr zeroLeCardDistinct.le)
    _ ≤ 4 * o + 44 / t := by rw [h5]; linarith

end ArtinLSeries.SqrtOneDistLeMulTheory_2
