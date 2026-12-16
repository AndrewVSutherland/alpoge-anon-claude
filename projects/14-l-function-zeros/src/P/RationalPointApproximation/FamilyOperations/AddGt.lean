module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.RationalPointApproximation.FamilyOperations.DistLeMul4
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.GaussianGeometryEstimates.Ultralimits.DistLePow
import P.GaussianGeometryEstimates.Ultralimits.Matrix
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.AddMonoidAlgebraCondition
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtOneDistLeMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem matrixIdentity_798 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : BinaryForms.IsIntegerStepWithin L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
      (fun _ => L) R (fun _ => hL)).saturatedFiltration.fiber p = (k : ℝ≥0) • L := by
  set D := supportMonomialData (A := w.A) (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.mass = 1 := subEqOne w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with hXIdentity_2
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = BinaryForms.toZeroMatrix (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, supportMonomialData, matrixInProof_13, BinaryForms.toZeroMatrix, N, ]
  have sqrtLog_7 : radius (D.saturatedFiltration.fiber p) ≤ k * radius L := by
    have h1 := (Ultralimits.distBound_75 hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [Ultralimits.oneSmulEq_2 hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, conePairing (D.z v) L ≤ conePairing (D.saturatedFiltration.fiber p) L := BinaryForms.aIdentity D p hp L
  have hsum : ∑ v, conePairing (D.z v) L = k * radius L ^ 2 := by
    have hz : ∀ v, conePairing (D.z v) L = radius L ^ 2 := fun _ => matrixEqPow L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := integrableOnEqIoi (D.saturatedFiltration.fiber p) ((k : ℝ≥0) • L)
  rw [valuationIdentity_3, matrixIdentity_2] at hd
  have hF0 := valueNonneg (D.saturatedFiltration.fiber p)
  have hL0Impl := valueNonneg L
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : radius (D.saturatedFiltration.fiber p) ^ 2 ≤ (k * radius L) ^ 2 := pow_le_pow_left₀ hF0 sqrtLog_7 2
  have hle : dist (D.saturatedFiltration.fiber p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.saturatedFiltration.fiber p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.saturatedFiltration.fiber p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem stepIdentityStepBoundGe {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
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

private theorem distBound_97 {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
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

theorem addGt_84 {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : FamImpl w Γ) {o : ℝ}
    (hR : CoeffCondition_3 y (R / t) o) :
    CondSuccCondition (aevalEqAlgebraMap hν pt t R fun _ => y) y (2 * o + 22 / t) := by
  intro X hX
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨u, hu, hud⟩ := hR X hX
  have ho : 0 ≤ o := le_trans dist_nonneg hud
  have hq0Impl : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := hptImpl.1
    rw [e1, e2] at hg
    norm_num at hg
  set L := BinaryForms.roundedTruncation R (t • y.Y X) with hLdef
  have hL : BinaryForms.IsIntegerStepWithin L R := BinaryForms.rangeStepIdentity R _
  have hSLeUniv := matrixIdentity_798 hν L R hL hq0Impl
  have hY : (aevalEqAlgebraMap hν pt t R fun _ => y).Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L).shiftByNegFirstMoment := by
    rw [← hSLeUniv]
    rfl
  have spanUniv_33 : (t • y.Y X).firstMoment = 0 := by
    rw [L2Filtration.mulIdentity_2, y.mean X hX, mul_zero]
  have hctr : (t • y.Y X).shiftByNegFirstMoment = t • y.Y X := by
    have h := ResidueGeometry.TranscendentalAevalCondition.distIdentity_7 hm (t • y.Y X)
    rw [spanUniv_33, abs_zero] at h
    exact dist_eq_zero.1 h
  have zeroLeCardDistinct : ((k : ℝ≥0) * t) ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') ht.ne'
  have distInProof_15 : y.Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).shiftByNegFirstMoment) := by
    rw [hctr, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ zeroLeCardDistinct, one_smul]
  rw [hY, L2Filtration.eqOrNeFieldSimpEq]
  calc dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.shiftByNegFirstMoment)) (y.Y X)
      = dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.shiftByNegFirstMoment))
          (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).shiftByNegFirstMoment)) := by rw [← distInProof_15]
    _ = (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * dist L.shiftByNegFirstMoment (t • y.Y X).shiftByNegFirstMoment) := by
        rw [ArithmeticProofFramework.RadialMetricAction.distIdentity, ArithmeticProofFramework.RadialMetricAction.distIdentity]
    _ ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * (2 * (t * o) + 1)) := by
        gcongr
        exact (L2Filtration.distBound_2 hm L (t • y.Y X)).trans (distBound_97 ht hu hud)
    _ = 2 * o + 1 / t := by
        have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
        push_cast
        field_simp
    _ ≤ 2 * o + 22 / t := by
        have : (1 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) ht0Impl.le
        linarith

end ArtinLSeries.SqrtOneDistLeMulTheory
