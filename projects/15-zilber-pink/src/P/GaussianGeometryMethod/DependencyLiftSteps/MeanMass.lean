import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryEstimates.Ultralimits.Shift
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryEstimates.Ultralimits.ExistsIdealMvPolynomial

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0
open Arithmetic.AllDegreesForm.GaussianGeometryMethod.ElimLogCondition NumberField modularFormCard

namespace TopBotCondition_2
section Pair
variable {A : SubmoduleMaskElimMaskData} {P : A.PrImpl} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : WittVectorSubfieldCarrier P.1} {u y z : Fin (K + 2) → (A.finrankBound P).M.F}
  {x z' : (A.finrankBound P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2)
  (hx : dist x (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 t)) ≤ 1)
include hd hu hx

theorem distLeAdd_22 {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => ncardCard v • z v) (onePointSubfield_2 t))
      ((∑ v : Fin (K + 2), ncardCard v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), ncardCard v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have evalBoundInProof := (distBound_22 (A.finrankBound P).mass P.1 (N := fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (PrimesMassTheory.injectiveGtZMod.comp inj) u
    (fun v => ncardCard v • z v) (onePointSubfield_2 t)).1
  have sum : ∑ v, dist (u v) (ncardCard v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have triImpl := dist_triangle (u v) (ncardCard v • y v) (ncardCard v • z v)
      rw [RadialMetricAction.distIdentity] at triImpl
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (ncardCard v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (evalBoundInProof.trans sum)) exact).trans_eq (by ring))

theorem powLeMul_20 (mulMemOfReal : MetricSpaceDistCondition) {r ρ μ : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, radius (y v) = ρ)
    (hz : ∀ v, radius (z v) = r) (hr : radius z' = r) (mean : z'.firstMoment = 0)
    (aevalEqAlgebraMap : ∑ v, r * (r - dist (u v) (z v)) - μ ≤ conePairing (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ radius x.shiftByNegFirstMoment * r := by
  have hm : ArithmeticProofFramework.totalRank ((A.finrankBound P).M.Sub Unit) = 1 := (A.finrankBound P).mass
  have onePointInfinite := powLeDist_5 mulMemOfReal tendstoGtAtTop he hz hy hd hu
  have isOpenMemTarget := matrixLeDist z' (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 t)) x
  have cs := (abs_le.1 (matrixLeMul x.shiftByNegFirstMoment z'.shiftByNegFirstMoment)).2
  have c₂ := mul_le_mul_of_nonneg_left ((L2Filtration.rBound_2 hm _).trans_eq hr) (valueNonneg x.shiftByNegFirstMoment)
  rw [L2Filtration.matrixIdentity_23 hm, mean, mul_zero, sub_zero, matrixIdentity] at cs
  rw [hr, dist_comm, matrixIdentity] at isOpenMemTarget
  linarith [mul_le_mul_of_nonneg_left hx tendstoGtAtTop.le]
end Pair

variable {A : SubmoduleMaskElimMaskData}
theorem resIdentity_6 (P : A.PrImpl) (y : A.M.F) : A.resInProof P y.shiftByNegFirstMoment = (A.resInProof P y).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, SubmoduleMaskElimMaskData.resIdentity_2, SubmoduleMaskElimMaskData.resIdentity_9]

theorem matrixBound_66 (P : A.PrImpl) {y y' : A.M.F} {z z' : (A.finrankBound P).M.F} {e : ℝ} (h : dist (A.resInProof P y) z ≤ e)
    (h' : dist (A.resInProof P y') z' ≤ e) (mean : z.firstMoment = 0) : conePairing y.shiftByNegFirstMoment y'.shiftByNegFirstMoment ≤ conePairing z' z + (radius y.shiftByNegFirstMoment + radius z') * e := by
  have hm : ArithmeticProofFramework.totalRank ((A.finrankBound P).M.Sub Unit) = 1 := (A.finrankBound P).mass
  have red := SubmoduleMaskElimMaskData.matrixBound_4 P y.shiftByNegFirstMoment y'.shiftByNegFirstMoment
  have a := matrixLeDist (A.resInProof P y.shiftByNegFirstMoment) (A.resInProof P y'.shiftByNegFirstMoment) z'.shiftByNegFirstMoment
  have b := matrixLeDist z'.shiftByNegFirstMoment (A.resInProof P y.shiftByNegFirstMoment) z.shiftByNegFirstMoment
  rw [SubmoduleMaskElimMaskData.resIdentity_3, matrixIdentity _ z'.shiftByNegFirstMoment] at a
  rw [L2Filtration.matrixIdentity_23 hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((L2Filtration.distBound_2 hm _ _).trans h') (valueNonneg y.shiftByNegFirstMoment)
  have b' := mul_le_mul (L2Filtration.rBound_2 hm z') ((L2Filtration.distBound_2 hm _ _).trans h) dist_nonneg (valueNonneg z')
  rw [← resIdentity_6] at a' b'
  linarith

theorem isIrreducibleGt {y : A.M.F} {ρ : ℕ} (fin : A.RangeStepCondition y) (lab : BinaryForms.IsIntegerStepWithin y ρ) (hρ : 4 ≤ ρ) {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.FamIsClosedIInterData ρ (ncardCard v * A.D y) y' ∧ dist y' (ncardCard v • y) ≤ 2 := by
  unfold ncardCard
  split_ifs
  · exact ⟨y, ⟨fin, lab, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, isOpenMemTarget⟩ := A.supportMonomialLeDist fin lab.existsComputableEffectiveCase 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, isOpenMemTarget⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem powPos_2 {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem injectiveGtZMod_2 {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k => ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem castInProof_17 {s : A.idealMvPowerSeries} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) : s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.idealMvPowerSeries) * (Q : A.idealMvPowerSeries) : A.idealMvPowerSeries) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end TopBotCondition_2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
