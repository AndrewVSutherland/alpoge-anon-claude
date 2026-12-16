import P.PointedCurveHeights.RootDifferenceHeights.MahlerMeasurePrimeFactors
import P.PointedCurveHeights.RootDifferenceHeights.IoiProdNonneg
import P.PointedCurveHeights.RootDifferenceHeights.CoeffCondition
import P.PointedCurveHeights.RootDifferenceHeights.PointsCondition
import P.PointedCurveHeights.RootDifferenceHeights.SumsPoints
import P.PointedCurveHeights.RootDifferenceHeights.Bound
import P.PointedCurveHeights.RootDifferenceHeights.ZMemRange
import P.PointedCurveHeights.RootDifferenceHeights.MaxHdisc
import P.PointedCurveHeights.RootDifferenceHeights.DenNzHomogenize
import P.PointedCurveHeights.RootDifferenceHeights.DiscrHsize
import P.PointedCurveHeights.RootDifferenceHeights.UniformCondition
import P.PointedCurveHeights.RootDifferenceHeights.LeadingCoeffMvPolynomial
import P.PointedCurveHeights.RootDifferenceHeights.DiscrHroots
import P.PointedCurveHeights.RootDifferenceHeights.HrootsInjective
import P.PointedCurveHeights.RootDifferenceHeights.HeightOneSpectrumNatGenerator
import P.PointedCurveHeights.RootDifferenceHeights.AlgebraMapLogHeightZero
import P.PointedCurveHeights.RootDifferenceHeights.SumsHSfin
import P.PointedCurveHeights.RootDifferenceHeights.PointsCondition2
import P.PointedCurveHeights.RootDifferenceHeights.HstabIsUnramifiedInIffForall
import P.PointedCurveHeights.RootDifferenceHeights.EqZeroOrPos
import P.PointedCurveHeights.RootDifferenceHeights.MaxMapZero
import P.PointedCurveHeights.RootDifferenceHeights.HmUnderHspanUnder
import P.PointedCurveHeights.RootDifferenceHeights.LiftConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open NumberField Height Module Polynomial Arithmetic.V.EffectiveForm
open CoversAndRothBounds

namespace torsionPointsHdisc

theorem sLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : G b ≤ G^[99] b := by
  have hidImpl : id ≤ G := fun x => by
    have h1 : x ≤ (x + 2) ^ (x + 2) :=
      le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by omega) _)
    exact le_trans h1 (hG.2 x)
  rw [Function.iterate_succ_apply']
  exact hG.1 (Function.id_le_iterate_of_id_le hidImpl 98 b)

theorem idealMembershipLeMinDiscr (f : ℤ[X]) (hdisc : f.discr ≠ 0) : idealMembership f.discr ≤ minDiscr f := by
  have hIdealMembershipEqDiscr : 1 ≤ idealMembership f.discr := CoversAndRothBounds.oneLeIdealMembership f.discr
  have hIdealMembershipEqDiscr_2 : idealMembership f.discr ≤ |(f.discr : ℝ)| := CoversAndRothBounds.idealMembershipBound f.discr hdisc
  have hDiscrIdentity : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have hexpImpl : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  unfold minDiscr
  apply le_min hIdealMembershipEqDiscr_2
  have := Real.one_le_rpow hDiscrIdentity hexpImpl
  nlinarith

end torsionPointsHdisc

theorem torsionPointsHdisc : LiftConditionCondition_20 := by
  intro G G' hL hD g d torsionPoints f hm hdegImpl hdisc α hα β hβ
  have h1 := (hD g d torsionPoints f hdegImpl hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  set ε : ℝ := 1 / ((g : ℝ) + 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  have depGt_2 := torsionPointsHdisc.idealMembershipLeMinDiscr f hdisc
  have hIdealMembershipEqDiscr : 1 ≤ idealMembership f.discr := CoversAndRothBounds.oneLeIdealMembership f.discr
  have hdb : 0 < minDiscr f := lt_of_lt_of_le (by linarith) depGt_2
  have liftInProof_38 : ((G g : ℕ) : ℝ) ≤ ((G' g : ℕ) : ℝ) := by
    exact_mod_cast le_trans (torsionPointsHdisc.sLePow_3 hL.1 g) (hL.2 g)
  calc ‖α - β‖ ≤ (G g : ℝ) * minDiscr f * idealMembership f.discr ^ ε := h1
    _ ≤ (G' g : ℝ) * minDiscr f * idealMembership f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right liftInProof_38 hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ (G' g : ℝ) * minDiscr f * minDiscr f ^ ε := by
        gcongr
    _ = (G' g : ℝ) * minDiscr f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end Arithmetic.MilnorWood.TupleHeightInequality
