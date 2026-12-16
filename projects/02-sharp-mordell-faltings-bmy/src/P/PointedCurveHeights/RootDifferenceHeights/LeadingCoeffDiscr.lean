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

namespace torsionPointsSmoothHypersurfaces

lemma matrixEqFinitePlace {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : G g * g ≤ G' g ∧ 1 ≤ G' g := by
  obtain ⟨⟨-, hValueNonneg_35⟩, hitImpl⟩ := hL
  have hpowImpl : ∀ x : ℕ, x + 2 ≤ (x + 2) ^ (x + 2) := fun x => by
    simpa using Nat.pow_le_pow_right (show 0 < x + 2 by omega) (show 1 ≤ x + 2 by omega)
  have hidImpl : ∀ x, x ≤ G x := fun x => le_trans (by omega) (le_trans (hpowImpl x) (hValueNonneg_35 x))
  have h2 : G^[2] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun x => hidImpl x) (by norm_num : 2 ≤ 99) g
  have liftInProof_38 : G^[2] g = G (G g) := rfl
  have hsq : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hg := hidImpl g
  have hB := hValueNonneg_35 (G g)
  have hmul : G g * g ≤ G g * G g := Nat.mul_le_mul_left _ hg
  have key : G g * g ≤ G (G g) := by nlinarith
  have one : 1 ≤ G (G g) := le_trans (Nat.one_le_two_pow.trans (by
    calc 2 ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left (by omega) _)) hB
  exact ⟨le_trans key (liftInProof_38 ▸ h2.trans (hitImpl g)), le_trans one (liftInProof_38 ▸ h2.trans (hitImpl g))⟩

lemma mono (hS : AddSubmonoidCoeffCondition) {f : ℤ[X]} {α β : ℂ} {ε B B' : ℝ} (htargetInProof : B ≤ B')
    (h : ‖α - β‖ ≤ B * minDiscr f * idealMembership (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * idealMembership f.leadingCoeff *
        min |(f.discr : ℝ)| (idealMembership f.discr * √|(f.discr : ℝ)|) *
          idealMembership (f.leadingCoeff * f.discr) ^ ε) :
    ‖α - β‖ ≤ B' * minDiscr f * idealMembership (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B' * idealMembership f.leadingCoeff *
        min |(f.discr : ℝ)| (idealMembership f.discr * √|(f.discr : ℝ)|) *
          idealMembership (f.leadingCoeff * f.discr) ^ ε := by
  have hR : 0 ≤ idealMembership (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_nonneg (le_trans zero_le_one (hS.1 _).1) _
  have hABound_2 : 0 ≤ idealMembership f.leadingCoeff := le_trans zero_le_one (hS.1 _).1
  have hRangeIdentity_4 : 0 ≤ idealMembership f.discr := le_trans zero_le_one (hS.1 _).1
  have hdb : 0 ≤ minDiscr f :=
    le_min (abs_nonneg _) (mul_nonneg hRangeIdentity_4 (Real.rpow_nonneg (abs_nonneg _) _))
  have hm : 0 ≤ min |(f.discr : ℝ)| (idealMembership f.discr * √|(f.discr : ℝ)|) :=
    le_min (abs_nonneg _) (mul_nonneg hRangeIdentity_4 (Real.sqrt_nonneg _))
  constructor
  · calc ‖α - β‖ ≤ B * minDiscr f * idealMembership (f.leadingCoeff * f.discr) ^ ε := h.1
      _ ≤ B' * minDiscr f * idealMembership (f.leadingCoeff * f.discr) ^ ε := by gcongr
  · calc _ ≤ _ := h.2
      _ ≤ _ := by gcongr

lemma factorialBound (hS : AddSubmonoidCoeffCondition) (hL : CharZeroAbsoluteValueCondition_10) {d : ℕ} (hd : 3 ≤ d)
    {ε Bc : ℝ} (hε : 0 < ε) (hValueNonneg_82 : 0 ≤ Bc) (hBc : NatDegreeDiscrCondition_5 d ε Bc) {f : ℤ[X]}
    (hfd : f.natDegree = d) (hD : f.discr ≠ 0) {α β : ℂ} (hα : α ∈ f.rootSet ℂ)
    (hβ : β ∈ f.rootSet ℂ) :
    ‖α - β‖ ≤ Bc * d * minDiscr f * idealMembership (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ Bc * d * idealMembership f.leadingCoeff *
        min |(f.discr : ℝ)| (idealMembership f.discr * √|(f.discr : ℝ)|) *
          idealMembership (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
  have hA0Impl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
  have hP1 : (0 : ℝ) < (CoversAndRothBounds.ltOrGeStarIdentity.zMemRange f.discr f.leadingCoeff : ℝ) := by
    exact_mod_cast CoversAndRothBounds.ltOrGeStarIdentity.clsPos _ _
  have hdimLe : (0 : ℝ) < (CoversAndRothBounds.ltOrGeStarIdentity.zMemRange f.leadingCoeff f.discr : ℝ) := by
    exact_mod_cast CoversAndRothBounds.ltOrGeStarIdentity.clsPos _ _
  have hLogIdentity_33 : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast hA0Impl)
  have r1 := hBc f (d * (d - 1))
    ((f.discr : ℚ) / (CoversAndRothBounds.ltOrGeStarIdentity.zMemRange f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)))
    hfd hD hN
    (div_ne_zero (by exact_mod_cast hD)
      (pow_ne_zero _ (by exact_mod_cast (CoversAndRothBounds.ltOrGeStarIdentity.clsPos _ _).ne')))
    (fun K _ _ γ w hγ =>
      CoversAndRothBounds.ltOrGeStarIdentity.discrLeMatrixIdentity_2 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
    (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast hA0Impl)))
    (fun K _ _ γ w hγ =>
      CoversAndRothBounds.ltOrGeStarIdentity.discrLeMatrixIdentity w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
  have addBound := hBc f 1 ((d : ℚ) * f.discr /
      ((f.leadingCoeff : ℚ) * (CoversAndRothBounds.ltOrGeStarIdentity.zMemRange f.leadingCoeff f.discr : ℚ))) hfd hD
    one_pos
    (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
      (mul_ne_zero (by exact_mod_cast hA0Impl)
        (by exact_mod_cast (CoversAndRothBounds.ltOrGeStarIdentity.clsPos _ _).ne')))
    (fun K _ _ γ w hγ =>
      CoversAndRothBounds.ltOrGeStarIdentity.discrLeMatrixIdentity_3 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have hS1 := hS.1
  have hR1 : 1 ≤ idealMembership (f.leadingCoeff * f.discr) := (hS1 _).1
  have hEvalGt : idealMembership (f.leadingCoeff * f.discr) ^ (1 + ε) =
      idealMembership (f.leadingCoeff * f.discr) * idealMembership (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_one_add' (by linarith) (by linarith)
  have hValueNonneg_84 : 0 ≤ idealMembership (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
  have hRA := CoversAndRothBounds.ltOrGeStarIdentity.maxIdentity_4 hA0Impl hD
  have hRD : idealMembership (f.leadingCoeff * f.discr) =
      idealMembership f.discr * CoversAndRothBounds.ltOrGeStarIdentity.zMemRange f.discr f.leadingCoeff := by
    rw [mul_comm]
    exact CoversAndRothBounds.ltOrGeStarIdentity.maxIdentity_4 hD hA0Impl
  have factorialInProof_189 : idealMembership (f.leadingCoeff * f.discr) ≤ idealMembership f.leadingCoeff * idealMembership f.discr :=
    (hS1 _).2.2 _
  have hIdealMembershipIdentity_3 : 1 ≤ idealMembership f.discr := (hS1 _).1
  have hIdealMembershipIdentity_2 : idealMembership f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 hA0Impl
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  rw [hEvalGt] at r1 r2 addBound
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
    abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 addBound
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
  rw [Nat.cast_one, inv_one, Real.rpow_one] at addBound
  have hexpImpl : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
  rw [hexpImpl] at r1
  have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [← hsq] at r2
  have b1Impl := CoversAndRothBounds.ltOrGeStarIdentity.xLeMul_2 hValueNonneg_82 hValueNonneg_84 (by linarith) (by positivity) hP1 hd1Impl hRD r1
  have b2Impl := CoversAndRothBounds.ltOrGeStarIdentity.mulBoundInProof_139 hValueNonneg_82 hValueNonneg_84 (Real.sqrt_nonneg _) hLogIdentity_33 hd1Impl factorialInProof_189
    (by linarith) r2
  obtain ⟨b3Impl, b4Impl⟩ := CoversAndRothBounds.ltOrGeStarIdentity.mulBoundInProof_194 hValueNonneg_82 hValueNonneg_84 (abs_nonneg _) hLogIdentity_33 hdimLe
    (by linarith) hIdealMembershipIdentity_2 hRA addBound
  unfold minDiscr
  rw [hfd]
  exact ⟨CoversAndRothBounds.ltOrGeStarIdentity.xLeMin b4Impl b1Impl, CoversAndRothBounds.ltOrGeStarIdentity.xLeMin b3Impl b2Impl⟩

end torsionPointsSmoothHypersurfaces

theorem torsionPointsSmoothHypersurfaces : LiftConditionCondition_7 := by
  intro G G' liftInProof_39 hW g d torsionPoints
  show NatDegreeDiscrCondition d (1 / ((g : ℝ) + 1)) (G' g)
  have polynomialInProof_117 := hrootsInjective
  have hS := smoothHypersurfaces_11 polynomialInProof_117
  have subringMembership_2 := discrHroots polynomialInProof_117
  obtain ⟨branchInProof_26, hG1Impl⟩ := torsionPointsSmoothHypersurfaces.matrixEqFinitePlace liftInProof_39 g
  have hε : (0 : ℝ) < 1 / ((g : ℝ) + 1) := by positivity
  have hBc : NatDegreeDiscrCondition_5 d (1 / ((g : ℝ) + 1)) (G g) := hW g d torsionPoints
  intro f hfd hD α hα β hβ
  rcases lt_or_ge d 3 with hd | hd
  · by_cases hd2Impl : d = 2
    · subst hd2Impl
      exact torsionPointsSmoothHypersurfaces.mono hS (by exact_mod_cast hG1Impl)
        (CoversAndRothBounds.ltOrGeStarIdentity.starIdentity polynomialInProof_117 hS hfd hD hα hβ _ hε)
    · refine torsionPointsSmoothHypersurfaces.mono hS (B := 0) (Nat.cast_nonneg _) ?_
      rw [CoversAndRothBounds.ltOrGeStarIdentity.multisetCardLeCardEq (by omega) hα hβ]
      simp
  · have hle : (G g : ℝ) * d ≤ G' g := by
      have h1 : ((G g * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast branchInProof_26
      have h2 : (d : ℝ) ≤ g := by exact_mod_cast torsionPoints
      push_cast at h1
      nlinarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
    exact torsionPointsSmoothHypersurfaces.mono hS hle
      (torsionPointsSmoothHypersurfaces.factorialBound hS subringMembership_2 hd hε (Nat.cast_nonneg _) hBc hfd hD hα hβ)

end Arithmetic.MilnorWood.TupleHeightInequality
