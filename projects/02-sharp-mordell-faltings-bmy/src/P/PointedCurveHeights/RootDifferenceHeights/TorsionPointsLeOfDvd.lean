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

namespace torsionPointsLeOfDvd

theorem bLePow {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) : ∀ k b, b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (bLePow hG k b).trans (hG _)

theorem cardBound_9 {G G' : ℕ → ℕ} (hL : Lift G G') {g g' : ℕ} (hg' : g' ≤ G g) :
    2 * G g' ≤ G' g := by
  obtain ⟨⟨hmono, hpowImpl⟩, hitImpl⟩ := hL
  have hG : ∀ b, 2 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [hpowImpl b]
  have hG1Impl : ∀ b, b ≤ G b := fun b => by linarith [hG b]
  have h3 : 2 * G g' ≤ G^[3] g := by
    have : G g' ≤ G (G g) := hmono hg'
    show 2 * G g' ≤ G (G (G g))
    linarith [hG (G (G g))]
  have hPowEqLeTrans_5 : G^[3] g ≤ G^[99] g := by
    have : G^[99] g = G^[96] (G^[3] g) := by rw [← Function.iterate_add_apply]
    rw [this]
    exact bLePow hG1Impl 96 _
  exact h3.trans (hPowEqLeTrans_5.trans (hitImpl g))

theorem degreeLeTotalDegree {G : ℕ → ℕ} (hG : ValuationCondition G) {g d : ℕ} (hd : 4 ≤ d) (torsionPoints : d ≤ g) :
    d ^ 2 * (g + 1) ≤ G g := by
  have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : d ^ 2 * (g + 1) ≤ (g + 2) ^ 3 := by
    have : d ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left torsionPoints 2
    nlinarith
  exact h2.trans (h1.trans (hG.2 g))

theorem logBound_15 {D Gg M x y S B₀ : ℝ} (hDBound_2 : 4 ≤ D) (hCastSuccIdentity : D ≤ Gg) (hM : 0 < M)
    (hK : D + 1 ≤ M * (D - 2)) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + 1 / (D ^ 2 * (Gg + 1) + 1)) * (S + y) + B₀)
    (hyx : y ≤ D / (M * (D - 2)) * x) :
    x - y ≤ (1 + 1 / (Gg + 1)) * S + 2 * |B₀| := by
  set e : ℝ := 1 / (D ^ 2 * (Gg + 1) + 1) with measurableEquivPiFinSuccAbove
  have hG0Impl : 0 ≤ Gg := by linarith
  have hEPos : 0 < e := by rw [measurableEquivPiFinSuccAbove]; positivity
  have hX : e * (D ^ 2 * (Gg + 1) + 1) = 1 := by
    rw [measurableEquivPiFinSuccAbove, one_div, inv_mul_cancel₀ (by positivity)]
  have hd2Impl : (0 : ℝ) < D - 2 := by linarith
  set c : ℝ := D / (M * (D - 2)) with submoduleInProof_696
  have hCoefficientNormEqMulPos : 0 < M * (D - 2) := by positivity
  have hcKImpl : c * (M * (D - 2)) = D := by rw [submoduleInProof_696]; field_simp
  have hc0 : 0 ≤ c := by positivity
  have hComputableGt : c * (D + 1) ≤ D := by linarith [mul_le_mul_of_nonneg_left hK hc0]
  set t : ℝ := 1 - c with adicAbvAddLeMax_2
  have hRangeEqBy : 1 ≤ (D + 1) * t := by rw [adicAbvAddLeMax_2]; nlinarith
  have ht : 0 < t := by
    by_contra h
    push Not at h
    nlinarith
  have ht1Impl : t ≤ 1 := by linarith
  set μ : ℝ := 4 * e / t with finrankExp_4
  have hμ0 : 0 < μ := by positivity
  have h5 : 5 * (D + 1) ≤ D ^ 2 * (Gg + 1) + 1 := by nlinarith
  have hBijectiveKerEqSpanEq : 4 * e * (D + 1) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h5 hEPos.le]
  have hμt : μ ≤ 4 * e * (D + 1) := by
    rw [finrankExp_4, div_le_iff₀ ht]
    nlinarith
  have hμ1 : μ ≤ 1 := hμt.trans hBijectiveKerEqSpanEq
  have hMinLeLeftIdentity_9 : 7 * μ / 12 ≤ 1 / (Gg + 1) := by
    have h1 : 7 * μ / 12 ≤ 7 * (e * (D + 1)) / 3 := by linarith
    refine h1.trans ?_
    have h7 : 7 * (D + 1) ≤ 3 * D ^ 2 := by nlinarith
    have hP : 7 * (D + 1) * (Gg + 1) ≤ 3 * (D ^ 2 * (Gg + 1) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ Gg + 1)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hP hEPos.le]
  have he_eq : e = μ * t / 4 := by rw [finrankExp_4]; field_simp
  have key := CurvesImpl.eqZeroOrPos_4.logBound_15 ht ht1Impl (by rw [adicAbvAddLeMax_2]; ring) he_eq hμ0 hμ1
    hy hS hx hyx
  have hfin : (1 + 7 * μ / 12) * S ≤ (1 + 1 / (Gg + 1)) * S :=
    mul_le_mul_of_nonneg_right (by linarith) hS
  linarith

end torsionPointsLeOfDvd

theorem torsionPointsLeOfDvd : CurvesLiftConditionCondition := by
  intro hCB extInProof_5 G G' liftInProof_39 hDiv g d torsionPoints m hmdImpl hdm
  have distInProof_14 : 4 ≤ d := by
    rcases (by omega : d ≤ 2 ∨ d = 3 ∨ 4 ≤ d) with h | h | h
    · have h' : d - 2 = 0 := by omega
      rw [h'] at hdm
      simp at hdm
    · subst h
      have := Nat.le_of_dvd (by norm_num) hmdImpl
      norm_num at hdm
      omega
    · exact h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have hD3EqAdd : 3 ≤ d := by omega
  have hg' : d ^ 2 * (g + 1) ≤ G g := torsionPointsLeOfDvd.degreeLeTotalDegree liftInProof_39.1 distInProof_14 torsionPoints
  have hconst := torsionPointsLeOfDvd.cardBound_9 liftInProof_39 hg'
  have hMaxEqBy_3 : d ≤ d ^ 2 * (g + 1) := by nlinarith
  have hgg' : g ≤ d ^ 2 * (g + 1) :=
    (Nat.le_succ g).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hDiv' := hDiv (d ^ 2 * (g + 1)) d hMaxEqBy_3
  have hPowIdentity_892 : (1 : ℝ) / (((d ^ 2 * (g + 1) : ℕ) : ℝ) + 1) =
      1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1) := by push_cast; ring
  rw [hPowIdentity_892] at hDiv'
  have hAddEqHconst : 2 * |(G (d ^ 2 * (g + 1)) : ℝ)| ≤ (G' g : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hconst
  have hDBound_2 : (4 : ℝ) ≤ d := by exact_mod_cast distInProof_14
  have hCastSuccIdentity : (d : ℝ) ≤ g := by exact_mod_cast torsionPoints
  have hd2Impl : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hMultiplicityEqBy : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : (d : ℝ) + 1 ≤ (m : ℝ) * ((d : ℝ) - 2) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hdm)
    rw [Nat.cast_succ, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  have hUnivIdentityIdentity := CoversAndRothBounds.univIdentity_4
  intro F E _ _ _ _ _ hr f α hinj hmapImpl
  have hD := hDiv' F E (hr.trans hgg') f α hinj hmapImpl
  have hL := extInProof_5 F E d m f α hD3EqAdd hmdImpl hinj hmapImpl
  obtain ⟨hiso, -, hk⟩ := hCB E d α hD3EqAdd hinj
  have hk0Impl : 0 ≤ stepBoundInProof_2 α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (hUnivIdentityIdentity.1 F {w | ¬MvPolynomialAevalCondition_14 m f w} {w | ¬MvPolynomialAevalCondition_14 m f w}).1
  have hquotInProof : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hCastNonnegIdentity_17 : 0 ≤ (G' g : ℝ) := Nat.cast_nonneg _
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + 1 / ((g : ℝ) + 1)) *
        (primeSum {w | ¬MvPolynomialAevalCondition_14 m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with denInProof_13
    set S : ℝ := primeSum {w | ¬MvPolynomialAevalCondition_14 m f w} + Real.log |(NumberField.discr F : ℝ)|
      with consInProof_35
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ stepBoundInProof_2 α / m / n := by positivity
    have hx : diffHeight α / n ≤ (1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1)) *
        (S + stepBoundInProof_2 α / m / n) + (G (d ^ 2 * (g + 1)) : ℝ) := by
      have : primeSum {w | ¬MvPolynomialSubtypeCondition f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + stepBoundInProof_2 α / m / n := by rw [consInProof_35]; linarith
      have := mul_le_mul_of_nonneg_left this
        (by positivity : (0 : ℝ) ≤ 1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1))
      linarith
    have hyx : stepBoundInProof_2 α / m / n ≤ (d : ℝ) / (m * ((d : ℝ) - 2)) * (diffHeight α / n) := by
      have h1 : stepBoundInProof_2 α ≤ d * diffHeight α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ hd2Impl]; linarith
      have h2 : stepBoundInProof_2 α / m / n ≤ d * diffHeight α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 hMultiplicityEqBy.le) hn.le
      calc stepBoundInProof_2 α / m / n ≤ d * diffHeight α / ((d : ℝ) - 2) / m / n := h2
        _ = (d : ℝ) / (m * ((d : ℝ) - 2)) * (diffHeight α / n) := by field_simp
    have key := torsionPointsLeOfDvd.logBound_15 hDBound_2 hCastSuccIdentity hMultiplicityEqBy hK hy hS hx hyx
    rw [sub_div]
    linarith

end Arithmetic.MilnorWood.TupleHeightInequality
