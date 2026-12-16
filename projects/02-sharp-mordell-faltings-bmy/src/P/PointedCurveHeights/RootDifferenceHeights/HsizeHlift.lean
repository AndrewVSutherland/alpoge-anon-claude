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

theorem bBound_51 (G : ℕ → ℕ) (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem powBoundInProof_959 (G : ℕ → ℕ) (hG : ValuationCondition G) (b : ℕ) : 2 ^ b ≤ G b :=
  ((Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
    (hG.2 b)

theorem mulBoundInProof_413 (G : ℕ → ℕ) (hG : ValuationCondition G) (b : ℕ) : b * b ≤ G b := by
  have h1 : b * b ≤ (b + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  exact (h1.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

theorem addLePow_141 (G : ℕ → ℕ) (hG : ValuationCondition G) (g d : ℕ) (torsionPoints : d ≤ g) (hd : 3 ≤ d) :
    2 * d * (g + 1) ≤ G g ∧ (d + 2) ^ 3 * (6 * d) ≤ G g := by
  have h5 : (g + 2) ^ 5 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ g + 2)).trans (hG.2 g)
  constructor
  · calc 2 * d * (g + 1) ≤ (g + 2) * (g + 2) * (g + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = (g + 2) ^ 3 := by ring
      _ ≤ (g + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h5
  · calc (d + 2) ^ 3 * (6 * d) ≤ (g + 2) ^ 3 * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (by nlinarith)
      _ = (g + 2) ^ 5 := by ring
      _ ≤ G g := h5

theorem expIdentityBound_12 (G G' : ℕ → ℕ) (hl : Lift G G') (g d : ℕ) (torsionPoints : d ≤ g)
    (hd : 3 ≤ d) : (G (G g) : ℝ) * expIdentity d ^ (6 * d) ≤ G' g := by
  obtain ⟨hG, hitImpl⟩ := hl
  have hE := (addLePow_141 G hG g d torsionPoints hd).2
  have toIntegerInProof : expIdentity d ^ (6 * d) = ((2 ^ ((d + 2) ^ 3 * (6 * d)) : ℕ) : ℝ) := by
    unfold expIdentity; push_cast; rw [← pow_mul]
  rw [toIntegerInProof]
  have hA : 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G g) :=
    (Nat.pow_le_pow_right (by norm_num) hE).trans (powBoundInProof_959 G hG _)
  have h3 : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G (G g)) :=
    (Nat.mul_le_mul_left _ hA).trans (mulBoundInProof_413 G hG _)
  have hmono : Monotone (fun n => G^[n] g) := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact bBound_51 G hG _
  have hPowEqLeTrans_5 : G^[3] g ≤ G^[99] g := hmono (by norm_num)
  have hfin : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G' g := h3.trans (hPowEqLeTrans_5.trans (hitImpl g))
  exact_mod_cast hfin

theorem absNonnegLeMaxLeft {d : ℕ} {ε B B' : ℝ} (h : MvPolynomialIsHomogeneousCondition_31 d ε B) (hB : B ≤ B') :
    MvPolynomialIsHomogeneousCondition_31 d ε B' := by
  intro G L hG hsq hL x y H hxy hV0 hH
  have h1 := h G L hG hsq hL x y H hxy hV0 hH
  have hL0Impl : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hH0 : 0 ≤ H := by rw [hH]; exact (abs_nonneg _).trans (le_max_left _ _)
  have hr : 0 ≤ idealMembership (MvPolynomial.eval ![x, y] G) := by
    linarith [oneLeIdealMembership (MvPolynomial.eval ![x, y] G)]
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (mul_nonneg hH0 hL0Impl) _
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right _ hp
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL0Impl _)
  exact mul_le_mul_of_nonneg_right hB hr

set_option maxHeartbeats 800000 in
theorem expIdentity_317 (hsize : SizeDepthCondition) (hsizeInProof_3 : MvPolynomialIsHomogeneousCondition_39) {d : ℕ} (hd : 3 ≤ d)
    {ε e BtImpl : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hde : 2 * d * e ≤ ε) (hValueNonneg_119 : 0 ≤ BtImpl)
    (hsizeInProof_4 : NatDegreeDiscrCondition_3 d e BtImpl) : MvPolynomialIsHomogeneousCondition_31 d ε (BtImpl * expIdentity d ^ (6 * d)) := by
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with hVdef
  obtain ⟨f, t, ht, rEqZero, hfd, hD0, hfsImpl, hfG⟩ := hsizeInProof_3 d G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have hfVImpl : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := hsizeInProof_4 f hfd hD0 x (y - t * x) V hcop hfVImpl hV0
  obtain ⟨hDb, -, -, hVbImpl⟩ := hsize d f rEqZero hfd
  have hS1 : 1 ≤ size f := oneLeSize f rEqZero
  set c := expIdentity d with hc
  clear_value c
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with expInProof_149
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have hytImpl : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have hLeMaxLeftIdentity_18 : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have hMulEqLeMaxRight_2 : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have fractionInProof : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have hAbsNonnegIdentity_3 : 0 ≤ H1 := (abs_nonneg _).trans hLeMaxLeftIdentity_18
  have hAddEqBy_66 : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [hytImpl]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have hAddEqBy_64 : H1 ≤ ((d : ℝ) + 1) * H := by
    have hH0 : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [hytImpl]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have hByIdentity_9 : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at fractionInProof <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [hVdef])
  have hL1Impl : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hG0Impl
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have hSLImpl : S ≤ c * L := hfsImpl
  have hS0 : 0 ≤ S := by linarith
  have hc1 : 1 ≤ c := by rw [hc]; unfold expIdentity; exact one_le_pow₀ (by norm_num)
  have hc0 : 0 ≤ c := by linarith
  have hmSImpl : min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √c * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(c * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt hDb
        _ = √c * S ^ (d - 1) := by
          rw [Real.sqrt_mul hc0]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √c * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √c * (c * L) ^ (2 * d - 3) := by gcongr
      _ = √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  set K : ℝ := c ^ 2 * c ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  have hK0 : 0 ≤ K := by positivity
  have hR : idealMembership (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have hVD : idealMembership (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := idealMembershipBound_4 V D
      have h2 := idealMembershipBound V hV0
      have h3 := idealMembershipBound D hD0
      have h4 := oneLeIdealMembership D
      calc idealMembership (V * D) ≤ idealMembership V * idealMembership D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have hPowEqBy_238 : |(V : ℝ)| ≤ c * S * H1 ^ d := by
      have := hVbImpl x (y - t * x)
      rw [← hfVImpl] at this
      simpa [expInProof_149] using this
    have hbound : idealMembership (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have hL0Impl : 0 ≤ L := by linarith
      calc idealMembership (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := hVD
        _ ≤ (c * S * H1 ^ d) * (c * S ^ (2 * d - 2)) := by
          apply mul_le_mul hPowEqBy_238 hDb (abs_nonneg _); positivity
        _ = c ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ c ^ 2 * (c * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ idealMembership (V * D) := by linarith [oneLeIdealMembership (V * D)]
    have hHL : 1 ≤ H * L := by nlinarith
    have hMulIdentity_412 : 0 ≤ H * L := by linarith
    calc idealMembership (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0
      _ = K ^ e * (H * L) ^ ((2 * d : ℕ) * e) := by
        rw [Real.mul_rpow hK0 (pow_nonneg hMulIdentity_412 _), ← Real.rpow_natCast, ← Real.rpow_mul hMulIdentity_412]
      _ ≤ K ^ e * (H * L) ^ ε := by
        gcongr
        push_cast
        linarith
  have hIdealMembershipIdentity_4 : 0 ≤ idealMembership V := by linarith [oneLeIdealMembership V]
  have hm0 : 0 ≤ min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (idealMembership D) √|(D : ℝ)| :=
      le_min (by linarith [oneLeIdealMembership D]) (Real.sqrt_nonneg _)
    positivity
  have hIdealMembershipEqRpowNonneg : 0 ≤ idealMembership (V * D) ^ e :=
    Real.rpow_nonneg (by linarith [oneLeIdealMembership (V * D)]) _
  have hT' : H1 ^ (d - 2) ≤ BtImpl * idealMembership V * (min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2)) *
      idealMembership (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ BtImpl * idealMembership V * min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2) * idealMembership (V * D) ^ e := hT
      _ = BtImpl * idealMembership V * (min (idealMembership D) √|(D : ℝ)| * S ^ (d - 2)) * idealMembership (V * D) ^ e := by ring
  have hH0 : 0 ≤ H := by linarith
  have hdc : (d : ℝ) + 1 ≤ c := by
    have h1 : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (d + 1) ≤ 2 ^ ((d + 2) ^ 3) :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _))
    have h3 : d + 1 ≤ 2 ^ ((d + 2) ^ 3) := by omega
    rw [hc]; unfold expIdentity; exact_mod_cast h3
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (one_le_pow₀ hc1))
      (one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))
  have hzeroZMOD : K ^ e ≤ K := by
    calc K ^ e ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 he1
      _ = K := Real.rpow_one K
  have hKc : K ≤ c ^ 2 * c ^ (2 * d - 1) * c ^ d := by rw [hK]; gcongr
  have hsqc : √c ≤ c := by
    calc √c ≤ √(c ^ 2) := Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left hc0 hc1)
      _ = c := Real.sqrt_sq hc0
  have hconst : ((d : ℝ) + 1) ^ (d - 2) * BtImpl * (√c * c ^ (2 * d - 3)) * K ^ e ≤
      BtImpl * c ^ (6 * d) := by
    calc ((d : ℝ) + 1) ^ (d - 2) * BtImpl * (√c * c ^ (2 * d - 3)) * K ^ e
        ≤ c ^ (d - 2) * BtImpl * (c * c ^ (2 * d - 3)) * (c ^ 2 * c ^ (2 * d - 1) * c ^ d) := by
          gcongr
          exact hzeroZMOD.trans hKc
      _ = BtImpl * c ^ (6 * d - 3) := by
          rw [show 6 * d - 3 = (d - 2) + 1 + (2 * d - 3) + 2 + (2 * d - 1) + d by omega]
          simp only [pow_add, pow_one]
          ring
      _ ≤ BtImpl * c ^ (6 * d) := by
          gcongr
          omega
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have hPowEqRpowNonneg_17 : 0 ≤ K ^ e := Real.rpow_nonneg hK0 _
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ hH0 hAddEqBy_66 _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (BtImpl * idealMembership V * (√c * c ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = (((d : ℝ) + 1) ^ (d - 2) * BtImpl * (√c * c ^ (2 * d - 3)) * K ^ e) * idealMembership V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring
    _ ≤ BtImpl * c ^ (6 * d) * idealMembership V * L ^ (2 * d - 3) * (H * L) ^ ε := by
      apply mul_le_mul_of_nonneg_right _ hp
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_right hconst hIdealMembershipIdentity_4

theorem hsizeHlift : LiftConditionCurvesCondition := by
  intro hsize hsizeInProof_3 G G' hlift hP g d torsionPoints hd
  have hB := expIdentityBound_12 G G' hlift g d torsionPoints hd
  have hDerivativeIdentity_2 : 2 * d * (g + 1) ≤ G g := (addLePow_141 G hlift.1 g d torsionPoints hd).1
  have hDLeCard : d ≤ G g := by nlinarith
  have hT := hP (G g) d hDLeCard hd
  have he1 : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
  have hde : 2 * (d : ℝ) * (1 / ((G g : ℕ) + 1 : ℝ)) ≤ 1 / ((g : ℝ) + 1) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * d * (g + 1) : ℝ) ≤ G g := by exact_mod_cast hDerivativeIdentity_2
    nlinarith
  exact absNonnegLeMaxLeft
    (expIdentity_317 hsize hsizeInProof_3 hd (by positivity) he1 hde (by positivity) hT) hB

end Arithmetic.MilnorWood.TupleHeightInequality
