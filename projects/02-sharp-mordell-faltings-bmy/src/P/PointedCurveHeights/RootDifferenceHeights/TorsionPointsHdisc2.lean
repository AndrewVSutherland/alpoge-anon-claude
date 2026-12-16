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

namespace torsionPointsHdisc_2

theorem bBound_14 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem mulBoundInProof_293 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b * b ≤ G b :=
  calc b * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem powBoundInProof_981 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) b
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem powLeMul_15 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (bBound_14 hG b) h

theorem powBoundInProof_1484 (d : ℕ) :
    2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤ 2 ^ (1 + 2 * d + (d + 2) ^ 4) := by
  have e1 : 2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) =
      2 * 3 ^ d * 2 ^ ((d + 2) ^ 3 * (d + 2)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add]
    ring
  have e2 : 2 ^ (1 + 2 * d + (d + 2) ^ 4) = 2 * 4 ^ d * 2 ^ ((d + 2) ^ 3 * (d + 2)) := by
    rw [show 1 + 2 * d + (d + 2) ^ 4 = 1 + 2 * d + (d + 2) ^ 3 * (d + 2) by ring, pow_add,
      pow_add, pow_mul 2 2 d]
    norm_num
  rw [e1, e2]
  gcongr
  norm_num

theorem logBound_5 {G G' : ℕ → ℕ} (hG : ValuationCondition G) (hL : ∀ b, G^[99] b ≤ G' b) (d g : ℕ)
    (torsionPoints : d ≤ g) :
    2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤
      G' g := by
  have h1 : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 : (g + 2) ^ 4 ≤ G^[2] g := by
    calc (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
      _ ≤ G g * G g := Nat.mul_le_mul h1 h1
      _ ≤ G (G g) := mulBoundInProof_293 hG _
  have h3 : (g + 2) ^ 8 ≤ G^[3] g := by
    calc (g + 2) ^ 8 = (g + 2) ^ 4 * (g + 2) ^ 4 := by ring
      _ ≤ G^[2] g * G^[2] g := Nat.mul_le_mul h2 h2
      _ ≤ G (G^[2] g) := mulBoundInProof_293 hG _
      _ = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hg' : (3 * d + 1) * (g + 1) ≤ G^[2] g := by
    refine le_trans ?_ h2
    have b1Impl : (3 * d + 1) * (g + 1) ≤ (3 * g + 1) * (g + 1) := by gcongr
    have b2Impl : 4 ≤ (g + 2) ^ 2 := by nlinarith
    calc (3 * d + 1) * (g + 1) ≤ 4 * (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ b2Impl
      _ = (g + 2) ^ 4 := by ring
  have hFInProof : G ((3 * d + 1) * (g + 1)) ≤ G^[4] g := by
    calc G ((3 * d + 1) * (g + 1)) ≤ G (G^[2] g) := hG.1 hg'
      _ = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
      _ ≤ G^[4] g := powLeMul_15 hG (by norm_num) g
  have hE : 1 + 2 * d + (d + 2) ^ 4 ≤ (g + 2) ^ 8 := by
    have a1 : (d + 2) ^ 4 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a2 : 16 ≤ (g + 2) ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a3 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by omega) _
    have a4Impl : (g + 2) ^ 8 = (g + 2) ^ 4 * (g + 2) ^ 4 := by ring
    rw [a4Impl]
    nlinarith
  have hK : 2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤ G^[4] g := by
    calc _ ≤ 2 ^ (1 + 2 * d + (d + 2) ^ 4) := powBoundInProof_1484 d
      _ ≤ 2 ^ (G^[3] g) := Nat.pow_le_pow_right (by omega) (hE.trans h3)
      _ ≤ G (G^[3] g) := powBoundInProof_981 hG _
      _ = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  calc 2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d)
        = G ((3 * d + 1) * (g + 1)) *
            (2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d)) := by
          ring
    _ ≤ G^[4] g * G^[4] g := Nat.mul_le_mul hFInProof hK
    _ ≤ G (G^[4] g) := mulBoundInProof_293 hG _
    _ = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
    _ ≤ G^[99] g := powLeMul_15 hG (by norm_num) g
    _ ≤ G' g := hL g

theorem expIdentityBound_10 {G G' : ℕ → ℕ} (hG : ValuationCondition G) (hL : ∀ b, G^[99] b ≤ G' b) (d g : ℕ)
    (torsionPoints : d ≤ g) :
    2 * (G ((3 * d + 1) * (g + 1)) : ℝ) * (expIdentity d ^ 2 * (3 * expIdentity d) ^ d) ≤ (G' g : ℝ) := by
  have h := logBound_5 hG hL d g torsionPoints
  have e : 2 * (G ((3 * d + 1) * (g + 1)) : ℝ) * (expIdentity d ^ 2 * (3 * expIdentity d) ^ d) =
      ((2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) : ℕ) :
        ℝ) := by
    unfold expIdentity
    push_cast
    ring
  rw [e]
  exact_mod_cast h

end torsionPointsHdisc_2

theorem torsionPointsHdisc_2 : LiftConditionProCondition := by
  intro hS G G' hL hD g d torsionPoints f hf hdisc α hα β hβ q hq hQBound_4
  subst hf
  set n := f.natDegree with hn
  set c0 : ℝ := expIdentity n with matroidInProof_15
  have hc0 : 1 ≤ c0 := by rw [matroidInProof_15]; unfold expIdentity; exact one_le_pow₀ (by norm_num)
  set g' : ℕ := (3 * n + 1) * (g + 1) with hpdegInProof
  have hMaxEqBy_3 : n ≤ g' := by rw [hpdegInProof]; nlinarith
  have hB : NatDegreeDiscrCondition n (1 / ((g' : ℝ) + 1)) (G g' : ℝ) := hD g' n hMaxEqBy_3
  set e : ℝ := 1 / ((g' : ℝ) + 1) with measurableEquivPiFinSuccAbove
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [measurableEquivPiFinSuccAbove, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g' := Nat.cast_nonneg _
    linarith
  have hexpImpl : ((3 * n + 1 : ℕ) : ℝ) * e ≤ 1 / ((g : ℝ) + 1) := by
    rw [measurableEquivPiFinSuccAbove, hpdegInProof, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  set constantZeroImpl : ℝ := (G g' : ℝ) with constantZeroInProof_9
  have hB0 : 1 ≤ constantZeroImpl := by
    rw [constantZeroInProof_9]
    exact_mod_cast (Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 g')
  have hConstantZeroIdentity_3 : 0 < constantZeroImpl := by linarith
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ n with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc0) (one_le_pow₀ (by linarith))
  have hCoefficientNormEqMulPos : 0 < K := by linarith
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨hHpdeg_3, oneLeExpExp, -, hHpdeg_4⟩ := hS n f hfne rfl
  have hS1 : 1 ≤ size f := oneLeSize f hfne
  have hRootSet : ∀ z ∈ f.rootSet ℂ, (q : ℂ) ≠ z := by
    intro z hz hqz
    apply hq
    have h0 := (mem_rootSet.mp hz).2
    rw [← hqz] at h0
    have h1 : aeval ((algebraMap ℚ ℂ) q) f = algebraMap ℚ ℂ (aeval q f) :=
      aeval_algebraMap_apply ℂ q f
    rw [eq_ratCast, h0] at h1
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1.symm
  have hqa := hRootSet α hα
  have hqb := hRootSet β hβ
  have hm : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  set x : ℤ := q.num with hxdef
  set y : ℤ := (q.den : ℤ) with hydef
  have hyR : ((y : ℤ) : ℝ) = (q.den : ℝ) := by simp [hydef]
  have hy0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hy1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hxC : ((x : ℤ) : ℂ) = (q : ℂ) * ((y : ℤ) : ℂ) := by
    have := q.den_nz
    rw [hxdef, hydef, Rat.cast_def]
    push_cast
    field_simp
  have hDenIdentity_10 : ((y : ℤ) : ℂ) = ((q.den : ℝ) : ℂ) := by simp [hydef]
  have hcop : IsCoprime x y := Rat.isCoprime_num_den q
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize n) with hVdef
  have hAevalIdentity_26 : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ n := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize n)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [hydef, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [hxdef, hydef, Rat.num_div_den]
    have heImpl : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, heImpl] at h1
    rw [← hVdef] at h1
    simpa [hydef] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ n = 0 := by rw [← hAevalIdentity_26, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, hAddIdentity_19, hmem⟩ := maxInProof_52.algebraicClosureEqProd f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, p, β', hpdeg, hLeadingCoeffIdentity, hByIdentity_190, hHpdeg_6, hHpdeg_5⟩ :=
    leadingCoeffMvPolynomial hrootsInjective f n x y V αs rfl hAddIdentity_19 hcop hVdef hV0
  have hlowImpl := maxInProof_52.finitePlaceLeInfinitePlace α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 hDenIdentity_10 hxC hQBound_4 hqa hqb
  have hdiff := hHpdeg_5 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at hlowImpl
  have hupImpl := (hB p hpdeg (by rw [hByIdentity_190]; exact hdisc) (β' a) (hHpdeg_6 a) (β' b)
    (hHpdeg_6 b)).1
  have hbal : minDiscr p = minDiscr f := by simp only [minDiscr, hByIdentity_190, hpdeg, hn]
  rw [hbal, hLeadingCoeffIdentity, hByIdentity_190] at hupImpl
  have hDiscrNeMulNeZero : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  have hDiscrIdentity_4 := idealMembershipBound (V * f.discr) hDiscrNeMulNeZero
  have hDiscrIdentity_5 := oneLeIdealMembership (V * f.discr)
  have hqnImpl : ‖(q : ℂ)‖ ≤ 3 * c0 * size f := by
    have h1 := oneLeExpExp α hα
    have h2 := oneLeExpExp β hβ
    have h3 : ‖(q : ℂ)‖ ≤ ‖α‖ + ‖α - q‖ := by
      calc ‖(q : ℂ)‖ = ‖α - (α - q)‖ := by ring_nf
        _ ≤ ‖α‖ + ‖α - q‖ := norm_sub_le _ _
    have h4 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le _ _
    linarith
  have hxR : |((x : ℤ) : ℝ)| ≤ 3 * c0 * (size f * q.den) := by
    have h := congrArg norm hxC
    rw [norm_mul, Complex.norm_intCast, hDenIdentity_10, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right hqnImpl hy0.le]
  have hHpdeg_2 := hHpdeg_4 x y
  rw [← hVdef, hyR] at hHpdeg_2
  have hVD := maxInProof_52.logHeightLeFinrank_3 c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) n
    hc0 hS1 hy1 hxR hHpdeg_2 hHpdeg_3
  have hIdealMembershipEqDiscr_2 : idealMembership (V * f.discr) ≤ K * (size f * q.den) ^ (3 * n + 1) := by
    calc idealMembership (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := hDiscrIdentity_4
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := hVD
  set T := size f * (q.den : ℝ) with hTdef
  have coefficientNormInProof : 1 ≤ T := by nlinarith
  have hpowImpl : idealMembership (V * f.discr) ^ e ≤ K * T ^ (1 / ((g : ℝ) + 1)) := by
    calc idealMembership (V * f.discr) ^ e ≤ (K * T ^ (3 * n + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) hIdealMembershipEqDiscr_2 he.le
      _ = K ^ e * T ^ (((3 * n + 1 : ℕ) : ℝ) * e) := by
          rw [Real.mul_rpow hCoefficientNormEqMulPos.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
      _ ≤ K * T ^ (1 / ((g : ℝ) + 1)) :=
          mul_le_mul (Real.rpow_le_self_of_one_le hK1 he1)
            (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hexpImpl) (by positivity) hCoefficientNormEqMulPos.le
  have hMinDiscrEqBy : 0 < minDiscr f := by
    unfold minDiscr
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (oneLeIdealMembership f.discr))
      (Real.rpow_pos_of_pos hD0 _))
  have hTe : 0 < T ^ (1 / ((g : ℝ) + 1)) := Real.rpow_pos_of_pos (by linarith) _
  have hP : ‖β' a - β' b‖ ≤ constantZeroImpl * minDiscr f * (K * T ^ (1 / ((g : ℝ) + 1))) := by
    calc ‖β' a - β' b‖ ≤ constantZeroImpl * minDiscr f * idealMembership (V * f.discr) ^ e := hupImpl
      _ ≤ constantZeroImpl * minDiscr f * (K * T ^ (1 / ((g : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hpowImpl (mul_pos hConstantZeroIdentity_3 hMinDiscrEqBy).le
  have h2 := hlowImpl.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  have hC : 2 * constantZeroImpl * K ≤ (G' g : ℝ) := torsionPointsHdisc_2.expIdentityBound_10 hL.1 hL.2 n g torsionPoints
  have hCPos : 0 < 2 * constantZeroImpl * K := by positivity
  rw [div_le_iff₀ (mul_pos (mul_pos hMinDiscrEqBy (pow_pos hy0 2)) hTe)]
  calc (G' g : ℝ)⁻¹ ≤ (2 * constantZeroImpl * K)⁻¹ := inv_anti₀ hCPos hC
    _ ≤ ‖α - q‖ * (minDiscr f * (q.den : ℝ) ^ 2 * T ^ (1 / ((g : ℝ) + 1))) := by
      rw [inv_eq_one_div, div_le_iff₀ hCPos]
      exact h2.trans_eq (by ring)

end Arithmetic.MilnorWood.TupleHeightInequality
