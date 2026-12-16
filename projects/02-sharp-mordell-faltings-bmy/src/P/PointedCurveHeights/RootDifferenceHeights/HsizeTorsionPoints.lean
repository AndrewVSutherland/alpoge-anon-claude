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

namespace hsizeTorsionPoints

theorem expIdentityBound_11 (G G' : ℕ → ℕ) (hL : Lift G G') {g d : ℕ} (torsionPoints : d ≤ g)
    (hd : 3 ≤ d) :
    expIdentity d * expIdentity d ^ (d - 2) * (G g : ℝ) ≤ G' g := by
  obtain ⟨⟨hmono, hValueNonneg_35⟩, hlift⟩ := hL
  have hinf : ∀ b, b ≤ G b := fun b =>
    le_trans (le_trans (by omega : b ≤ b + 2) (Nat.le_self_pow (by omega) (b + 2))) (hValueNonneg_35 b)
  have h2 : G (G g) ≤ G' g := by
    have hm := hmono.monotone_iterate_of_le_map (hinf g)
    have hPowIdentity_615 : G^[2] g ≤ G^[99] g := hm (by norm_num)
    exact le_trans hPowIdentity_615 (hlift g)
  set a := G g with hAEqAdd_2
  have ha : (g + 2) ^ (g + 2) ≤ a := hValueNonneg_35 g
  have hexpImpl : (d + 2) ^ 3 * (d - 1) ≤ a + 1 :=
    calc (d + 2) ^ 3 * (d - 1) ≤ (d + 2) ^ 3 * (d + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a + 1 := le_trans ha (Nat.le_succ a)
  have hnatImpl : 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ G' g :=
    calc 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ 2 ^ (a + 1) * (a + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hexpImpl) (by omega)
      _ ≤ (a + 2) ^ (a + 1) * (a + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 2) ^ (a + 2) := by ring
      _ ≤ G a := hValueNonneg_35 a
      _ ≤ G' g := h2
  have hRealEqTrue : expIdentity d * expIdentity d ^ (d - 2) = (2 : ℝ) ^ ((d + 2) ^ 3 * (d - 1)) := by
    unfold expIdentity
    rw [← pow_succ', ← pow_mul, show d - 2 + 1 = d - 1 by omega]
  rw [hRealEqTrue]
  exact_mod_cast hnatImpl

end hsizeTorsionPoints

open hsizeTorsionPoints in
theorem hsizeTorsionPoints : LiftConditionCurvesCondition_2 := by
  intro hsize hMulBoundIdentity_9 G G' hL hw g d torsionPoints hd f hf hD x y V hxy hV hV0
  have hw' := hw g d torsionPoints
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := Arithmetic.MilnorWood.CoversAndRothBounds.discrHsize.algebraicClosureEqProd f d hf
  obtain ⟨hMvPolynomial_6, p, β, hg, hgl, hDiscrEqOne, hβ, hPowEqLeSelfPow_11⟩ :=
    Arithmetic.MilnorWood.CoversAndRothBounds.leadingCoeffMvPolynomial Arithmetic.MilnorWood.CoversAndRothBounds.hrootsInjective
      f d x y V α hf hα hxy hV hV0
  have hNeInProof : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [hMvPolynomial_6, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := hMulBoundIdentity_9 d (by omega) α x y hNeInProof
  obtain ⟨-, hdisc⟩ := Arithmetic.MilnorWood.CoversAndRothBounds.hrootsInjective ℤ ℂ f d α rEqZero hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with hPdef
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, hPdef]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨-, -, hM, -⟩ := hsize d f rEqZero hf
  have hM' := hM α hα
  have hDiscrDistinct_2 : p.discr ≠ 0 := hDiscrEqOne ▸ hD
  have hdiam := (hw' p hg hDiscrDistinct_2 (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, hDiscrEqOne] at hdiam
  rw [← hPowEqLeSelfPow_11 a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm hMvPolynomial_6
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have hminImpl : min |(f.discr : ℝ)| (idealMembership f.discr * s) = s * min (idealMembership f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← hsdef, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (idealMembership _) s]
  rw [hminImpl] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set submoduleInProof_31 := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set BtImpl := ‖β a - β b‖
  set ε : ℝ := 1 / ((g : ℝ) + 1) with univErase_21
  set constantZeroImpl : ℝ := expIdentity d * expIdentity d ^ (d - 2) * (G g : ℝ) with hB0
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ submoduleInProof_31 := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have toIntegerInProof : 0 ≤ expIdentity d := by unfold expIdentity; positivity
  have hd1Impl : d - 1 = (d - 2) + 1 := by omega
  have hSizeEqCastNonneg : 0 ≤ MilnorWood.size f := Nat.cast_nonneg _
  have key : s * H ^ (d - 2) ≤ s * (constantZeroImpl * idealMembership V * min (idealMembership f.discr) s *
      MilnorWood.size f ^ (d - 2) * idealMembership (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (expIdentity d * submoduleInProof_31 ^ (d - 2) * Lp * BtImpl) := by gcongr
      _ = expIdentity d * (A * submoduleInProof_31) ^ (d - 2) * ((A * Lp) * BtImpl) := by rw [hd1Impl]; ring
      _ ≤ expIdentity d * (expIdentity d * MilnorWood.size f) ^ (d - 2) * (|(V : ℝ)| * BtImpl) := by
          rw [← hVn]; gcongr
      _ ≤ expIdentity d * (expIdentity d * MilnorWood.size f) ^ (d - 2) *
          ((G g : ℝ) * idealMembership V * (s * min (idealMembership f.discr) s) * idealMembership (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by rw [hB0]; ring
  have hfin := le_of_mul_le_mul_left key hs0
  have hradImpl : ∀ m : ℤ, 0 ≤ idealMembership m := fun m => Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
  have hR : 0 ≤ idealMembership V * min (idealMembership f.discr) s * MilnorWood.size f ^ (d - 2) *
      idealMembership (V * f.discr) ^ ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (hradImpl V) (le_min (hradImpl _) hs0.le))
      (pow_nonneg hSizeEqCastNonneg _)) (Real.rpow_nonneg (hradImpl _) _)
  calc H ^ (d - 2) ≤ constantZeroImpl * (idealMembership V * min (idealMembership f.discr) s * MilnorWood.size f ^ (d - 2) *
        idealMembership (V * f.discr) ^ ε) := hfin.trans_eq (by ring)
    _ ≤ (G' g : ℝ) * (idealMembership V * min (idealMembership f.discr) s * MilnorWood.size f ^ (d - 2) *
        idealMembership (V * f.discr) ^ ε) := mul_le_mul_of_nonneg_right (expIdentityBound_11 G G' hL torsionPoints hd) hR
    _ = _ := by ring

end Arithmetic.MilnorWood.TupleHeightInequality
