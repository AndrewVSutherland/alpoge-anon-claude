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

lemma powLeExpIdentity (d : ℕ) : ((d : ℝ) + 1) ^ (d + 1) ≤ expIdentity d := by
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : (d + 1) ^ (d + 1) ≤ 2 ^ (d + 2) ^ 3 :=
    calc (d + 1) ^ (d + 1) ≤ (2 ^ d) ^ (d + 1) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (d * (d + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (d + 2) ^ 3 := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc d * (d + 1) ≤ (d + 2) * (d + 2) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (d + 2) * (d + 2) * (d + 2) := Nat.le_mul_of_pos_right _ (by omega)
          _ = (d + 2) ^ 3 := by ring
  unfold expIdentity
  exact_mod_cast h2

theorem mvPolynomialAeval_39 : MvPolynomialIsHomogeneousCondition_39 := by
  intro d G L hG hsq hL
  set p : ℤ[X] := MvPolynomial.aeval ![X, (1 : ℤ[X])] G with hSpanIdentity
  have resInProof_17 : p.homogenize d = G := homogenize_eq_of_isHomogeneous hG hSpanIdentity.symm
  have hpd : p.natDegree ≤ d := by
    have := totalDegreeSum.mvPolynomialLeD p d
    rwa [resInProof_17, ← hSpanIdentity] at this
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, homogenize_zero] at resInProof_17
    rw [← resInProof_17, map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨t, htd, ht⟩ := totalDegreeSum.rangeNeZero_2 hp0 hpd
  have hfc : (totalDegreeSum.rangeCoeff_13 p d (t : ℤ)).coeff d ≠ 0 := by
    rw [totalDegreeSum.rangeCoeffEqRange]
    exact ht
  have hfd := natDegree_eq_of_le_of_coeff_ne_zero (totalDegreeSum.rangeCoeffLeD p d t) hfc
  have rEqZero : totalDegreeSum.rangeCoeff_13 p d (t : ℤ) ≠ 0 := fun h => hfc (by rw [h, coeff_zero])
  have hSquarefreeEqBy_3 : Squarefree ((totalDegreeSum.rangeCoeff_13 p d (t : ℤ)).map (Int.castRingHom ℚ)) := by
    rw [totalDegreeSum.rangeCoeffIdentity_10]
    refine totalDegreeSum.squarefreeRangeCoeff (natDegree_map_le.trans hpd) ?_ ?_
    · rw [← totalDegreeSum.rangeCoeffIdentity_10,
        natDegree_map_eq_of_injective (RingHom.injective_int _), hfd]
    · rw [homogenize_map, resInProof_17]
      exact hsq
  have hLp : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L := by
    intro i hi
    have := hL (Finsupp.single 0 i + Finsupp.single 1 (d - i))
    rw [← resInProof_17, coeff_homogenize, if_pos (by simp; omega)] at this
    simpa using this
  have hL0Impl : 0 ≤ L := (abs_nonneg _).trans (hLp 0 (Nat.zero_le _))
  have hc : ((d : ℝ) + 1) ^ (d + 1) * L ≤ expIdentity d * L :=
    mul_le_mul_of_nonneg_right (powLeExpIdentity d) hL0Impl
  refine ⟨totalDegreeSum.rangeCoeff_13 p d t, t, htd, rEqZero, hfd,
    totalDegreeSum.discrNeZero hSquarefreeEqBy_3, le_trans ?_ hc, ?_⟩
  · unfold size
    rcases (totalDegreeSum.rangeCoeff_13 p d (t : ℤ)).support.eq_empty_or_nonempty with he | hNeInProof
    · have h0 : (0 : ℝ) ≤ ((d : ℝ) + 1) ^ (d + 1) * L := mul_nonneg (by positivity) hL0Impl
      rw [he]
      simpa using h0
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ hNeInProof
        (fun i => ((totalDegreeSum.rangeCoeff_13 p d (t : ℤ)).coeff i).natAbs)
      rw [hk, Nat.cast_natAbs, Int.cast_abs]
      exact totalDegreeSum.coeffLePow_3 p d t htd L hLp k
  · intro x y
    rw [totalDegreeSum.rangeCoeffEqMvPolynomial, totalDegreeSum.mvPolynomialIdentity_257 hpd, resInProof_17]

end Arithmetic.MilnorWood.TupleHeightInequality
