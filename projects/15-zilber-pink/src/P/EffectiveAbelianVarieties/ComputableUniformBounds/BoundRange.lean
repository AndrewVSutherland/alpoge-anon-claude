import P.EffectiveAbelianVarieties.ComputableUniformBounds.Tangent
import P.EffectiveAbelianVarieties.RiemannForms.ComputablePredComputable

namespace ExplicitAbelianVarieties

theorem boundRange_2 {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) (bound : ComputableCondition_22) (kernel : MvPolynomialMatrixCondition_2)
    (mvPolynomialDistinct : NumberFieldValuationIdentity) (dense : MatrixMvPolynomialCondition_6) (equations : EvalMvPolynomialCondition k) (algebraicIndependentGtIdeal : PrimeCharPCondition) : CMFieldPropertiesRangeSumCondition := by
  intro e C algebraicIndependentIdentity
  obtain ⟨N, c, hN, hc, h⟩ := bound
  obtain ⟨m, r, hm, hd⟩ := algebraicIndependentGtIdeal e k
  have main : ComputableCondition_2 (fun g => N g * (m g (N g) + 1)) fun g d =>
      r g (N g) * (c g (N g * (m g (N g) + 1)) + 1) * d + ((List.range (r g (N g))).map fun n => C n d).sum := fun g =>
    have ⟨a, b, i, t⟩ := h g
    have z := mul_ne_zero a (m g (N g)).succ_ne_zero
    ⟨z, b.mul_right _, hd C algebraicIndependentIdentity kernel mvPolynomialDistinct dense equations g _ _ a
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans b)) i (t _ z (dvd_mul_right _ _))⟩
  refine ⟨⟨_, _, main, fun hC g => ?_⟩, fun he hC => ?_⟩
  · exact ComputableAlgebraicNumbers.affineHeightIdeal.add (by fun_prop) (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtSum (ComputableAlgebraicNumbers.affineHeightIdeal.map (by fun_prop) (hC.comp .snd .fst)))
  · obtain ⟨cm, cr⟩ := hm he hk
    have countableMvPolynomial : Computable fun g => N g * (m g (N g) + 1) := ComputableAlgebraicNumbers.affineHeightIdeal.mul hN (ComputableAlgebraicNumbers.affineHeightIdeal.add (cm.comp .id hN) (.const 1))
    have matrixInProof_11 : Computable fun x : ℕ × ℕ => r x.1 (N x.1) := (cr.comp .id hN).comp .fst
    refine ⟨_, _, countableMvPolynomial, ?_, main⟩
    exact ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.mul matrixInProof_11 (ComputableAlgebraicNumbers.affineHeightIdeal.add ((hc.comp .id countableMvPolynomial).comp .fst) (.const 1))) .snd)
      (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtSum (ComputableAlgebraicNumbers.affineHeightIdeal.map (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtRange matrixInProof_11) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end ExplicitAbelianVarieties
