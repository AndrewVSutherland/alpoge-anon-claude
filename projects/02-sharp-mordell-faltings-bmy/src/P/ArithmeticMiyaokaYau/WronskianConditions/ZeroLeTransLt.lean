import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem zeroLeTransLt : ArithmeticLocCondition_8 := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs e l n s hO h
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have n1 := (hE _ e.2).1
  have cbImpl : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt ((hc e).idealMembership.2 n1)).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp cbImpl
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have hV := (hc e).verts
  have z1Impl : (C e).m (C e).z = 1 := (hc e).coord ▸ (hc e).mid.1.oneIdentity_21
  have z0 : (C e).z ≠ 0 := fun h => by simp [h] at z1Impl
  have existsIsUnitFactorial : M.gen X e.1 = (C e).z / X.D (C e).z := by
    rw [EtaleCoordinates.gen, if_pos n1, (hc e).coord, div_eq_inv_mul (M.par e.1) (algebraMap Ω F _), ← map_inv₀,
      ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def, Algebra.smul_def,
      mul_div_mul_left _ _ ((map_ne_zero _).mpr (inv_ne_zero c0))]
  obtain ⟨κ, k1Impl, k2Impl, k3⟩ : ∃ κ, (M.isIntegralAdjoin I sp p).gen X (S.placeInlInr C e l) = M.gen X e.1 * κ ∧ (C e).m κ = 1 ∧
      ((C e).pt l).valuationIdentity ((C e).red κ) = 0 := by
    have r1 : (C e).red 1 = 1 := hV.redEqOne ()
    have g1 : ∀ γ ∈ I.topPos.rangeBound, (M.isIntegralAdjoin I sp p).gen X γ = p γ / X.D (p γ) := fun γ h =>
      congrArg (· / _) (if_pos h)
    have g2 : ∀ γ ∉ I.topPos.rangeBound, (M.isIntegralAdjoin I sp p).gen X γ = 1 / X.D (p γ) := fun γ h => congrArg (· / _) (if_neg h)
    rw [existsIsUnitFactorial]
    rcases l with _ | l
    · refine ⟨-1, ?_, by simp, ?_⟩
      · refine (g1 _ ((hs.nodes.2 e _).mpr (.inl rfl))).trans ?_
        rw [hs.inf, X.D.leibniz_inv, smul_eq_mul]
        by_cases h : X.D (C e).z = 0
        · simp [h]
        · field_simp
      · rw [show (C e).red (-1) = -(C e).red 1 from hV.redIdentity_7 (i := ()) (by simp), r1, PlaceImpl.valuationIdentityEqZero_5 _ hC.unfoldVAdd]
    by_cases h : l = 0
    · refine ⟨1, ?_, by simp, by rw [r1, PlaceImpl.valuationIdentityIffExp _ hC.unfoldVAdd]⟩
      refine (g1 _ ((hs.nodes.2 e _).mpr (.inr (by rw [h])))).trans ?_
      rw [hs.fin, h]
      simp
    · refine ⟨(C e).z⁻¹, ?_, by simp [z1Impl], ?_⟩
      · refine (g2 _ fun h' => by simpa [h] using (hs.nodes.2 e _).mp h').trans ?_
        rw [hs.fin, map_sub, X.D.map_algebraMap, sub_zero]
        field_simp
      · have := (C e).line.fin l 0
        rw [if_neg h, map_zero, sub_zero] at this
        rw [show (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ from hV.redIdentity_2 (i := ()) z1Impl,
          PlaceImpl.orderIdentity _ hC.unfoldVAdd ((hV.redIff (i := ()) z1Impl.le).mp z1Impl),
          show (C e).scaleInProof.red () (C e).z = (C e).X.x from (hV.frame ()).2, this, neg_zero]
  have m1 := (hc e).mid.2 _ hO
  have prodEqMul := (T.integerInProof_11 L Ω F t₀ hB X b S M hM e.1 _ _ c0 (hc e).idealMembership (hc e).mid).1 _ hO
  have maxLeMaxRightMap := ((hV.polynomialIdentityIffCoeff (i := ()) m1 ((hV.ext () _).trans_le (b.algebraMapLeOne_2 _))).mpr prodEqMul).trans
    (hV.polynomialIdentityEqAlgebraMap () _)
  have modelInProof : (C e).m (κ ^ n) ≤ 1 := by simp [k2Impl]
  have mvPolynomialInProof : (C e).red κ ≠ 0 := (hV.redIff (i := ()) k2Impl.le).mp k2Impl
  have sizeInProof : (C e).red (s * (M.gen X e.1 * κ) ^ n) =
      algebraMap L (C e).K (e.1.2.val (idealIdentity_6 X M n e.1 s)) * (C e).red κ ^ n := by
    rw [mul_pow, ← mul_assoc]
    exact (hV.polynomialIdentityIdentity () _ _ m1 modelInProof).trans (congrArg₂ (· * ·) maxLeMaxRightMap (hV.redIdentity_4 (i := ()) k2Impl.le n))
  change ((C e).pt l).val ((C e).red (s * (M.isIntegralAdjoin I sp p).gen X (S.placeInlInr C e l) ^ n)) ≠ 0
  have starIdentitySubEqAddNeg : ((C e).pt l).valuationIdentity (algebraMap L (C e).K (e.1.2.val (idealIdentity_6 X M n e.1 s)) * (C e).red κ ^ n) = 0 := by
    rw [PlaceImpl.valuationIdentityIdentity_7 _ hC.unfoldVAdd hC.ratFunc h, PlaceImpl.orderIdentity_3 _ hC.unfoldVAdd mvPolynomialInProof, k3, mul_zero]
  rw [k1Impl, sizeInProof]
  exact (PlaceImpl.valuationIdentityIff_2 _ hC (mul_ne_zero ((map_ne_zero _).mpr h) (pow_ne_zero _ mvPolynomialInProof)) (.inr starIdentitySubEqAddNeg.ge)).mpr starIdentitySubEqAddNeg

end Arithmetic.Parshin.Loc
