import P.DiophantineApplications.TwoAdicOcticApproximation.AddSubgroupLamVal
import P.DiophantineApplications.TwoAdicOcticApproximation.TermT2

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem haveIComapIdentity_3 : ProConditionAvoidsCentersCondition_2 := by
  rintro - K F _ _ _ _ _ _ D a la h2 hR ⟨u, c, hu, u0, u1, c1, hAddEqBy⟩ ⟨d1, d2⟩
  haveI := hR.comapIdentity_2
  obtain ⟨C, hx, hz, -⟩ := hR.basicInProof h2
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  obtain ⟨m, cm, hm⟩ := (addSubgroupLam.contDiffAtEqFderiv_2 2 : addSubgroupLam (2 : subringInProof_32 K (a 1))).pNeNatDegree four_pos
  have nm : mvPolynomialInProof_3 (1 / 4) = pairedWronskianRatio m := (pow_left_inj₀ (mPos_2 _).le (isOfFinOrderLeSpan _) four_ne_zero).1 (by
    rw [mvPolynomialEqPow_2 _ 4 1 (by norm_num), ← primrecSuccNonneg_2, hm, C.n2Impl, pow_one])
  obtain ⟨k, algebraMapIdentity_6, mulIdentity_16⟩ := cm.val
  rw [nm, mulIdentity_16, siImpl, ← hz] at d1
  rw [nm, mulIdentity_16, indepConditionFlow, ← hx] at d2
  replace d1 : pairedWronskianRatio (C.z - 1) ≤ pairedWronskianRatio m := d1.isUnitIffEval.trans mulIdentity_16.ge
  replace d2 : pairedWronskianRatio (C.x - sumIffAeval K (a 1)) ≤ pairedWronskianRatio m := d2.isUnitIffEval.trans mulIdentity_16.ge
  obtain ⟨s, hs, -, valuationLtIsAlgebraic⟩ := cm.mulIdentity_10 d1
  obtain ⟨r, hr, -, grImpl⟩ := cm.mulIdentity_10 d2
  replace valuationLtIsAlgebraic := valuationLtIsAlgebraic 1 (by gg)
  replace grImpl := grImpl 1 (by gg)
  have N : matrixInProof_2 C m 1 s (r - s) :=
    ⟨cm, addSubgroupLam.ackMembership, valuationLtIsAlgebraic, by gg, by linear_combination hs, by linear_combination hr, by linear_combination -hm⟩
  have h1 := N.aevalIdentity_8 grImpl
  have p0 : 0 < ‖k‖ := (nonnegativePos N.valueNeZero_2).trans_eq mulIdentity_16
  have mvPolynomialInProof : algebraMap K F k ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
  have submoduleInProof_54 : ∀ x : K, u (algebraMap K F x) ≤ 1 := fun x => by simpa using placeMax.c (t := a 1) x u hu
  have e1 : a 0 - a 1 = algebraMap K F k * r := by rw [← hx, ← algebraMapIdentity_6]; exact congrArg Subtype.val hr
  have h3 : u (r - algebraMap K F (-c / k)) < 1 := by
    have := mul_lt_one_of_lt_of_le (u.map_sub_lt u0 u1) (submoduleInProof_54 k⁻¹)
    rw [← map_mul] at this
    convert this using 2
    rw [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -e1
  have h4 : u ((r : F) ^ 2 + r * a 1 - algebraMap K F (-c / k * (-c / k + c))) < 1 := by
    have b1Impl : u (r : F) ≤ 1 := by simpa using u.map_add_le h3.le (submoduleInProof_54 (-c / k))
    have b2Impl := mul_lt_one_of_lt_of_le h3 (u.map_add_le (u.map_add_le b1Impl (submoduleInProof_54 (-c / k))) (submoduleInProof_54 c))
    have b3Impl := mul_lt_one_of_lt_of_le u1 b1Impl
    rw [← map_mul] at b2Impl b3Impl
    convert u.map_add_lt b2Impl b3Impl using 2
    rw [map_mul, map_add]; ring
  have g2 : subgroupEquiv 2 (r ^ 2 + r * sumIffAeval K (a 1)) := by gg
  have h5 := (C.spec.val 2 _ _ u c _ g2 (isOfFinOrderLeSpan _) (sqrtBoundLeRfl le_rfl) hu u1 hAddEqBy h4).trans_lt h1
  have k1Impl : ‖k‖ < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by rw [← mulIdentity_16, ← primrecSuccNonneg_2, hm, C.n2Impl]; norm_num)
  have b1Impl : 1 ≤ ‖c / k‖ := by rw [norm_div, one_le_div p0, ← mulIdentity_16, ← nm]; exact c1
  have b2Impl : 1 ≤ ‖1 - k‖ := le_of_not_gt fun b => by
    have := IsUltrametricDist.norm_add_le_max (1 - k) k
    rw [sub_add_cancel, norm_one] at this
    exact this.not_gt (max_lt b k1Impl)
  rw [show -c / k * (-c / k + c) = c / k * (c / k * (1 - k)) by
    have := norm_pos_iff.1 p0
    field_simp; ring, norm_mul, norm_mul] at h5
  exact h5.not_ge (one_le_mul_of_one_le_of_one_le b1Impl (one_le_mul_of_one_le_of_one_le b1Impl b2Impl))

end Arithmetic.TwoAdicEighthPowers
