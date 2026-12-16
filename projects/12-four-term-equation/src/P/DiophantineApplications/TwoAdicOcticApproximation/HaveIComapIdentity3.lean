import P.DiophantineApplications.TwoAdicOcticApproximation.K1SubPos
import P.DiophantineApplications.TwoAdicOcticApproximation.TermT3
import P.DiophantineApplications.TwoAdicOcticApproximation.HBLevelSeven

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem haveIComapIdentity_2 : LatticeIndexCardCarrierCoordinate := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, -⟩ ⟨⟨k₁, x₁, q1Impl, q2Impl, q3Impl⟩, k₂, x₂, q4Impl, q5, q6⟩
  haveI := hR.comapIdentity_2
  obtain ⟨C, hx, hz, -⟩ := hR.basicInProof h2
  have two : ((2 : subringInProof_32 K (a 1)) : F) = 2 := map_ofNat (subringInProof_32 K (a 1)).subtype 2
  have rtImpl : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c ∧
      pairedWronskianRatio g = ‖c‖ ∧ pairedWronskianRatio (g ^ n) = pairedWronskianRatio (2 : subringInProof_32 K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ : ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c ∧ pairedWronskianRatio g = ‖c‖ :=
      ⟨toSubringInProof c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
        (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num)))), toSubringInProof_4 _ _, rfl, nonnegativeEqNorm _ _⟩
    refine ⟨g, a1, a2, a3, nonnegativeIdentity_2 ?_⟩
    rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.n2Impl]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact ⟨toSubringInProof c (this.trans (max_le h.le le_rfl)), toSubringInProof_4 _ _, rfl⟩
  obtain ⟨ω, finiteIndexInProof_32, hω⟩ := (addSubgroupLam.contDiffAtEqFderiv_2 2 : addSubgroupLam (2 : subringInProof_32 K (a 1))).pNeNatDegree (n := 16) (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, w = ω ^ 2 := ⟨_, rfl⟩
  have padicIntDistinct : addSubgroupLam w := hw ▸ finiteIndexInProof_32.pow 2
  have mulIdentity_213 : w ^ 8 = 2 := by rw [hw, ← hω]; ring
  have finsuppStrictBound : w ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using mulIdentity_213.symm)
  have hLogEqBy_40 : max (mvPolynomialInProof_3 (7 / 4)) 0 = pairedWronskianRatio (w ^ 14) := by
    rw [max_eq_left (mPos_2 _).le, hw, ← pow_mul, primrecSuccNonneg_2,
      intCard (isOfFinOrderLeSpan _) (by rw [← primrecSuccNonneg_2, hω, C.n2Impl]) (7 / 4) (2 * 14) (by norm_num)]
  have fr : ∀ {g : subringInProof_32 K (a 1)}, addSubgroupLam g → pairedWronskianRatio (g ^ 4) = pairedWronskianRatio (2 : subringInProof_32 K (a 1)) → ∃ p, addSubgroupLam p ∧ g = w ^ 2 * p ∧ pairedWronskianRatio p = 1 :=
    fun {g} cg h => by
      have e : pairedWronskianRatio (g ^ 4) = pairedWronskianRatio ((w ^ 2) ^ 4) := h.trans (congrArg pairedWronskianRatio (by linear_combination -mulIdentity_213))
      have e' := nonnegativeBound_2 four_ne_zero e.ge
      obtain ⟨p, rfl, cp, -⟩ := (padicIntDistinct.pow 2).mulIdentity_10 (nonnegativeBound_2 four_ne_zero e.le)
      exact ⟨p, cp cg, rfl, le_antisymm (succGt _) (le_of_not_gt fun b => e'.not_gt ((padicIntDistinct.pow 2).valuationStrictBound_2 (pow_ne_zero 2 finsuppStrictBound) b))⟩
  obtain ⟨μ, twoInProof, specOfHom, hZDistinct_2, modelInProof_4⟩ := rtImpl v 8 (by norm_num) v1
  replace modelInProof_4 := modelInProof_4.trans (congrArg pairedWronskianRatio mulIdentity_213.symm)
  have modelInProof_5 : pairedWronskianRatio μ = pairedWronskianRatio w := le_antisymm (nonnegativeBound_2 (by norm_num) modelInProof_4.le) (nonnegativeBound_2 (by norm_num) modelInProof_4.ge)
  have p0 : 0 < pairedWronskianRatio μ := (nonnegativePos finsuppStrictBound).trans_eq modelInProof_5.symm
  have hμ : pairedWronskianRatio μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← primrecSuccNonneg_2, modelInProof_4, mulIdentity_213, C.n2Impl]; norm_num)
  rw [← hZDistinct_2, ← specOfHom, siImpl, ← hz] at v2
  rw [← hZDistinct_2, ← specOfHom, indepConditionFlow, ← hx] at v3
  replace v2 : pairedWronskianRatio (C.z - 1 - μ * (1 + sumIffAeval K (a 1))) < pairedWronskianRatio μ := v2.isUnitIffEval h2 p0
  replace v3 : pairedWronskianRatio (C.x - sumIffAeval K (a 1) - μ * (1 + sumIffAeval K (a 1))) < pairedWronskianRatio μ := v3.isUnitIffEval h2 p0
  have m1 : pairedWronskianRatio (C.z - 1) ≤ pairedWronskianRatio μ := (congrArg pairedWronskianRatio (by ring)).trans_le (addGt_3 v2.le (nonnegativeBound μ (1 + sumIffAeval K (a 1))))
  have prodEqMul : pairedWronskianRatio (C.x - sumIffAeval K (a 1)) ≤ pairedWronskianRatio μ := (congrArg pairedWronskianRatio (by ring)).trans_le (addGt_3 v3.le (nonnegativeBound μ (1 + sumIffAeval K (a 1))))
  obtain ⟨b, hb, -⟩ := twoInProof.mulIdentity_10 m1
  obtain ⟨b', hb', -⟩ := twoInProof.mulIdentity_10 prodEqMul
  obtain ⟨K₁, c1, e1⟩ := un k₁ q1Impl
  obtain ⟨K₂, c3Impl, e2⟩ := un k₂ q4Impl
  obtain ⟨X₁, ofNatCond, e3Impl, -, wittVector⟩ := rtImpl x₁ 4 (by norm_num) q2Impl
  obtain ⟨X₂, ofNatCond_2, e4, -, u4⟩ := rtImpl x₂ 4 (by norm_num) q5
  obtain ⟨p, cp, rfl, valuationIdentity_7⟩ := fr ofNatCond wittVector
  obtain ⟨q, isAdicCompleteIdeal, rfl, instValuationSubringMax⟩ := fr ofNatCond_2 u4
  rw [← hx, ← hz, ← e1, ← e3Impl] at q3Impl
  rw [← hx, ← hz, ← e2, ← e4] at q6
  replace q3Impl : pairedWronskianRatio (C.x ^ 2 + K₁ * sumIffAeval K (a 1) ^ 2 - w ^ 2 * p * C.z) ≤ pairedWronskianRatio (w ^ 14) := (q3Impl.maxBound_2 h2).trans_eq hLogEqBy_40
  replace q6 : pairedWronskianRatio (C.z ^ 2 + K₂ * 1 ^ 2 - w ^ 2 * q * (C.x * sumIffAeval K (a 1))) ≤ pairedWronskianRatio (w ^ 14) := (q6.maxBound_2 h2).trans_eq hLogEqBy_40
  obtain ⟨r, hr, -⟩ := (padicIntDistinct.pow 14).mulIdentity_10 q3Impl
  obtain ⟨s, hs, -⟩ := (padicIntDistinct.pow 14).mulIdentity_10 q6
  obtain ⟨z1Impl, z2Impl, al, f1, f2, d1, d2, d3, mulLePow, valuationIdentity_8, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem⟩ := C.fullEqSingle (a := b) (b := b') (s := s) twoInProof
    (by linear_combination hb) (by linear_combination hb')
    (twoInProof.nonnegativeLtOne ((congrArg pairedWronskianRatio (by linear_combination -hb)).trans_lt v2))
    (twoInProof.nonnegativeLtOne ((congrArg pairedWronskianRatio (by linear_combination -hb')).trans_lt v3)) padicIntDistinct mulIdentity_213 modelInProof_5 cp isAdicCompleteIdeal c1 c3Impl valuationIdentity_7 instValuationSubringMax hr
    (by linear_combination hs)
  obtain ⟨y1Impl, y2, -, -, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := htdefLeTrans C d1 d2 d3 mulLePow valuationIdentity_8 g1 g2 continuousLinearMapInProof (prodEqMul.trans_lt hμ) (m1.trans_lt hμ) subgroupInProof_2 decayLog liftExistsNatGe impLieMem
  refine boxCondition_11 a hR.1.one y1Impl y2 al (congrArg Subtype.val j1Impl) (congrArg Subtype.val j2Impl)
    ((congrArg Subtype.val continuousLinearMapInProof).trans two) ?_ ?_
  · rw [← hx, ← hz]; exact congrArg Subtype.val hValuationSubringGtPowerSeries
  · rw [← hx, ← hz]; exact congrArg Subtype.val hPowerSeriesGt

end Arithmetic.TwoAdicEighthPowers
