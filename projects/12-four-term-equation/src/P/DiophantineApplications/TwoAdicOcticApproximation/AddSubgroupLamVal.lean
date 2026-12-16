import P.DiophantineApplications.TwoAdicOcticApproximation.ChoiceOne
import P.DiophantineApplications.TwoAdicOcticApproximation.TermT4

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem addSubgroupLam.val {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t] {c : subringInProof_32 K t} (h : addSubgroupLam c) :
    ∃ k : K, (c : F) = algebraMap K F k ∧ pairedWronskianRatio c = ‖k‖ := by
  obtain ⟨k, e⟩ := h
  exact ⟨k, e, by rw [pairedWronskianRatio, e, ofRealEqComapIdentity]⟩

theorem oneInProof_2 : One := by
  intro K F _ _ _ _ _ _ D a la h2 hR hG hD
  haveI := hR.comapIdentity_2
  obtain ⟨C, hx, hz, -⟩ := hR.basicInProof h2
  have s1 : siImpl a = (C.z - 1 : subringInProof_32 K (a 1)) := by rw [siImpl, ← hz]; rfl
  have s2 : indepConditionFlow a = (C.x - sumIffAeval K (a 1) : subringInProof_32 K (a 1)) := by rw [indepConditionFlow, ← hx]; rfl
  obtain ⟨μ, twoInProof, hμ⟩ := primrecSuccNonneg_4 (C.z - 1) (C.x - sumIffAeval K (a 1))
  have m1 := (le_max_left _ _).trans hμ.ge
  have prodEqMul := (le_max_right _ _).trans hμ.ge
  have maxLeMaxRightMap : pairedWronskianRatio (2 : subringInProof_32 K (a 1)) < pairedWronskianRatio (μ ^ 4) := by
    rw [C.n2Impl, primrecSuccNonneg_2, ← pow_one (1 / 2 : ℝ), ← mvPolynomialEqPow_2 (1 / 4) 4 1 (by norm_num)]
    refine pow_lt_pow_left₀ (lt_of_not_ge fun b => hD ⟨?_, ?_⟩) (mPos_2 _).le four_ne_zero
    · rw [s1]; exact sqrtBoundLeRfl (m1.trans b)
    · rw [s2]; exact sqrtBoundLeRfl (prodEqMul.trans b)
  obtain ⟨φ, b, δ, N⟩ := C.dNotMemAdjoin twoInProof maxLeMaxRightMap.le m1 prodEqMul
  have twoInProof_2 := N.twoInProof_2
  have hφ : pairedWronskianRatio φ < 1 := by
    have := (twoInProof.pow 4).nonnegativeLtOne ((congrArg pairedWronskianRatio N.two.symm).trans_lt maxLeMaxRightMap)
    rw [primrecSuccNonneg_2] at this
    exact lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rwa [one_pow])
  have z1Impl : C.z - 1 = μ * b := by linear_combination N.hz
  have z2Impl : C.x - sumIffAeval K (a 1) = μ * (b + φ * δ) := by linear_combination N.hx
  rw [z1Impl] at s1 hμ
  rw [z2Impl] at s2 hμ
  obtain ⟨n, cn, hσ, hn⟩ : ∃ n, addSubgroupLam n ∧ pairedWronskianRatio (μ * b - n * (1 + sumIffAeval K (a 1))) < 1 ∧
      (n = 0 ∧ pairedWronskianRatio μ < 1 ∨ pairedWronskianRatio n = 1 ∧ pairedWronskianRatio (1 + n) = 1) := by
    rcases hG with ⟨v, v1, v2, v3, -⟩ | ⟨d1, d2⟩
    · rw [v1, s1] at v3
      refine ⟨toSubringInProof v v1.le, toSubringInProof_4 _ _, v3.isUnitIffEval h2 one_pos, Or.inr ⟨(nonnegativeEqNorm _ _).trans v1, ?_⟩⟩
      have e : pairedWronskianRatio (toSubringInProof v v1.le - 1 : subringInProof_32 K (a 1)) = 1 := by
        rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_one] at v2; exact v2
      refine (nonnegativeIdentity_2 ?_).trans e
      rw [e, show 1 + toSubringInProof v v1.le - (toSubringInProof v v1.le - 1) = (2 : subringInProof_32 K (a 1)) by ring, C.n2Impl]; norm_num
    · rw [s1] at d1
      rw [s2] at d2
      refine ⟨0, addSubgroupLam.aevalIff, ?_, Or.inl ⟨rfl, hμ.trans_lt (max_lt (d1.isUnitIffEval h2 one_pos) (d2.isUnitIffEval h2 one_pos))⟩⟩
      rw [zero_mul, sub_zero]; exact d1.isUnitIffEval h2 one_pos
  obtain ⟨hm, v, c, g, s, comapIffValuation, cc, cg, normedFieldEqNorm, evalIdentity, hs⟩ := N.ackMembership hφ (fun h => (max_lt (twoInProof.valuationStrictBound_2 N.valueNeZero_2 h)
    (twoInProof.valuationStrictBound_2 N.valueNeZero_2 (nonnegativeLtR h ((nonnegativeBound _ _).trans_lt hφ)))).ne hμ.symm) cn hσ hn
  obtain ⟨j, cjImpl, argInProof⟩ := (show addSubgroupLam ((v - φ * (c + g)) * (1 + μ * (v - φ * g))) by cn).pNeNatDegree two_pos
  have hj : pairedWronskianRatio (j ^ 2 - v) < 1 := (congrArg pairedWronskianRatio (by rw [argInProof]; ring)).trans_lt
    (nonnegativeLtR_2 ((nonnegativeBound μ ((v - φ * (c + g)) * (v - φ * g))).trans_lt hm) ((nonnegativeBound φ (c + g)).trans_lt hφ))
  have matrixCons : pairedWronskianRatio j = 1 := by
    have := (nonnegativeIdentity_2 (hj.trans_eq normedFieldEqNorm.symm)).trans normedFieldEqNorm
    rw [primrecSuccNonneg_2] at this
    exact (pow_eq_one_iff_of_nonneg (isOfFinOrderLeSpan _) two_ne_zero).1 this
  obtain ⟨i, condInr, -⟩ := cjImpl.mulIdentity_10 (g := 1) (nonnegativeEqOne.trans matrixCons.symm).le
  have minAnalyticAt : pairedWronskianRatio (v - φ * (c + g)) = 1 := (nonnegativeIdentity_2 (by
    rw [normedFieldEqNorm, sub_sub_cancel_left, nonnegativeIdentity]; exact (nonnegativeBound _ _).trans_lt hφ)).trans normedFieldEqNorm
  have n1 : pairedWronskianRatio (μ * (v - φ * (c + g))) = pairedWronskianRatio μ := by rw [twoInProof.primrecSuccNonneg_3, minAnalyticAt, mul_one]
  have n2Impl : pairedWronskianRatio (μ * φ * j) = pairedWronskianRatio (μ * φ) := by rw [(twoInProof.mul twoInProof_2).primrecSuccNonneg_3, matrixCons, mul_one]
  obtain ⟨α, a1, a2⟩ := (show addSubgroupLam (μ * φ ^ 2) by cn).val
  obtain ⟨v₁, b1Impl, b2Impl⟩ := (show addSubgroupLam (μ * (v - φ * (c + g))) by cn).val
  obtain ⟨v₂, c1, -⟩ := (show addSubgroupLam (μ * (v - φ * g)) by cn).val
  obtain ⟨ρ, d1, d2⟩ := (show addSubgroupLam (μ * φ * j) by cn).val
  have inj := (algebraMap K F).injective
  refine ⟨α, v₁, v₂, ρ, (i * s : subringInProof_32 K (a 1)), inj ?_, ?_, ?_, ?_, inj ?_, ?_, leRflSqrtBound ?_, sqrtBoundLeRfl ?_⟩
  · rw [map_pow, map_ofNat, ← a1]
    exact (congrArg Subtype.val (show (μ * φ ^ 2) ^ 4 = 2 by linear_combination -N.two)).trans
      (map_ofNat (subringInProof_32 K (a 1)).subtype 2)
  · rw [← a2, ← b2Impl, n1]; exact twoInProof.valuationStrictBound_2 N.valueNeZero_2 ((congrArg pairedWronskianRatio (pow_two φ)).trans_lt ((nonnegativeBound _ _).trans_lt hφ))
  · rw [← b2Impl, n1]; exact hm
  · rw [← d2, n2Impl, ← ofRealEqComapIdentity (t := a 1), map_sub, ← b1Impl, ← c1]
    exact (congrArg pairedWronskianRatio (show μ * (v - φ * (c + g)) - μ * (v - φ * g) = μ * φ * -c by ring)).trans_le (nonnegativeBound _ _)
  · rw [map_pow, map_mul, map_mul, map_add, map_one, ← a1, ← b1Impl, ← c1, ← d1]
    exact congrArg Subtype.val (show (μ * φ * j) ^ 2 = μ * φ ^ 2 * (μ * (v - φ * (c + g))) * (1 + μ * (v - φ * g)) by
      linear_combination μ ^ 2 * φ ^ 2 * argInProof)
  · rw [s1, ← b1Impl, ← c1, ← d1]
    exact congrArg Subtype.val (show μ * b = μ * (v - φ * (c + g)) * sumIffAeval K (a 1) + μ * (v - φ * g) + μ * φ * j * (i * s) by
      linear_combination μ * evalIdentity + μ * φ * s * condInr)
  · exact (congrArg pairedWronskianRatio (show (i * s) ^ 2 - sumIffAeval K (a 1) = i ^ 2 * (s ^ 2 - v * sumIffAeval K (a 1) - (j ^ 2 - v) * sumIffAeval K (a 1)) by
      linear_combination -(1 + j * i) * sumIffAeval K (a 1) * condInr)).trans_lt
      ((nonnegativeBound_3 _ _).trans_lt (nonnegativeLtR_2 hs ((nonnegativeBound _ _).trans_lt hj)))
  · rw [s1, s2, ← d2, n2Impl]
    exact (congrArg pairedWronskianRatio (show μ * (b + φ * δ) - μ * b = μ * φ * δ by ring)).trans_le (nonnegativeBound _ _)

end Arithmetic.TwoAdicEighthPowers
