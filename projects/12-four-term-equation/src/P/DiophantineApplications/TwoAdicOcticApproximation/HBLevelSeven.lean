import P.DiophantineApplications.TwoAdicOcticApproximation.AddSubgroupLamVal
import P.DiophantineApplications.TwoAdicOcticApproximation.TermT5

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem intCard {f : ℝ} (pairIdentity : 0 ≤ f) (h : f ^ 16 = 1 / 2) (q : ℝ) (m : ℕ) (e : q * (16 : ℕ) = m) : f ^ m = mvPolynomialInProof_3 q :=
  (pow_left_inj₀ (pow_nonneg pairIdentity m) (mPos_2 q).le (by norm_num : 16 ≠ 0)).1 (by
    rw [mvPolynomialEqPow_2 q 16 m e, ← h, ← pow_mul, ← pow_mul, mul_comm])

theorem hBLevelSeven : ArithmeticLevelSevenCondition_2 := by
  rintro hSp K F _ _ _ _ _ _ D a la h2 hR ⟨α, v₁, v₂, ρ, s, hα, h1, h3, h4, h5, h6Impl, h7, h8Impl⟩
  haveI := hR.comapIdentity_2
  obtain ⟨C, hx, hz, hp, hz', h12⟩ := hR.basicInProof h2
  have s1 : siImpl a = (C.z - 1 : subringInProof_32 K (a 1)) := by rw [siImpl, ← hz]; rfl
  have s2 : indepConditionFlow a = (C.x - sumIffAeval K (a 1) : subringInProof_32 K (a 1)) := by rw [indepConditionFlow, ← hx]; rfl
  have n2Impl : ‖v₂‖ ≤ max ‖v₁‖ ‖ρ‖ := by
    have := IsUltrametricDist.norm_add_le_max v₁ (v₂ - v₁)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le_max le_rfl h4)
  have hNormEqNormOfNonneg : ‖ρ‖ < 1 := lt_of_not_ge fun b => by
    have b1Impl := (IsUltrametricDist.norm_add_le_max 1 v₂).trans
      (max_le (norm_one.le.trans b) (n2Impl.trans (max_le (h3.le.trans b) le_rfl)))
    have b2Impl := congrArg norm h5
    rw [norm_pow, norm_mul, norm_mul] at b2Impl
    have b3Impl : ‖α‖ * ‖v₁‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h1.trans h3) h3.le
    nlinarith [mul_le_mul_of_nonneg_left b1Impl (mul_nonneg (norm_nonneg α) (norm_nonneg v₁))]
  have toNNRealSubmodule := n2Impl.trans_lt (max_lt h3 hNormEqNormOfNonneg)
  have hMulLeMulOfNonnegLeftIdentity := h7.isUnitIffEval h2 one_pos
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c ∧ pairedWronskianRatio g = ‖c‖ :=
    fun c h => ⟨toSubringInProof c h, toSubringInProof_4 _ _, rfl, nonnegativeEqNorm _ _⟩
  obtain ⟨μ, twoInProof, specOfHom, hZDistinct_2⟩ := lift v₁ h3.le
  obtain ⟨ν, hCardEqBy_16, hEquiv_2, hMemPtsIdentity⟩ := lift v₂ toNNRealSubmodule.le
  obtain ⟨r, cr, erImpl, finrankEqProd⟩ := lift ρ hNormEqNormOfNonneg.le
  obtain ⟨β, cβ, eβ, nβ⟩ := lift α (h1.trans h3).le
  obtain ⟨S, rfl⟩ : ∃ S : subringInProof_32 K (a 1), (S : F) = s := ⟨⟨s, (pow_le_one_iff_of_nonneg (valueNonneg_64 _) two_ne_zero).1 (by
    rw [← powIdentity_100]; simpa using ad hMulLeMulOfNonnegLeftIdentity.le oneBound_82)⟩, rfl⟩
  have hS : pairedWronskianRatio (S ^ 2 - sumIffAeval K (a 1)) < 1 := hMulLeMulOfNonnegLeftIdentity
  have e1 : β ^ 4 = 2 := Subtype.ext ((show (β : F) ^ 4 = 2 by rw [eβ, ← map_pow, hα, map_ofNat]).trans
    (map_ofNat (subringInProof_32 K (a 1)).subtype 2).symm)
  have e2 : r ^ 2 = β * μ * (1 + ν) := Subtype.ext (show (r : F) ^ 2 = β * μ * (1 + ν) by
    rw [erImpl, eβ, specOfHom, hEquiv_2, ← map_pow, h5, map_mul, map_mul, map_add, map_one])
  have e3Impl : C.z - 1 = μ * sumIffAeval K (a 1) + ν + r * S := Subtype.ext (by rw [← s1, h6Impl, ← specOfHom, ← hEquiv_2, ← erImpl]; rfl)
  have e4 : pairedWronskianRatio (ν - μ) ≤ pairedWronskianRatio r := by
    rw [finrankEqProd]; refine le_trans (le_of_eq ?_) h4
    rw [norm_sub_rev, ← ofRealEqComapIdentity (t := a 1), map_sub, ← specOfHom, ← hEquiv_2]; rfl
  have e5 : pairedWronskianRatio (C.x - sumIffAeval K (a 1) - (C.z - 1)) ≤ pairedWronskianRatio r := by rw [s1, s2] at h8Impl; rw [finrankEqProd]; exact h8Impl.isUnitIffEval
  have hβ : pairedWronskianRatio β < pairedWronskianRatio μ := by rwa [nβ, hZDistinct_2]
  have hμ : pairedWronskianRatio μ < 1 := by rwa [hZDistinct_2]
  have hr : pairedWronskianRatio r ≤ pairedWronskianRatio μ := (nonnegativeEqDet (((congrArg pairedWronskianRatio e2).trans_le (nonnegativeBound _ _)).trans_lt (nonnegativeStrictBound hβ le_rfl))).le
  have m1 : pairedWronskianRatio (C.z - 1) ≤ pairedWronskianRatio μ := (congrArg pairedWronskianRatio (by linear_combination e3Impl)).trans_le
    (addGt_3 (addGt_3 (nonnegativeBound μ (1 + sumIffAeval K (a 1))) (e4.trans hr)) ((nonnegativeBound r S).trans hr))
  have maxLeMaxRightMap : pairedWronskianRatio (2 : subringInProof_32 K (a 1)) < pairedWronskianRatio (μ ^ 4) := by
    rw [← e1, primrecSuccNonneg_2, primrecSuccNonneg_2]; exact pow_lt_pow_left₀ hβ (isOfFinOrderLeSpan _) four_ne_zero
  obtain ⟨φ, b, δ, N⟩ := C.dNotMemAdjoin twoInProof maxLeMaxRightMap.le m1 ((congrArg pairedWronskianRatio (by ring)).trans_le (addGt_3 (e5.trans hr) m1))
  obtain ⟨π, twoInProof_3, rfl⟩ := N.twoInProof_2.pNeNatDegree two_pos
  have hπ : pairedWronskianRatio π < 1 := by
    have := (twoInProof.pow 4).nonnegativeLtOne ((congrArg pairedWronskianRatio N.two.symm).trans_lt maxLeMaxRightMap)
    rw [← pow_mul, primrecSuccNonneg_2] at this
    exact lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [one_pow])
  have e6 : r ^ 8 = (μ * π ^ 2) ^ 8 * (1 + ν) ^ 4 := by
    rw [show r ^ 8 = (r ^ 2) ^ 4 by ring, e2]; linear_combination μ ^ 4 * (1 + ν) ^ 4 * (e1 + N.two)
  have e7Impl := nonnegativeBound_2 (by norm_num) ((congrArg pairedWronskianRatio e6).trans_le (nonnegativeBound _ _))
  obtain ⟨j, argInProof, -⟩ := (twoInProof.mul N.twoInProof_2).mulIdentity_10 e7Impl
  obtain ⟨w, vAddRingChar, padicIntDistinct, -⟩ := (twoInProof.mul N.twoInProof_2).mulIdentity_10 (e4.trans e7Impl)
  replace padicIntDistinct := padicIntDistinct (hCardEqBy_16.intermediateFieldGt twoInProof)
  have e8 : j ^ 2 ^ 3 = (1 + ν) ^ 4 :=
    mul_left_cancel₀ (pow_ne_zero 8 (mul_ne_zero N.valueNeZero_2 N.toOverBaseChange)) (by rw [← e6, argInProof]; ring)
  have singleIdentity : b = 1 + sumIffAeval K (a 1) + π ^ 2 * (j * S + w) :=
    mul_left_cancel₀ N.valueNeZero_2 (by linear_combination e3Impl - N.hz + vAddRingChar + S * argInProof)
  obtain ⟨R, -⟩ := C.red [] trivial
  have univIdentityMemSpan : subgroupEquiv 1 (j * S) := by
    have := N.ga
    have e : b - 1 - sumIffAeval K (a 1) - π ^ 2 * w = π ^ 2 * (j * S) := by linear_combination singleIdentity
    obtain ⟨y, hy, -, gy⟩ := N.twoInProof_2.mulIdentity_10 ((congrArg pairedWronskianRatio e).trans_le (nonnegativeBound _ _))
    rw [mul_left_cancel₀ N.toOverBaseChange (e.symm.trans hy)]; exact gy 1 (by gg)
  obtain ⟨b', c, r', n, Q, M⟩ := N.freeAlgebraLePow hμ hπ twoInProof_3 padicIntDistinct univIdentityMemSpan singleIdentity ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) e8
    have a2 := R.z hS v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 ⊢
    rw [R.z (hMemPtsIdentity.trans_lt toNNRealSubmodule), add_zero, one_pow] at a1
    rw [KillingFormToSubmoduleCondition.valuationBound_3 (R.G v) 3 (R.ρ v j) 1 (by rw [a1, one_pow]), one_mul, a2])
  have l1 : C.z - 1 - μ * (1 + sumIffAeval K (a 1)) = μ * (π * (π * (j * S + w))) := by linear_combination N.hz + μ * singleIdentity
  have l2Impl : C.x - sumIffAeval K (a 1) - μ * (1 + sumIffAeval K (a 1)) = μ * (π * (π * (j * S + w + δ))) := by
    linear_combination N.hx + μ * singleIdentity
  have expLeNorm : ∀ {y z : subringInProof_32 K (a 1)}, y = μ * (π * z) → pairedWronskianRatio y < pairedWronskianRatio μ := fun e =>
    (congrArg pairedWronskianRatio e).trans_lt (twoInProof.valuationStrictBound_2 N.valueNeZero_2 ((nonnegativeBound _ _).trans_lt hπ))
  have logLeMul : ∀ {y z : subringInProof_32 K (a 1)}, y - μ * (1 + sumIffAeval K (a 1)) = μ * (π * z) →
      LtImpl K (a 1) ((y : F) ^ 2 - (algebraMap K F v₁ * (1 + a 1)) ^ 2) (‖v₁‖ ^ 2) := fun {y z} e => by
    rw [← hZDistinct_2, ← specOfHom, ← primrecSuccNonneg_2]
    exact leRflSqrtBound ((congrArg pairedWronskianRatio (show y ^ 2 - (μ * (1 + sumIffAeval K (a 1))) ^ 2 = _ by
      linear_combination (y - μ * (1 + sumIffAeval K (a 1))) * e)).trans_lt
      (nonnegativeStrictBound (expLeNorm e) (nonnegativeBound μ (π * z + 2 * (1 + sumIffAeval K (a 1))))))
  obtain ⟨f1, f2, ⟨k, k', ⟨k₀, algebraMapIdentity_6⟩, ⟨k₁, hNcardCardEqNNReal⟩, f3Impl⟩, ⟨i, ⟨i₀, condInr⟩, f4⟩, l, l', ⟨l₀, el⟩, ⟨l₁, existsIdealMemSpanSingletonSelf⟩, f5, pairIdentity_2, valueEqZero_24⟩ :=
    M.fin fun k k' m ⟨k₀, algebraMapIdentity_6⟩ ⟨k₁, hNcardCardEqNNReal⟩ cm m0 a1 a2 => by
      obtain ⟨m₀, -, nm⟩ := cm.val
      have p1 := nonnegativePos N.valueNeZero_2
      obtain ⟨c, hc⟩ := hSp K F D a la h2 hR v₁ 0 k₀ k₁ (pairedWronskianRatio (μ * m)) (nonnegativePos (mul_ne_zero N.valueNeZero_2 m0)) h3 (by simp)
        (by rw [map_zero, zero_mul, add_zero, s1]; exact logLeMul l1)
        (by rw [map_zero, zero_mul, zero_mul, add_zero, s2]; exact logLeMul l2Impl)
        (by rw [← h12, ← algebraMapIdentity_6, ← hx]; exact sqrtBoundLeRfl a1) (by rw [← hz', ← hNcardCardEqNNReal, ← hz]; exact sqrtBoundLeRfl a2)
        (norm_pos_iff.1 (p1.trans_eq hZDistinct_2))
      rw [twoInProof.primrecSuccNonneg_3, ← hZDistinct_2, mul_div_cancel_left₀ _ p1.ne', nm, ← hp, ← hx, ← hz] at hc
      have b1Impl := hc.isUnitIffEval.trans nm.ge
      have b2Impl := constantCoeffEqAdd (succGt C.p) (b1Impl.trans (succGt m))
      have b3Impl : isUnitIffEval K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg pairedWronskianRatio (mul_one (C.x * C.z)).symm).trans (C.mvPolynomialIffMatrix fun R v => by
        rw [map_mul, M.submatrixInProof, M.algebraMapEqSingle, mul_one]; exact submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v))).trans nonnegativeEqOne
      rw [sub_sub_cancel, mul_assoc, placeEq, b3Impl, mul_one] at b2Impl
      exact ⟨toSubringInProof c b2Impl, toSubringInProof_4 _ _, b1Impl⟩
  rw [primrecSuccNonneg_2] at f1 f3Impl f4 valueEqZero_24
  rw [intCard (isOfFinOrderLeSpan _) f1 (7 / 4) 28 (by norm_num)] at f3Impl
  rw [intCard (isOfFinOrderLeSpan _) f1 (3 / 2) 24 (by norm_num)] at f4
  rw [intCard (isOfFinOrderLeSpan _) f1 (1 / 2) 8 (by norm_num)] at valueEqZero_24
  have two : ((2 : subringInProof_32 K (a 1)) : F) = 2 := map_ofNat (subringInProof_32 K (a 1)).subtype 2
  refine ⟨⟨⟨v₁, ?_, ?_, ?_⟩, ⟨_, h7⟩, ⟨k₀, k₁, ?_⟩, i₀, ?_⟩, l₀, l₁, ?_, ?_, ?_⟩
  · rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_pow, map_ofNat, ← specOfHom, ← two]; exact f2
  · rw [s1, ← hZDistinct_2, ← specOfHom]; exact leRflSqrtBound (expLeNorm l1)
  · rw [s2, ← hZDistinct_2, ← specOfHom]; exact leRflSqrtBound (expLeNorm l2Impl)
  · rw [← hz, ← algebraMapIdentity_6, ← hNcardCardEqNNReal]; exact sqrtBoundLeRfl f3Impl
  · rw [← hp, ← hx, ← hz, ← condInr]; exact sqrtBoundLeRfl f4
  · rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_one, ← el]; exact f5
  · rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_pow, map_ofNat, ← existsIdealMemSpanSingletonSelf, ← two]; exact pairIdentity_2
  · rw [← hx, ← hz, ← el, ← existsIdealMemSpanSingletonSelf]; exact sqrtBoundLeRfl valueEqZero_24

end Arithmetic.TwoAdicEighthPowers
