import P.DiophantineApplications.TwoAdicOcticApproximation.Subring
import P.DiophantineApplications.TwoAdicOcticApproximation.HBLevelSeven

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem matrixLow : ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → PrimeAlgebraicNumbersPadicAlgClMul D a la → CondSuccCondition K a (mvPolynomialInProof_3 (1 / 2)) →
    CondSuccCondition K a (mvPolynomialInProof_3 (7 / 4)) := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, ⟨s, hs⟩, ⟨k, k', hβ⟩, j, hj⟩ ⟨⟨k₁, x₁, q1Impl, q2Impl, q3Impl⟩, k₂, x₂, q4Impl, q5, q6⟩
  haveI := hR.comapIdentity_2
  obtain ⟨C, hx, hz, hp, -⟩ := hR.basicInProof h2
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have le : ∀ {g : F} {q : ℝ}, Le K (a 1) g (mvPolynomialInProof_3 q) → isUnitIffEval K (a 1) g ≤ mvPolynomialInProof_3 q := fun h =>
    (h.maxBound_2 h2).trans (max_le le_rfl (mPos_2 _).le)
  have l1 : ∀ q : ℝ, 0 ≤ q → mvPolynomialInProof_3 q ≤ 1 := fun q h => Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 h)
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c ∧ pairedWronskianRatio g = ‖c‖ :=
    fun c h => ⟨toSubringInProof c h, toSubringInProof_4 _ _, rfl, nonnegativeEqNorm _ _⟩
  have two : ((2 : subringInProof_32 K (a 1)) : F) = 2 := map_ofNat (subringInProof_32 K (a 1)).subtype 2
  have rtImpl : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c ∧
      pairedWronskianRatio g = ‖c‖ ∧ pairedWronskianRatio (g ^ n - 2) < pairedWronskianRatio (2 : subringInProof_32 K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ := lift c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
      (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num))))
    refine ⟨g, a1, a2, a3, ?_⟩
    rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.n2Impl]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c ∧ pairedWronskianRatio (g - 1) < 1 := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    obtain ⟨g, a1, a2, -⟩ := lift c (this.trans (max_le h.le le_rfl))
    rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_one, ← a2] at h
    exact ⟨g, a1, a2, h⟩
  obtain ⟨ω, finiteIndexInProof_32, hω⟩ := (addSubgroupLam.contDiffAtEqFderiv_2 2 : addSubgroupLam (2 : subringInProof_32 K (a 1))).pNeNatDegree (n := 16) (by norm_num)
  have f1 : pairedWronskianRatio ω ^ 16 = 1 / 2 := by rw [← primrecSuccNonneg_2, hω, C.n2Impl]
  obtain ⟨al, halImpl⟩ : ∃ al, al = ω ^ 4 := ⟨_, rfl⟩
  have caImpl : addSubgroupLam al := halImpl ▸ finiteIndexInProof_32.pow 4
  have a4Impl : al ^ 4 = 2 := by rw [halImpl, ← hω]; ring
  have hMvPolynomialEqNonnegative : ∀ (q : ℝ) (m : ℕ), q * (16 : ℕ) = (4 * m : ℕ) → mvPolynomialInProof_3 q = pairedWronskianRatio (al ^ m) := fun q m e => by
    rw [halImpl, ← pow_mul, primrecSuccNonneg_2, intCard (isOfFinOrderLeSpan _) f1 q _ e]
  have a0 : al ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using a4Impl.symm)
  have aevalMemSubmodule : ∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w al = 0 := fun R w => pow_eq_zero_iff four_ne_zero |>.1 (by
    rw [← map_pow, a4Impl, map_ofNat, (R.G w).two])
  have fr : ∀ {g : subringInProof_32 K (a 1)}, addSubgroupLam g → pairedWronskianRatio (g ^ 4 - 2) < pairedWronskianRatio (2 : subringInProof_32 K (a 1)) → ∃ p, addSubgroupLam p ∧ g = al * p ∧
      ∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w p = 1 := fun {g} cg h => by
    obtain ⟨p, rfl, cp, -⟩ := caImpl.mulIdentity_10 (nonnegativeBound_2 four_ne_zero ((nonnegativeIdentity_2 h).trans (congrArg pairedWronskianRatio a4Impl.symm)).le)
    refine ⟨p, cp cg, rfl, fun R w => KillingFormToSubmoduleCondition.valuationBound_3 (R.G w) 2 _ 1 ?_⟩
    have := R.z ((addSubgroupLam.contDiffAtEqFderiv_2 2).nonnegativeLtOne (g := p ^ 4 - 1) ((congrArg pairedWronskianRatio (by linear_combination -p ^ 4 * a4Impl)).trans_lt h)) w
    rw [map_sub, map_pow, map_one] at this
    linear_combination this
  obtain ⟨μ, twoInProof, specOfHom, hZDistinct_2, modelInProof_4⟩ := rtImpl v 8 (by norm_num) v1
  replace modelInProof_4 := nonnegativeIdentity_2 modelInProof_4
  have hμ : pairedWronskianRatio μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← primrecSuccNonneg_2, modelInProof_4, C.n2Impl]; norm_num)
  have valueNeZero_2 : μ ≠ 0 := by rintro rfl; exact (nonnegativePos C.valueNeZero_38).ne (by simpa [evalEqZero_25] using modelInProof_4)
  rw [← hZDistinct_2, ← specOfHom, siImpl, ← hz] at v2
  rw [← hZDistinct_2, ← specOfHom, indepConditionFlow, ← hx] at v3
  replace v2 : pairedWronskianRatio (C.z - 1 - μ * (1 + sumIffAeval K (a 1))) < pairedWronskianRatio μ := v2.isUnitIffEval h2 (nonnegativePos valueNeZero_2)
  replace v3 : pairedWronskianRatio (C.x - sumIffAeval K (a 1) - μ * (1 + sumIffAeval K (a 1))) < pairedWronskianRatio μ := v3.isUnitIffEval h2 (nonnegativePos valueNeZero_2)
  have m1 : pairedWronskianRatio (C.z - 1) ≤ pairedWronskianRatio μ := (congrArg pairedWronskianRatio (by ring)).trans_le (addGt_3 v2.le (nonnegativeBound μ (1 + sumIffAeval K (a 1))))
  have prodEqMul : pairedWronskianRatio (C.x - sumIffAeval K (a 1)) ≤ pairedWronskianRatio μ := (congrArg pairedWronskianRatio (by ring)).trans_le (addGt_3 v3.le (nonnegativeBound μ (1 + sumIffAeval K (a 1))))
  have maxLeMaxRightMap : pairedWronskianRatio (2 : subringInProof_32 K (a 1)) < pairedWronskianRatio (μ ^ 4) := modelInProof_4.symm.trans_lt ((congrArg pairedWronskianRatio (by ring)).trans_lt
    ((twoInProof.pow 4).valuationStrictBound_2 (pow_ne_zero 4 valueNeZero_2) ((nonnegativeBound μ (μ ^ 3)).trans_lt hμ)))
  obtain ⟨φ, b, δ, N⟩ := C.dNotMemAdjoin twoInProof maxLeMaxRightMap.le m1 prodEqMul
  have hφ : pairedWronskianRatio (φ ^ 4) < 1 := (nonnegativeEqDet (g := 1) (by
    rw [one_pow, nonnegativeEqOne, ← pow_mul]; exact (twoInProof.pow 4).nonnegativeLtOne ((congrArg pairedWronskianRatio N.two.symm).trans_lt maxLeMaxRightMap))).trans_eq nonnegativeEqOne
  have submatrixInProof : ∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w C.x = R.T w := fun R w => by
    have := R.z (prodEqMul.trans_lt hμ) w; rwa [map_sub, sub_eq_zero] at this
  have algebraMapEqSingle : ∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w C.z = 1 := fun R w => by
    have := R.z (m1.trans_lt hμ) w; rwa [map_sub, map_one, sub_eq_zero] at this
  have sep : ∀ (n : ℕ) (R : KillingFormToSubmoduleCondition K (a 1)) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨b1Impl, b2Impl⟩ := submoduleCompletion.zero' (R.submoduleMembership_4 w) hy ((submoduleCompletion.H.comapIdentity hx).mul (submoduleCompletion.H.sumIffAeval.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 b2Impl).resolve_right (pow_ne_zero n (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 w))), b1Impl⟩
  rw [← hz] at hβ
  replace hβ := le hβ
  have mulIdentity_16 : ∀ i, ‖![k, k'] i‖ ≤ 1 := fun i => (aevalEqZero_4 R₀ ![sumIffAeval K (a 1) ^ 8, 1] R₀.root (fun c hc e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (sep 7 R₀ _ _ (hc 0) _ (hc 1) (by simpa using e))) ![k, k'] i).trans (by
      rw [Fin.sum_univ_two]
      refine (congrArg (isUnitIffEval K (a 1)) ?_).trans_le (constantCoeffEqAdd (succGt (C.z ^ 8)) (hβ.trans (l1 _ (by norm_num))))
      show algebraMap K F k * a 1 ^ 8 + algebraMap K F k' * 1 = (C.z : F) ^ 8 - _
      ring)
  obtain ⟨κ, hCardLeR_2, hCardEquiv, -⟩ := lift k (mulIdentity_16 0)
  obtain ⟨κ', hLiftMulIdentity, hLiftMulIdentity_2, -⟩ := lift k' (mulIdentity_16 1)
  rw [← hp, ← hx, ← hz] at hj
  replace hj := le hj
  obtain ⟨j₀, cjImpl, argInProof, -⟩ := lift j (by
    have b2Impl := constantCoeffEqAdd (succGt C.p) (hj.trans (l1 _ (by norm_num)))
    have b3Impl : isUnitIffEval K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg pairedWronskianRatio (mul_one (C.x * C.z)).symm).trans (C.mvPolynomialIffMatrix fun R v => by
      rw [map_mul, submatrixInProof, algebraMapEqSingle, mul_one]; exact submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v))).trans nonnegativeEqOne
    rwa [sub_sub_cancel, mul_assoc, placeEq, b3Impl, mul_one] at b2Impl)
  rw [← hCardEquiv, ← hLiftMulIdentity_2] at hβ
  rw [← argInProof] at hj
  have hDepthEqBy := C.mulLeAck_3 cjImpl hCardLeR_2 hLiftMulIdentity hβ hj
  rw [hMvPolynomialEqNonnegative (13 / 4) 13 (by norm_num)] at hDepthEqBy
  replace hj : pairedWronskianRatio (C.p - j₀ * C.x * C.z) < pairedWronskianRatio (2 : subringInProof_32 K (a 1)) := (hj.trans_eq (hMvPolynomialEqNonnegative _ 6 (by norm_num))).trans_lt
    ((congrArg pairedWronskianRatio (by linear_combination al ^ 2 * a4Impl)).trans_lt ((addSubgroupLam.contDiffAtEqFderiv_2 2).valuationStrictBound_2 (g := al * al) C.valueNeZero_38
      ((R₀.ker _).2 fun w => by rw [map_mul, aevalMemSubmodule, zero_mul])))
  obtain ⟨K₁, c1, e1, u1⟩ := un k₁ q1Impl
  obtain ⟨K₂, c3Impl, e2, primrecGtUnpair⟩ := un k₂ q4Impl
  obtain ⟨X₁, ofNatCond, e3Impl, -, wittVector⟩ := rtImpl x₁ 4 (by norm_num) q2Impl
  obtain ⟨X₂, ofNatCond_2, e4, -, u4⟩ := rtImpl x₂ 4 (by norm_num) q5
  obtain ⟨p, cp, rfl, residueEqZero⟩ := fr ofNatCond wittVector
  obtain ⟨q, isAdicCompleteIdeal, rfl, aevalIff_2⟩ := fr ofNatCond_2 u4
  rw [← hx, ← hz, ← e1, ← e3Impl] at q3Impl
  rw [← hx, ← hz, ← e2, ← e4] at q6
  replace q3Impl : pairedWronskianRatio (C.x ^ 2 + K₁ * sumIffAeval K (a 1) ^ 2 - al * p * C.z) ≤ pairedWronskianRatio (al ^ 2) :=
    (le q3Impl).trans_eq (hMvPolynomialEqNonnegative _ 2 (by norm_num))
  replace q6 : pairedWronskianRatio (C.z ^ 2 + K₂ * 1 ^ 2 - al * q * (C.x * sumIffAeval K (a 1))) ≤ pairedWronskianRatio (al ^ 2) :=
    (le q6).trans_eq (hMvPolynomialEqNonnegative _ 2 (by norm_num))
  obtain ⟨r, hr, -, grImpl⟩ := (caImpl.pow 2).mulIdentity_10 q3Impl
  obtain ⟨s', hs', -, valuationLtIsAlgebraic⟩ := (caImpl.pow 2).mulIdentity_10 q6
  replace grImpl := grImpl 2 (by gg)
  replace valuationLtIsAlgebraic := valuationLtIsAlgebraic 2 (by gg)
  obtain ⟨d1, d2, cardIdentity_14, cardIdentity_32, -, -, oneMemPow⟩ := C.nonnegativeStrictBound_3 (f := sumIffAeval K (a 1) ^ 2) (f' := C.z) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, algebraMapEqSingle, mul_one] at e)) grImpl
  obtain ⟨d3, mulLePow, mulBoundInProof_235, hMulBoundPowBound, -, -, powBoundInProof⟩ := C.nonnegativeStrictBound_3 (f := 1) (f' := C.x * sumIffAeval K (a 1)) (by gg) (by gg)
    (fun R w x hx y hy e => (sep 1 R w y hy x hx (by
      rw [map_one, map_mul, submatrixInProof] at e; linear_combination e)).symm) valuationLtIsAlgebraic
  have r1 : ∀ {g : subringInProof_32 K (a 1)} (d : subringInProof_32 K (a 1)), pairedWronskianRatio (g - 1) < 1 → ∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w (g - al ^ 2 * d) = 1 :=
    fun d h R w => by
      have := R.z h w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      rw [aevalMemSubmodule]; linear_combination this
  have r2 : ∀ {g : subringInProof_32 K (a 1)} (d : subringInProof_32 K (a 1)), (∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w g = 1) →
      ∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w (g + al * d) = 1 := fun d h R w => by rw [map_add, map_mul, h, aevalMemSubmodule, zero_mul, add_zero]
  have h7 := hs.isUnitIffEval h2 one_pos
  have M : subringInProof_4 C al (p + al * d2) (q + al * mulLePow) (K₁ - al ^ 2 * d1) (K₂ - al ^ 2 * d3)
      (r - (d1 * sumIffAeval K (a 1) ^ 2 + d2 * C.z)) (s' - (d3 * 1 + mulLePow * (C.x * sumIffAeval K (a 1)))) j₀ :=
    ⟨caImpl, by cn, by cn, by cn, by cn, cjImpl, a4Impl, fun R w => ⟨r2 _ residueEqZero R w, r2 _ aevalIff_2 R w, r1 _ u1 R w, r1 _ primrecGtUnpair R w, (by
      have b1Impl := R.z (hj.trans (by rw [C.n2Impl]; norm_num)) w
      have b2Impl := R.z C.speed w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at b1Impl b2Impl
      rw [submatrixInProof, algebraMapEqSingle] at b1Impl b2Impl
      exact mul_right_cancel₀ (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 w)) (by linear_combination b2Impl - b1Impl)), submatrixInProof R w, algebraMapEqSingle R w, aevalMemSubmodule R w⟩,
    by gg, by gg, by linear_combination hr, by linear_combination hs', hDepthEqBy.1, hDepthEqBy.2,
    fun L π S y₀ y₁ hL twoInProof_3 hπ g0Impl g1 e => by
      have gp := C.gp
      refine C.subInProof L μ π _ (j₀ * y₀ - sumIffAeval K (a 1) * C.p) (j₀ * y₁ + C.p) hL twoInProof_3 maxLeMaxRightMap.le m1 prodEqMul
        (((addSubgroupLam.contDiffAtEqFderiv_2 2).valuationStrictBound_2 C.valueNeZero_38 ((congrArg pairedWronskianRatio (pow_two μ)).trans_lt ((nonnegativeBound _ _).trans_lt hμ))).trans_le hπ)
        (by gg) (by gg) (((congrArg pairedWronskianRatio (by rw [e]; ring)).trans_le (N.nonnegativeLeMax j₀)).trans_lt
        ((max_lt (((twoInProof.pow 8).valuationStrictBound_2 (pow_ne_zero 8 valueNeZero_2) hφ).trans_eq modelInProof_4) hj).trans_le hπ)),
    ⟨⟨s, (pow_le_one_iff_of_nonneg (valueNonneg_64 _) two_ne_zero).1 (by rw [← powIdentity_100]; simpa using ad h7.le oneBound_82)⟩, h7⟩,
    oneMemPow, powBoundInProof⟩
  have fin : ∀ {k p x y z r : subringInProof_32 K (a 1)}, addSubgroupLam k → addSubgroupLam p → (∀ w, R₀.ρ w k = 1) → (∀ w, R₀.ρ w p = 1) →
      x ^ 2 + k * y ^ 2 - al * p * z = al ^ 2 * r → pairedWronskianRatio r ≤ pairedWronskianRatio (al ^ 5) → arithmeticAbelianHeights_3 K (a 1) (x : F) y z (mvPolynomialInProof_3 (7 / 4)) := by
    rintro k p x y z r ⟨k₀, algebraMapIdentity_6⟩ cp b1Impl b2Impl e b3Impl
    obtain ⟨c, polynomialEqMvPolynomial⟩ := caImpl.mul cp
    refine ⟨k₀, c, ?_, ?_, sqrtBoundLeRfl ?_⟩
    · rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_one, ← algebraMapIdentity_6]
      exact (R₀.ker (k - 1)).2 fun w => by rw [map_sub, b1Impl, map_one, sub_self]
    · rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_pow, map_ofNat, ← polynomialEqMvPolynomial, ← two, ← C.n2Impl]
      exact (congrArg pairedWronskianRatio (show (al * p) ^ 4 - 2 = 2 * (p ^ 4 - 1) by linear_combination p ^ 4 * a4Impl)).trans_lt
        ((addSubgroupLam.contDiffAtEqFderiv_2 2).valuationStrictBound_2 C.valueNeZero_38 ((R₀.ker _).2 fun w => by rw [map_sub, map_pow, b2Impl, map_one, one_pow, sub_self]))
    · rw [← algebraMapIdentity_6, ← polynomialEqMvPolynomial, hMvPolynomialEqNonnegative _ 7 (by norm_num), show al ^ 7 = al ^ 2 * al ^ 5 by ring, (caImpl.pow 2).primrecSuccNonneg_3]
      exact ((congrArg pairedWronskianRatio e).trans ((caImpl.pow 2).primrecSuccNonneg_3 r)).trans_le (mul_le_mul_of_nonneg_left b3Impl (isOfFinOrderLeSpan _))
  rw [CondSuccCondition, ← hx, ← hz]
  exact ⟨fin M.matrixInProof_23 M.cp (r1 _ u1 R₀) (r2 _ residueEqZero R₀) M.ha M.natDegreeNeEval.1, fin (x := C.z) (y := 1) (z := C.x * sumIffAeval K (a 1)) M.cl M.isAdicCompleteIdeal
    (r1 _ primrecGtUnpair R₀) (r2 _ aevalIff_2 R₀) (by linear_combination M.hc) M.natDegreeNeEval.2⟩

theorem rpowLtRpowOfExponentLtOneLtTwo : SubDegLowFlagData := fun K F _ _ _ _ _ _ D a la h2 h c n =>
  ⟨_, Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num), matrixLow K F D a la h2 h c n⟩
theorem algebraicClosureLt : CharZeroIntermediateFieldCondition_2 := fun K F _ _ _ _ _ _ D a la h2 h c _ hr ⟨⟨k, x, a1, a2, a3⟩, k', x', b1Impl, b2Impl, b3Impl⟩ =>
  matrixLow K F D a la h2 h c ⟨⟨k, x, a1, a2, fun w hw c hc => a3 w hw c (hr.le.trans hc)⟩,
    k', x', b1Impl, b2Impl, fun w hw c hc => b3Impl w hw c (hr.le.trans hc)⟩

end Arithmetic.TwoAdicEighthPowers
