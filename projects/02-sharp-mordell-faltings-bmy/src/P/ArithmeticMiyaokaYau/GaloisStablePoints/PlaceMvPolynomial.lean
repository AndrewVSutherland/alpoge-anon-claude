import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.PlaceIntegrality.ConeFintypeDecEqLabelDataDone
import P.ArithmeticMiyaokaYau.GaloisStablePoints.FunPropPart

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData.SubResPrimesWordData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial EffectiveFormImpl
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

theorem logFactorial_9 (hPL : NumberFieldPlaceCondition) (hSubmoduleLeM : AbsoluteValueIsNonarchimedean_3) (hIM : LamCondition_21) (ihxInProof_2 : TendstoHeightPushCondition) (branchInProof_29 : LamInjectiveCondition)
    (branchInProof_26 : LinearIndependentSubalgebraCondition) : LamFrameCondition := by
  obtain ⟨c₁, t₁, branchInProof_29⟩ := branchInProof_29
  obtain ⟨c₂, t₂, hIM⟩ := hIM
  refine ⟨fun p => p.2.2.2.1 * (p.2.1 + 1) * Real.log p.2.1.factorial + p.2.2.2.1 * Real.log (2 *
    max (c₂ (p.1, p.2.1, p.2.2.1, inlEqOne (p.2.2.2.2.val / (p.2.2.2.1 * max (c₁ p.1) 0 + 1)))) 1) + p.2.2.2.2.val, ?_,
    fun N₀ N w r ε hε hN hw => ?_⟩
  · have h : lamInProof fun p : ℕ × ℕ × ℕ × ℕ × AbsInvData => inlEqOne (p.2.2.2.2.val / (p.2.2.2.1 * max (c₁ p.1) 0 + 1)) :=
      lamInProof.lamGt_6 (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
    refine lamInProof.lamGtAdd (lamInProof.lamGtAdd (lamInProof.lamGtMul (by fun_prop) (lamInProof.lamGtLog (by fun_prop)))
      (lamInProof.lamGtMul (by fun_prop) (lamInProof.valuationBound_8 (lamInProof.lamGtMul (.const _) (lamInProof.lamGtMax (t₂.comp
        (lamInProof.evalEqZero (by fun_prop) (lamInProof.evalEqZero (by fun_prop) (lamInProof.evalEqZero (by fun_prop) h)))) (.const _)))
        (lamInProof.lamGt_15 _ fun p => one_le_mul_of_one_le_of_one_le one_le_two (le_max_right _ _))))) (by fun_prop)
  obtain ⟨AdImpl, e₁, gam_3⟩ := branchInProof_29 N₀
  have bInProof_3 : 0 < (r : ℝ) * max AdImpl 0 + 1 := by positivity
  set δ : ℝ := ε / (r * max AdImpl 0 + 1) with hAddIdentity_8
  have hδ : 0 < δ := div_pos hε bInProof_3
  have hAevalEqNeZero : (r : ℝ) * δ * AdImpl ≤ ε := by
    have h1 : (r : ℝ) * max AdImpl 0 / (r * max AdImpl 0 + 1) ≤ 1 := by
      rw [div_le_one bInProof_3]; linarith
    have h2 : (r : ℝ) * δ * max AdImpl 0 = ε * ((r : ℝ) * max AdImpl 0 / (r * max AdImpl 0 + 1)) := by
      rw [hAddIdentity_8]; ring
    have h3 : (r : ℝ) * δ * AdImpl ≤ (r : ℝ) * δ * max AdImpl 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    nlinarith
  obtain ⟨matrixInProof_19, e₂, isCoprimeAlgebraMap_2⟩ := hIM N₀ N w δ hδ
  set A' : ℝ := max matrixInProof_19 1 with hA'
  have hLeMaxRightIdentity_13 : 1 ≤ A' := le_max_right _ _
  refine ⟨r * (N + 1) * Real.log N.factorial + r * Real.log (2 * A') + ε, by rw [hA', e₂, hAddIdentity_8, e₁], ?_⟩
  clear e₁ e₂
  intro F K _ _ _ _ _ _ n C X s b f hP hli hspImpl
  have hmem : ∀ j, f j ∈ X.R w 0 := fun j => hspImpl ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨SubmoduleMatrixCondition_2, hZ1⟩ := branchInProof_26 N₀ N w K X s b hP.branch hP.le hN hw r f hli hmem
  obtain ⟨DerivationMvPowerSeriesCondition, hZ2⟩ := ihxInProof_2 F K n C (Finset.univ.image f)
  refine ⟨SubmoduleMatrixCondition_2 ∪ DerivationMvPowerSeriesCondition ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ hFE hZImpl T
  have hb : ∀ i, subalgebraInProof E (b i) := fun i => hZImpl _ (by simp)
  choose b' hb' using hb
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  obtain ⟨hWithAbs_2, hγ⟩ := hZ1 E (fun a ha => hZImpl a (by simp [ha]))
  choose hValuePos_30 hValueNonneg_24 using hγ
  have logHeightLeNum := hZ2 E (fun a ha => hZImpl a (by simp [ha]))
  have hs : s ≤ N₀ := by have := hP.le; omega
  have hinj : Function.Injective b' := fun i j h => hP.branch.inj (by simp only [h])
  obtain ⟨rr, dEqAdd, sqrtCard_3, hsum⟩ := gam_3 E s hs b' hinj
  have hFinrankIdentity : 0 ≤ ht fun i => up (b' i) :=
    (hPL.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hWithAbs : ∀ v, 1 ≤ dEqAdd v / rr v := fun v => by
    have h0 := (sqrtCard_3 v).2.1
    rw [le_div_iff₀ h0]; linarith [(sqrtCard_3 v).1]
  have hX1 : ∀ v, 1 ≤ A' * (dEqAdd v / rr v) ^ δ := fun v => by
    have := Real.one_le_rpow (hWithAbs v) hδ.le
    nlinarith
  set M : InfinitePlace E → ℕ := fun v => ⌈A' * (dEqAdd v / rr v) ^ δ⌉₊ with hMdefImpl
  have hM1 : ∀ v, A' * (dEqAdd v / rr v) ^ δ ≤ M v := fun v => Nat.le_ceil _
  have hM2 : ∀ v, (M v : ℝ) ≤ 2 * A' * (dEqAdd v / rr v) ^ δ := fun v => by
    have := Nat.ceil_lt_add_one (show 0 ≤ A' * (dEqAdd v / rr v) ^ δ by linarith [hX1 v])
    have h' : (M v : ℝ) = (⌈A' * (dEqAdd v / rr v) ^ δ⌉₊ : ℝ) := rfl
    linarith [hX1 v]
  have hMPos : ∀ v, (0 : ℝ) < M v := fun v => by linarith [hX1 v, hM1 v]
  have hMeasureLeAdd : ∀ v, Real.log (M v) ≤ Real.log (2 * A') + δ * Real.log (dEqAdd v / rr v) :=
    fun v => by
    have h1 := Real.log_le_log (hMPos v) (hM2 v)
    have hp : 0 < dEqAdd v / rr v := by linarith [hWithAbs v]
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp] at h1
    exact h1
  have hMatrix_2 : ∀ (c : E) (g : Matrix (Fin r) (Fin r) E) i,
      ∑ j, up ((c • g) i j) • f j = up c • ∑ j, up (g i j) • f j := by
    intro c g i
    simp [Matrix.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
  have hAdjoinEqBy : ∀ (g : Matrix (Fin r) (Fin r) E) i, ∑ j, up (g i j) • f j ∈ X.R w 0 :=
    fun g i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
  have hInfinitePlace_10 : ∀ v : InfinitePlace E,
      v (hValuePos_30 v.1).det * placeInProof_2 (T.inf v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (hValueNonneg_24 v.1 (T.inf v) (T.inf_eq v)).1
  have hFiniteRangeIdentity : ∀ v : FinitePlace E,
      v (hValuePos_30 v.1).det * placeInProof_2 (T.fin v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (hValueNonneg_24 v.1 (T.fin v) (T.evalEqZero_10 v)).1
  have hOnePointDistinct : ∀ (v : InfinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have hMatrixIdentity_5 : ∀ (v : FinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have hExpIdentity_5 : ∀ v : InfinitePlace E, v (((M v : ℚ)⁻¹ : ℚ) : E) = (M v : ℝ)⁻¹ :=
    fun v => by
    rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀, ← v.norm_embedding_eq, map_natCast,
      Complex.norm_natCast]
  have hfactImpl : ((N.factorial : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  have hfacInProof : ∀ v : FinitePlace E, 0 < v ((N.factorial : ℕ) : E) := fun v =>
    FinitePlace.pos_iff.2 hfactImpl
  obtain ⟨hsupp, hprodImpl⟩ := (hPL.plain E).2.2.2.2 N.factorial (Nat.factorial_ne_zero N)
  set q : InfinitePlace E → ℚ := fun v => ((M v : ℚ))⁻¹ with rangePolynomial_2
  have hq0Impl : ∀ v, ((q v : ℚ) : E) ≠ 0 := fun v => by
    have : (M v : ℚ) ≠ 0 := by exact_mod_cast (hMPos v).ne'
    exact Rat.cast_ne_zero.2 (inv_ne_zero this)
  refine ⟨fun v => ((q v : ℚ) : E) • hValuePos_30 v.1,
    fun v => (((N.factorial : ℕ) : E) ^ (N + 1)) • hValuePos_30 v.1,
    ⟨fun j => logHeightLeNum (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j)), ⟨hli, hspImpl⟩,
      ?_, ?_, ?_⟩, ?_⟩
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (hq0Impl v)) fun h => ?_
      have := hInfinitePlace_10 v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i σ hσ
      rw [hMatrix_2]
      have hupImpl : up ((q v : ℚ) : E) = ((q v : ℚ) : AlgebraicClosureCarrier) := map_ratCast _ _
      rw [hupImpl]
      set v' : AbsoluteValue AlgebraicClosureCarrier ℝ := (NormedField.toAbsoluteValue ℂ).comp σ.injective
        with withAbs
      have hv' : ∀ a, v' a = ‖σ a‖ := fun a => by
        rw [withAbs, AbsoluteValue.comp_apply, NormedField.toAbsoluteValue_apply]
      have hHvIdentity_2 : ∀ a : E, v' (up a) = v.1 a := fun a => by rw [hv']; exact hσ a
      obtain ⟨_, hEvalGtElim⟩ := hValueNonneg_24 v.1 v' hHvIdentity_2
      have hfunImpl : (⇑v' : AlgebraicClosureCarrier → ℝ) = fun a => ‖σ a‖ := funext hv'
      rw [hfunImpl] at hEvalGtElim
      refine isCoprimeAlgebraMap_2 K X s _ hP.branch hP.le hN hw σ (rr v) (dEqAdd v) _ (hAdjoinEqBy _ i) (hEvalGtElim i)
        ⟨(sqrtCard_3 v).2.1, fun i j hij => ?_⟩ (q v) ?_
      · show rr v ≤ ‖σ (up (b' i) - up (b' j))‖ ∧
          ‖σ (up (b' i) - up (b' j))‖ ≤ dEqAdd v
        rw [← map_sub, hσ]; exact (sqrtCard_3 v).2.2 i j hij
      · have hqr : ((q v : ℚ) : ℝ) = (M v : ℝ)⁻¹ := by simp [rangePolynomial_2]
        rw [hqr, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (hMPos v), mul_one]
        calc matrixInProof_19 * (dEqAdd v / rr v) ^ δ ≤ A' * (dEqAdd v / rr v) ^ δ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg (by linarith [hWithAbs v]) _)
          _ ≤ M v := hM1 v
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hfactImpl)) fun h => ?_
      have := hFiniteRangeIdentity v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i v' V hHvIdentity_2 hV
      obtain ⟨_, hEvalGtElim⟩ := hValueNonneg_24 v.1 v' hHvIdentity_2
      have hna : IsNonarchimedean v' := gamMax.valuationBound_39 v' fun m => by
        have := hHvIdentity_2 (m : E)
        rw [show up (m : E) = (m : AlgebraicClosureCarrier) from map_natCast _ _] at this
        rw [this]
        exact gamMax.oneBound_185 v m
      obtain ⟨i0, hi0Impl⟩ :=
        hSubmoduleLeM N₀ N w K X s _ hP.branch hP.le hN hw v' hna _ (hAdjoinEqBy _ i) (hEvalGtElim i) V hV
      refine ⟨_, hi0Impl, X.x - algebraMap AlgebraicClosureCarrier K (up (b' i0)), ?_, ?_⟩
      · show C.RationalPointInProof E _
        intro γ hγ
        rw [map_sub, gamMax.rationalPoint C hFE hP.rat γ hγ, C.heightConjectureIffRoot, hγ]
      · have hD : X.D (X.x - algebraMap AlgebraicClosureCarrier K (up (b' i0))) = 1 := by
          rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero]
        have hu : X.x - algebraMap AlgebraicClosureCarrier K (up (b' i0)) ≠ 0 := fun h => by
          rw [h, map_zero] at hD
          exact zero_ne_one hD
        have hc : algebraMap AlgebraicClosureCarrier K (up (((N.factorial : ℕ) : E) ^ (N + 1))) =
            ((N.factorial : ℕ) : K) ^ (N + 1) := by simp [up]
        beta_reduce
        rw [hMatrix_2, hD, Algebra.smul_def, hc, div_pow, one_pow, mul_one_div, mul_div_assoc,
          div_self (pow_ne_zero _ hu), mul_one]
  ·
    refine (hsupp.union (hWithAbs_2 T)).subset fun v hvImpl => ?_
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    have h1Impl : Real.log (v ((N.factorial : ℕ) : E)) = 0 := by
      by_contra hNeInProof; exact h1 hNeInProof
    have h2' : placeInProof_2 (T.fin v) X (fun i => up (b' i)) N w f = 1 := by simpa using h2
    have hSubMembershipEqNNReal := Real.eq_one_of_pos_of_log_eq_zero (hfacInProof v) h1Impl
    have h3 := hFiniteRangeIdentity v
    rw [h2', mul_one] at h3
    apply hvImpl
    show v ((((N.factorial : ℕ) : E) ^ (N + 1)) • hValuePos_30 v.1).det = 1
    rw [hMatrixIdentity_5, map_pow, hSubMembershipEqNNReal, h3]
    simp
  ·
    simp only [Ext.disjointUnionImpl, PluricanonicalDegree.integralIdentity]
    have polynomialAeval_26 : ∀ v : InfinitePlace E, v ((q v : ℚ) : E) = (M v : ℝ)⁻¹ := fun v => by
      rw [rangePolynomial_2]; exact hExpIdentity_5 v
    have hinf : ∀ v : InfinitePlace E,
        (v.mult : ℝ) * -Real.log (placeInProof_2 (T.inf v) X (fun i => up (b' i)) N w f)
          ≤ v.mult * Real.log (v ((((q v : ℚ) : E)) • hValuePos_30 v.1).det)
            + v.mult * r * (Real.log (2 * A') + δ * Real.log (dEqAdd v / rr v)) := by
      intro v
      have hd0Impl : v (hValuePos_30 v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (hInfinitePlace_10 v)
      have hq1Impl : v ((q v : ℚ) : E) ^ r ≠ 0 := by
        rw [polynomialAeval_26]; exact pow_ne_zero _ (inv_ne_zero (hMPos v).ne')
      rw [gamMax.logIdentity_130 _ _ (hInfinitePlace_10 v), hOnePointDistinct, Real.log_mul hq1Impl hd0Impl, Real.log_pow, polynomialAeval_26,
        Real.log_inv]
      have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left (hMeasureLeAdd v) (mul_nonneg hm hr)]
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
    rw [Finset.sum_add_distrib] at hI
    have hm : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    have hexpImpl : ∑ v : InfinitePlace E,
        (v.mult : ℝ) * r * (Real.log (2 * A') + δ * Real.log (dEqAdd v / rr v))
        = r * Real.log (2 * A') * ∑ v : InfinitePlace E, (v.mult : ℝ)
          + r * δ * ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (dEqAdd v / rr v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hFinitePlace_2 : ∀ v : FinitePlace E,
        Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • hValuePos_30 v.1).det)
          = -Real.log (placeInProof_2 (T.fin v) X (fun i => up (b' i)) N w f)
            + (r * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E)) := by
      intro v
      have hd0Impl : v (hValuePos_30 v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (hFiniteRangeIdentity v)
      rw [hMatrixIdentity_5, map_pow, ← pow_mul, Real.log_mul (pow_ne_zero _ (hfacInProof v).ne') hd0Impl,
        Real.log_pow, gamMax.logIdentity_130 _ _ (hFiniteRangeIdentity v)]
      push_cast; ring
    have ha : (Function.support fun v : FinitePlace E =>
        -Real.log (placeInProof_2 (T.fin v) X (fun i => up (b' i)) N w f)).Finite :=
      (hWithAbs_2 T).subset fun v hvImpl => by
        rw [Function.mem_support] at hvImpl
        simp only [Set.mem_ofPred_eq]
        intro h
        exact hvImpl (by rw [h, Real.log_one, neg_zero])
    have hb2 : (Function.support fun v : FinitePlace E =>
        ((r : ℝ) * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E))).Finite :=
      hsupp.subset fun v hvImpl => by
        rw [Function.mem_support] at hvImpl ⊢
        intro h
        exact hvImpl (by rw [h, mul_zero])
    have hF :
        ∑ᶠ v : FinitePlace E, Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • hValuePos_30 v.1).det)
        = ∑ᶠ v : FinitePlace E, -Real.log (placeInProof_2 (T.fin v) X (fun i => up (b' i)) N w f)
          - (r * (N + 1)) * (finrank ℚ E * Real.log (N.factorial : ℕ)) := by
      rw [finsum_congr hFinitePlace_2, finsum_add_distrib ha hb2, ← mul_finsum, hprodImpl]
      ring
    have key : (r : ℝ) * δ * (finrank ℚ E * (AdImpl * ((ht fun i => up (b' i)) + 1)))
        ≤ finrank ℚ E * (ε * ((ht fun i => up (b' i)) + 1)) := by
      have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
      have e1 : (r : ℝ) * δ * AdImpl * ((ht fun i => up (b' i)) + 1)
          ≤ ε * ((ht fun i => up (b' i)) + 1) :=
        mul_le_mul_of_nonneg_right hAevalEqNeZero (by linarith)
      calc _ = (finrank ℚ E : ℝ) * ((r : ℝ) * δ * AdImpl * ((ht fun i => up (b' i)) + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 hd
    have hsum' := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ r * δ by positivity)
    rw [hexpImpl, hm] at hI
    linarith [hI, hF, key, hsum']

end Arithmetic.Parshin.ConeFintypeDecEqLabelData.SubResPrimesWordData

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.ConeFintypeDecEqLabelData

theorem placeMvPolynomial : LamConditionCondition_11 := fun g m =>
  SubResPrimesWordData.logFactorial_9 g.place (applyNatCastLeOne g.val g.valInProof_5 (mvPolynomialInProof_168 g.aevalEqAlgebraMap g.val g.valInProof_3.eq valCondition)) m intermediateFieldIntermediateField
    (SubResPrimesWordData.funPropPart g.place) (hpreimageSubPlace g.aevalEqAlgebraMap g.valInProof_3.eq (valCondition_4 g.aevalEqAlgebraMap g.val) valCondition_3)

end Arithmetic.EffectiveFormImpl
