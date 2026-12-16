import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearLieCondition
import P.MumfordTateHeights.ThetaFunctions.CardMatrix
import P.SiegelSubdomainBounds.SiegelReductionTheory.CardFactorial2
import P.MumfordTateHeights.ThetaFunctions.FractionRingAlgebraMap

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem leRfl_6 (addBound_3 : LieSubmoduleCondition) (liftInProof_8 : SiegelOptimalBounds.ContainsSpecialLinearCondition_5) : ContainsSpecialLinearLieCondition_3 := by
  intro g c c0 R₀ hR hκ hcR
  obtain ⟨C, A, b1Impl, hA, liftInProof_8⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ SiegelOptimalBounds.E 12 R₀ ∧ C ≤ A ∧ SiegelOptimalBounds.FlipConditionCondition g c C :=
    ⟨_, _, le_rfl, le_rfl, liftInProof_8 g c R₀ hR hκ c0 hcR⟩
  obtain ⟨a, b2Impl, z1Impl⟩ := ThetaFunctions.Z.submoduleExistsFunFinFinrankSpanEq (idealMvPowerSeries_2 g) _ (hR.E 1) (SiegelOptimalBounds.cardBound_14 hR hκ)
  rw [SiegelOptimalBounds.addIdentity_3] at b2Impl
  refine ⟨A + 2 + a, SiegelOptimalBounds.polynomialIdentity_2 (k := 12) hR (by have := SiegelOptimalBounds.up (k := 12) b2Impl; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound), fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X xNeZeroIsHomogeneousXNotMem hs => ?_⟩⟩
  · obtain ⟨v, hvImpl, idealSpan⟩ := liftInProof_8 𝔩 τ N hr h hd
    have inlInr_2 : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • ThetaFunctions.matrixInProof_44 (ThetaFunctions.isAlgebraicIff v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [ThetaFunctions.matrixInProof_44, ThetaFunctions.comapIffValuation_3, ThetaFunctions.isAlgebraicIff, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, inlInr_2,
        -Fintype.sum_sum_type]
    refine ThetaFunctions.matrixInProof_192 (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [ThetaFunctions.algebraMapIdentity_21]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← ThetaFunctions.singleIdentity_49, ← ThetaFunctions.matrixIdentity_350]
      exact (idealSpan _).1
    · obtain ⟨e, z, e0, hz⟩ := ThetaFunctions.aevalIdentity_34 x
      have : (N : ℚ) • ThetaFunctions.isAlgebraicIff z = ThetaFunctions.isAlgebraicIff (ThetaFunctions.matrixInProof_44 v z) := sub_eq_zero.1 (wEqZero addBound_3 h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (idealSpan z).1) (idealSpan z).2)
      rw [ThetaFunctions.matrixIdentity_350, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ inlInr_2]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (hvImpl _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (ThetaFunctions.nLePow p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (z1Impl 𝔩.toSubmodule X xNeZeroIsHomogeneousXNotMem hs).2 (wEqZero addBound_3 h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem finrankBound_108 (f2 : ThetaFunctions.NumberFieldLamCondition) {g M R₀ : ℕ} (G : SiegelOptimalBounds.ValuationCondition g M R₀) : ∃ C : ℝ, C ≤ SiegelOptimalBounds.E 3 R₀ ∧ ∀ (τ : Pt g) k η,
    MatrixIsSymmHermiteHermiteData (1 / N.polynomialIdentity g) τ → subalgebraInProof M k τ → DerivationMvPolynomialCondition M k τ η → ∀ i j, |ofRealIdentity τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1) := by
  obtain ⟨hR, hκ⟩ := SiegelOptimalBounds.containsSpecialLinearLeR G
  obtain ⟨c, C, δ, polynomialEqMvPolynomial, c0, hcR, B, -, C0, δ0, b1Impl, b2Impl, b3Impl, b4Impl, de⟩ := SiegelOptimalBounds.spanBoundLeExp G
  rw [← polynomialEqMvPolynomial]
  obtain ⟨c', pointSubmoduleLePow, c1, s4Impl⟩ := cardFactorial_3 g c c0 R₀ hR hκ hcR
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c, SiegelOptimalBounds.xLeAdd (k := 2) hR (by
    have := SiegelOptimalBounds.xBound_4 2 b1Impl; have := SiegelOptimalBounds.xBound_4 2 b2Impl; have := SiegelOptimalBounds.xBound_4 2 b3Impl; have := SiegelOptimalBounds.xBound_4 2 b4Impl
    have := SiegelOptimalBounds.xBound_4 2 hcR; have := SiegelOptimalBounds.cardLeMinpoly 2 hκ; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound),
    fun τ k η hr hk ⟨hValuePos_3, s, s0, hs⟩ i j => ?_⟩
  clear b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow hcR hκ hR polynomialEqMvPolynomial G
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, powerSeries⟩ := B.aevalIdentity_3 τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖spanBound M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 powerSeries i hi)) hValuePos_3 (hs i).2.1 (hs i).2.2
    have b : ‖s * spanBound M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖spanBound M τ l‖ * (‖s‖ * ‖spanBound M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖spanBound M τ i‖ * (‖s‖ * ‖spanBound M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have y0Impl := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |aevalEqZero_2 (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg y0Impl) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum y0Impl (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((s4Impl τ hr).2 i j)
  have h5 := abs_sub (ofRealIdentity τ i j + aevalEqZero_2 (τ.map im) i j) (aevalEqZero_2 (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

theorem finrankBoundMulLeMulOfNonnegRight (f2 : ThetaFunctions.NumberFieldLamCondition) : SiegelOptimalBounds.ValuationConditionPolynomial := fun _ _ _ G τ k η h1 h2 h3 i j =>
  let ⟨_, b, H⟩ := finrankBound_108 f2 G
  (H τ k η h1 h2 h3 i j).trans (mul_le_mul_of_nonneg_right (SiegelOptimalBounds.castLeRBound b) (by have := h3.1; positivity))

theorem nLePow_5 (a d N : ℕ) (h : (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a) :
    N ≤ (d + 2) ^ ((2 + (2 * (a + 1) + 1) * (a + 1)) * 2) := by
  obtain rfl | inlInr_2 := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast inlInr_2
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, y1Impl, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have analyticAtInProof := Real.log_nonneg y1Impl
  have l1 := Real.log_le_self (zero_le_one.trans y1Impl)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := ThetaFunctions.nLePow p2 (2 * (a + 1))
  have prodEqMul : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at prodEqMul
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans prodEqMul)), one_le_mul_of_one_le_of_one_le prodEqMul y1Impl]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans prodEqMul) analyticAtInProof)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (powBoundInProof_68 (by positivity) h2 2))

open ThetaFunctions in
theorem existsIsPrimitiveRootPowEqOneIffDvd (a4Impl : CoreConditionRingEquivCondition) (d : StdIntermediateFieldCondition) (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) {g M : ℕ} {c' : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hM : 0 < M) (modelInProof : 4 ∣ M)
    (B : Base g M c' 𝒯) (a1 : FromBlocksMetricCondition g M) (τ : Pt g) (k : snocLast) (σ : ℂ ≃+* ℂ) (hk : subalgebraInProof M k τ) (hσ : submoduleMatrix_2 k σ) :
    ∃ u, SrcTgtCoreConditionToRData σ τ τ u ∧ (SiegelModularVarieties.CoreCondition 4 (u 4) 1 ∨ SiegelModularVarieties.CoreCondition 4 (u 4) (-1)) := by
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast isPrimitiveRoot (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (aMemAlgebraicClosure hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), powIdentity_37] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : SiegelModularVarieties.CoreCondition (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, padicAlgCl_21, h⟩ := mk.val
  replace h : ∀ c, σ (spanBound M τ c) = κ * spanBound M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [depEqAlgHom] at p
    rw [spanBoundEqFinrankIdentity d hk.1, spanBoundEqFinrankIdentity d mk.tgt, ← finrankIdentityIdentity_9 d hk.1, h M _ (by positivity) dvd_rfl, finrankIdentityIdentity_9 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := matrixIff.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, polynomialIdentity, polynomialIdentity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, powerSeries⟩ := B.aevalIdentity_3 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 powerSeries c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * spanBound M τ c₀ / σ (spanBound M τ c₀), div_ne_zero (mul_ne_zero padicAlgCl_21 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [matrixIdentity_3, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have hImpIdentity := (B.idealIdentity_2 γ hγ).imp (coreCondition (modelInProof.mul_left 2)) (coreCondition (modelInProof.mul_left 2))
  have mulLePow : 4 ∣ 2 * M ^ 2 := (modelInProof.pow two_ne_zero).mul_left 2
  have u4 := (coreConditionIff.1 (mk.zModIdentity 4 _ (by positivity) mulLePow)).trans (coreConditionIff.1 (coreCondition mulLePow u1))
  refine ⟨_, (a4Impl g).1 σ _ _ _ _ _ _ mk ((a4Impl g).2 γ τ' mk.tgt hImpIdentity), ?_⟩
  simpa only [coreConditionIff, map_mul, u4, map_one, mul_one] using hImpIdentity

end SiegelModularVarieties.MumfordTateBounds
