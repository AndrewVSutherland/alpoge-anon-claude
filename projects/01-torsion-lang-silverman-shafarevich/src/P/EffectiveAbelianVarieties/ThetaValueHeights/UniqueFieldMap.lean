import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.FourPosOfNeZero
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExistsToAlgebraToRatAlgHom
import P.EffectiveAbelianVarieties.TraceHeightBounds.FinrankLeLog2

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module SubgroupRingAutMatrixActionData Finset

namespace IndexLatticeConditionCondition

theorem existsCompApplySmulApply {ι : Type} {σ : RingAut ℂ} {v w : ι → ℂ} {c : ℂ} (c₀ : c ≠ 0) (hvImpl : v = c • w)
    (hw : ∀ b, σ (w b) = w b) : ∃ κ : ℂ, σ ∘ v = κ • v :=
  ⟨σ c / c, funext fun b => by
    simp only [hvImpl, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, hw]
    field_simp⟩

theorem logBound_646 (S T : Finset ℕ) :
    ∑ p ∈ S ∪ T, Real.log p ≤ ∑ p ∈ S, Real.log p + ∑ p ∈ T, Real.log p := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)

theorem factorialBound_45 {e C : ℕ → ℕ → ℕ} {d t g k : ℕ} (hg : g ≤ t) (hk : k ≤ t) :
    (computableInProof_4 (factorialInProof_35 g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * factorialInProof g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * factorialInProof_35 g k d + 2) * sumRangeBound e C g (2 * factorialInProof g) (factorialInProof_35 g k d)) *
        (factorialInProof_35 g k d * (2 * factorialInProof g) ^ 2) + factorialInProof_35 g k d ≤ rangeFactorial_7 e C d t := by
  let f : ℕ → ℕ → ℕ := fun g k =>
    (computableInProof_4 (factorialInProof_35 g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * factorialInProof g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * factorialInProof_35 g k d + 2) * sumRangeBound e C g (2 * factorialInProof g) (factorialInProof_35 g k d)) *
        (factorialInProof_35 g k d * (2 * factorialInProof g) ^ 2) + factorialInProof_35 g k d
  have e : rangeFactorial_7 e C d t = ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k := rfl
  rw [e]
  exact (Finset.single_le_sum (f := fun k => f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega)))

theorem normLeEval {η fL N2 M2 sc FrameCondition_2 D hDivMem slope h0 hn T lb : ℝ} (specCommRingCat_9 : 0 ≤ η) (hFLNonneg : 0 ≤ fL) (mvPolynomialLam : fL ≤ D)
    (hN2Nonneg : 0 ≤ N2) (hM2Nonneg : 0 ≤ M2) (tEq : 0 ≤ sc) (hSlopeNonneg : 0 ≤ slope) (hValueNonneg_168 : 0 ≤ hDivMem) (hFrameConditionNonneg_2 : 0 ≤ FrameCondition_2)
    (hH0Nonneg : 0 ≤ h0) (D₀ : 0 ≤ D) (low : 1 + h0 ≤ sc * (fL * (N2 * η))) (hn₀ : hn ≤ h0)
    (hT : T = (slope + 2 * hDivMem + 2) * (M2 + (FrameCondition_2 * D + 2) * sc) * (D * N2) + D) (maxBound : T ≤ lb) :
    hn ≤ lb * η ∧ ∀ l2Impl s1 s2 : ℝ, l2Impl ≤ 1 → s1 ≤ 2 * hDivMem * hn →
      s2 ≤ slope * (fL * (N2 * η) * M2 + h0 + FrameCondition_2 * D + 1) → 1 + (l2Impl + s1 + s2) ≤ lb * η := by
  set η' := fL * (N2 * η) with existsCongr
  have hSlope : 0 ≤ η' := by positivity
  set Q := (M2 + (FrameCondition_2 * D + 2) * sc) * η' with hQ
  have one : 1 ≤ sc * η' := by linarith
  have hMulIdentity_272 : 0 ≤ sc * η' := by positivity
  have hMulEqBy_179 : sc * η' ≤ Q := by
    rw [hQ]
    nlinarith [mul_nonneg hM2Nonneg hSlope, mul_nonneg (by positivity : (0 : ℝ) ≤ FrameCondition_2 * D + 1) hMulIdentity_272]
  have hFrameConditionEqBy_3 : η' * M2 + h0 + FrameCondition_2 * D + 1 ≤ Q := by
    rw [hQ]
    nlinarith [mul_le_mul_of_nonneg_left one (by positivity : (0 : ℝ) ≤ FrameCondition_2 * D)]
  set A := slope + 2 * hDivMem + 2 with hA
  have A₁ : 1 ≤ A := by rw [hA]; linarith
  have Q₀ : 0 ≤ Q := le_trans (le_trans zero_le_one one) hMulEqBy_179
  have univFilter_2 : A * Q ≤ lb * η := by
    have P₀ : 0 ≤ A * (M2 + (FrameCondition_2 * D + 2) * sc) := by positivity
    have h1 : η' ≤ D * N2 * η := by
      rw [existsCongr, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mvPolynomialLam hN2Nonneg) specCommRingCat_9
    have step : A * Q ≤ A * (M2 + (FrameCondition_2 * D + 2) * sc) * (D * N2 * η) := by
      rw [hQ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 P₀
    have h2 : T * η ≤ lb * η := mul_le_mul_of_nonneg_right maxBound specCommRingCat_9
    rw [hT] at h2
    nlinarith [mul_nonneg D₀ specCommRingCat_9]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right A₁ Q₀], fun l2Impl s1 s2 hl hs1 hs2Impl => ?_⟩
  have d1 : s2 ≤ slope * Q := hs2Impl.trans (mul_le_mul_of_nonneg_left hFrameConditionEqBy_3 hSlopeNonneg)
  have d2 : s1 ≤ 2 * hDivMem * Q := hs1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have : A * Q = slope * Q + 2 * hDivMem * Q + 2 * Q := by rw [hA]; ring
  linarith

end IndexLatticeConditionCondition

open IndexLatticeConditionCondition

theorem uniqueFieldMap : AddSubgroupActionCondition → EvenValuationIdentityCondition → IndexAddSubgroupCondition → MatrixNumberFieldCondition_3 → EvenFactorialCondition → PrimeMatrixCondition_11 →
    NumberFieldLogCondition_7 → IndexLatticeConditionCondition := by
  intro unique field rules bound comapBound red mvPolynomialLeFinrank e C elimInProof_3 g k Γ X d t a η g₀ hgt i₀ hd fixed height uniqueField
  have specCommRingCat_9 : 0 ≤ η := height.1
  set N := 2 * factorialInProof g with hN
  have four : 4 ∣ N := ⟨2 ^ (g + 3) * (g + 2).factorial, by simp only [hN, factorialInProof]; ring⟩
  obtain ⟨hMapOfNatIdentity, hFactorial_2⟩ : ∃ c, c * 8 = N := ⟨2 ^ (g + 2) * (g + 2).factorial, by simp only [hN, factorialInProof]; ring⟩
  have N₀ : N ≠ 0 := by simp only [hN, factorialInProof]; positivity
  have hPosOfNeZeroIdentity_16 : 0 < hMapOfNatIdentity := Nat.pos_of_ne_zero fun h => N₀ (by rw [← hFactorial_2, h, zero_mul])
  have even : Even N := even_two_mul _
  set D := factorialInProof_35 g k d with hD
  obtain ⟨rat, -, hRatField⟩ := field g k Γ X N N₀ even
  obtain ⟨L, _, _, i, hL, rep⟩ := hRatField d i₀ hd
  have hL' : finrank ℚ L ≤ D := hL
  have fix (j : ℕ) : X.ArithmeticAbelianHeightsCondition_2 (j • a) := by
    rcases Nat.eq_zero_or_pos j with rfl | j₀
    · intro σ
      simpa [valueEqZero_101] using (unique g k Γ X σ).2.1 0 0 (by rw [QuotientAddGroup.mk_zero, map_zero])
    · exact ((rules g k Γ X a η fixed).2 j _ j₀.ne' (by rw [sub_self]; exact zero_mem _)).1
  choose y hy using fun j : ℕ => rep _ (fix j)
  set a₀ : V (Fin g) := (N : ℝ) • a
  have repr (j : ℕ) : IdealSpanCondition i (y j) (valuationIdentity_4 N X.Ω (j • a₀)) := by
    have e : valuationIdentity_4 N X.Ω (j • a₀) = (valuationIdentity_18 N X.Ω · (j • a)) := funext fun b => by
      simp only [valuationIdentity_18, a₀, smul_comm j (N : ℝ) a]
    rw [e]
    exact hy j
  have fL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set η' : ℝ := finrank ℚ L * (N ^ 2 * η) with existsCongr
  have hSlope : 0 ≤ η' := by positivity
  have rankLePow : FilterAtTopCondition_3 y η' := by
    intro ε ε₀
    filter_upwards [(height.2 N (toLexInProof (Fin g) N) (valuationIdentity_18 N X.Ω) rat) (ε / finrank ℚ L) (by positivity)]
      with j hj
    refine (hj L i (y j) (hy j)).trans (le_of_eq ?_)
    rw [existsCongr]
    field_simp
  have hUnfoldDistinct : rangeRangeBound e C d t ≠ 0 := by unfold rangeRangeBound; positivity
  have dvd : ((rangeBound_7 e C g N D + 2) * N ^ 2).factorial ∣ rangeRangeBound e C d t := by
    unfold rangeRangeBound
    refine Dvd.dvd.mul_left (Nat.factorial_dvd_factorial ?_) 2
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show g < t + 1 by omega)))
    exact Finset.single_le_sum (f := fun k' => (rangeBound_7 e C g (2 * factorialInProof g) (factorialInProof_35 g k' d) + 2) *
      (2 * factorialInProof g) ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show k < t + 1 by omega))
  obtain ⟨eqOrNeEvalGt, keep⟩ := comapBound g k Γ X (rangeRangeBound e C d t) N (rangeBound_7 e C g N D) a N₀ even hUnfoldDistinct dvd uniqueField
  obtain ⟨hBoundElim_2, hBoundElim⟩ := bound e C g N D X.Ω a₀ L i y η' elimInProof_3 g₀ le_rfl four X.pNeEval hL' repr rankLePow eqOrNeEvalGt
  set dimForAllData : toLexInProof (Fin g) 8 → L := y 0 ∘ mulLtMulOfPosLeft hPosOfNeZeroIdentity_16 hFactorial_2
  have finrankIdentity_2 : IdealSpanCondition i dimForAllData (intermediateFieldInProof_3 8 X.Ω) := by
    obtain ⟨κ, infinitePlaceInProof, hκ⟩ := repr 0
    rw [zero_smul] at hκ
    refine ⟨κ, infinitePlaceInProof, funext fun b => ?_⟩
    rw [intermediateFieldEqValuation hPosOfNeZeroIdentity_16 hFactorial_2 X.pNeEval.1, hκ]
    rfl
  have hynImpl : logHeight dimForAllData ≤ logHeight (y 0) := logHeight_comp_le _ _
  set M := (16 * (N * k) ^ 2) ^ g
  set μ : ℝ := η' * (M : ℝ) ^ 2 + logHeight (y 0) + 4 ^ g * D with hμ
  have hFinsuppIdentity (j : Fin M) : logHeight (y j) ≤ μ := by
    have hj : ((j : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr; exact_mod_cast j.2.le
    refine (hBoundElim j).trans ?_
    rw [hμ]
    gcongr
  have M₀ : 0 < M := Nat.pos_of_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (mul_ne_zero N₀ X.ne_zero))))
  have μ₀ : 0 ≤ μ := (logHeight_nonneg _).trans (hFinsuppIdentity ⟨0, M₀⟩)
  obtain ⟨F, _, _, f, x, -, metricStrictBound, hx⟩ := finrankLeLog_5 (α := Fin M) (y := fun j => y j) hL' μ₀ hFinsuppIdentity
  obtain ⟨S₁, s₁, hToLex⟩ := (mvPolynomialLeFinrank L).1 (toLexInProof (Fin g) 8) dimForAllData
  obtain ⟨S₂, s₂, hSpecMapEqCover⟩ := (mvPolynomialLeFinrank F).2.1
  have arith := normLeEval (η := η) (fL := finrank ℚ L) (N2 := (N : ℝ) ^ 2) (M2 := (M : ℝ) ^ 2)
    (sc := ((sumRangeBound e C g N D : ℕ) : ℝ)) (FrameCondition_2 := 4 ^ g) (D := D) (hDivMem := 64 ^ g)
    (slope := computableInProof_4 D) (h0 := logHeight (y 0)) (hn := logHeight dimForAllData)
    (T := (((computableInProof_4 D + 2 * 64 ^ g + 2) * (M ^ 2 + (4 ^ g * D + 2) * sumRangeBound e C g N D) *
      (D * N ^ 2) + D : ℕ) : ℝ))
    (lb := rangeFactorial_7 e C d t) specCommRingCat_9 fL.le (by exact_mod_cast hL') (by positivity) (by positivity) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by positivity) (by positivity) (logHeight_nonneg _) (by positivity) hBoundElim_2 hynImpl
    (by push_cast; ring) (by exact_mod_cast factorialBound_45 (by omega) (by omega))
  have rootInProof : logHeight dimForAllData ≤ rangeFactorial_7 e C d t * η := arith.1
  refine ⟨⟨L, inferInstance, inferInstance, i, dimForAllData, finrankIdentity_2, ?_, rootInProof⟩, {2} ∪ S₁ ∪ S₂, ?_, ?_⟩
  · exact hL'.trans (le_trans (Nat.le_add_left _ _) (factorialBound_45 (e := e) (C := C) (by omega) (by omega)))
  · intro e' p _ ι σ γ hp hσ hγ
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hp
    obtain ⟨⟨p₂, p₁⟩, p₂'⟩ := hp
    obtain ⟨mvPolynomialEval_46, algebraMapCoordBlowupChartRing⟩ := IndexLatticeConditionCondition.existsToAlgebraToRatAlgHom i e'
    obtain ⟨hMap_301, mvPolynomialInProof_1026⟩ := IndexLatticeConditionCondition.existsToAlgebraToRatAlgHom (i.comp f) e'
    have mvPolynomialIff : X.DifferentiableOnIccCondition σ (valuationIdentity_18 N X.Ω) := keep σ fixed fun j hj => by
      obtain ⟨κ₁, hPair_2, h₁⟩ := hy j
      obtain ⟨κ₂, hSlope_2, h₂⟩ := (hx ⟨j, hj⟩).1
      refine existsCompApplySmulApply (w := i ∘ f ∘ x ⟨j, hj⟩) (mul_ne_zero hPair_2 ((map_ne_zero i).2 hSlope_2)) ?_ fun b => ?_
      · rw [h₁]
        funext b
        have := congrFun h₂ b
        simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this ⊢
        rw [this, map_mul]
        ring
      · have e₁ := RingHom.congr_fun mvPolynomialInProof_1026 (x ⟨j, hj⟩ b)
        simp only [RingHom.comp_apply, Function.comp_apply] at e₁ ⊢
        rw [← e₁, hσ, hSpecMapEqCover p hMap_301 ι γ p₂' hγ]
    refine fourPosOfNeZero red N₀ four rat.form p₂ hσ hγ (y := mvPolynomialEval_46 ∘ dimForAllData) ?_ ?_ mvPolynomialIff
    · obtain ⟨κ, infinitePlaceInProof, hκ⟩ := finrankIdentity_2
      refine ⟨κ, infinitePlaceInProof, hκ.trans (funext fun b => ?_)⟩
      simp only [Pi.smul_apply, Function.comp_apply, ← algebraMapCoordBlowupChartRing, RingHom.comp_apply]
    · intro b b' hb hb'
      exact hToLex p (ι.comp mvPolynomialEval_46) p₁ b b' (fun h => hb (by simp [h])) (fun h => hb' (by simp [h]))
  · have s : ∑ p ∈ {2} ∪ S₁ ∪ S₂, Real.log p ≤ Real.log 2 + ∑ p ∈ S₁, Real.log p + ∑ p ∈ S₂, Real.log p := by
      refine (logBound_646 _ _).trans (add_le_add ((logBound_646 _ _).trans (le_of_eq ?_)) le_rfl)
      rw [Finset.sum_singleton, Nat.cast_ofNat]
    have card : (Fintype.card (toLexInProof (Fin g) 8) : ℝ) = 64 ^ g := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow]
      norm_num
    rw [card] at s₁
    have existsAdjoinRange_2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have := arith.2 (Real.log 2) (∑ p ∈ S₁, Real.log p) (∑ p ∈ S₂, Real.log p) existsAdjoinRange_2 s₁
      (s₂.trans (by rw [hμ, existsCongr] at metricStrictBound; exact metricStrictBound))
    linarith

end ExplicitAbelianVarieties.ThetaHeights
