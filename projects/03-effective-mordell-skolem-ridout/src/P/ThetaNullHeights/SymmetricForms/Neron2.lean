module
public import P.ThetaNullHeights.SymmetricForms.FilterConditionGtInl
public import P.ThetaNullHeights.SymmetricForms.SubmoduleMatrixCondition
public import P.EffectiveHeightBounds.WittVectorHeights.HeightEqFinrank

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Fintype Matrix

theorem logNonneg (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero L)
  exact_mod_cast this

theorem logBound_5 {G G' : ℕ → ℕ} (hL : Lift G G') {s s' : ℕ} (hs : s ≤ s') :
    10 * (s + 1) ^ 3 * (G (G s' + 8 * (s' + 1) ^ 3) + 1) ≤ G' s' := by
  have h := hL.1
  have h1 : s' + 1 ≤ G^[2] s' := h.up (i := 1) (by simpa using h.valuationStrictBound_2 s') (by norm_num)
  have h2 : 1000 ≤ G^[2] s' := h.powBoundInProof_7 s'
  have h3 : (s' + 1) ^ 3 ≤ G^[3] s' := h.derivIdealSheafIterate_pow_le h1 (by omega)
  have h4 : 8 * (s' + 1) ^ 3 ≤ G^[4] s' := h.mulLeMax (h.up h2 (by norm_num) |>.trans' (by norm_num)) h3
  have h5 : G s' ≤ G^[4] s' := h.up (i := 1) (by simp) (by norm_num)
  have h6Impl : G s' + 8 * (s' + 1) ^ 3 ≤ G^[5] s' := h.add_memInProof h5 h4
  have h7 : G (G s' + 8 * (s' + 1) ^ 3) ≤ G^[6] s' := h.powBoundInProof_4 h6Impl
  have h8Impl : G (G s' + 8 * (s' + 1) ^ 3) + 1 ≤ G^[7] s' :=
    h.add_memInProof h7 (h.up h2 (by norm_num) |>.trans' (by norm_num))
  have h9Impl : (s + 1) ^ 3 ≤ G^[6] s' :=
    le_trans (Nat.pow_le_pow_left (by omega) 3) (h.up h3 (by norm_num))
  have h10Impl : 10 * (s + 1) ^ 3 ≤ G^[7] s' := h.mulLeMax (h.up h2 (by norm_num) |>.trans' (by norm_num)) h9Impl
  have h11Impl := h.mulLeMax h10Impl h8Impl
  exact hL.le h11Impl (by norm_num)

theorem neron (hA : ValuationConditionConeCondition) (hR : ValuationConditionConeCondition_2) (hB : ValuationConditionNumberField_4) (hC : SubmoduleMatrixCondition_17) :
    LiftCondition := by
  classical
  intro G G' hL hT logHeightInProof_8 depInProof_135 liftInProof_38 hGE s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ hS logHeightInProof_12 hbnImpl hbelowInProof filterInProof_55 s' hs' T ρ
    hleft hρ hEt
  have hTrans := hL.1
  have hcard : card (𝒞.θ ⊕ 𝒞.η) ≤ s' := by have := hS.addLtCard; omega
  have hx1 : x (.inl a₀) = 1 := by rw [filterInProof_55.base, filterInProof_55.one, map_one]
  have hxy : x ∘ Sum.inl = algebraMap L L' ∘ y := funext filterInProof_55.base
  have hMvPolynomialEqZero : G s' ≤ G' s' := hL.le (i := 1) (by simp) (by norm_num)
  rcases hGE s' (𝒞.θ ⊕ 𝒞.η) L' T ρ x (.inl a₀) hcard hρ hEt hx1 with hex | ⟨K, _, _, w, hind, aevalEqPolynomial, v, leMaxRight⟩
  · exact .inl (exceptionalInProof hMvPolynomialEqZero hex)
  set E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk K T _ hind
  let T' : E.τ → 𝒞.θ := fun t => (t.1).getLeft (hleft _ t.2)
  have hT' : Sum.inl ∘ T' = Subtype.val := funext fun t => Sum.inl_getLeft _ _
  have hFilterConditionEqHT : FilterCondition (G s') E w (.inl a₀) (.inl ∘ T') aevalEqPolynomial x v := by rw [hT']; exact leMaxRight
  have hxTImpl : x ∘ Sum.inl ∘ T' = fun t : T => x t := by
    rw [← Function.comp_assoc, Function.comp_assoc x, hT']; rfl
  have he1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have hxe : logHeight (x ∘ Sum.inl) = finrank L L' * logHeight y := by
    rw [hxy]; exact Arithmetic.MatrixConditionSubmonoidSingleData.heightEqFinrank y
  have hdisc := logNonneg L
  have hsG : s ≤ G s' := hs'.trans (hTrans.valuationStrictBound_2 s').le
  rcases isEmpty_or_nonempty T with hE | hNeInProof
  ·
    right
    have hspImpl : Specialises w x := by
      have := specialisesInProof_4 Sum.inl leMaxRight.specialisesGtElim
      exact this
    have hh := hB G hTrans hT (G s') E (𝒞.θ ⊕ 𝒞.η) L' w x hE leMaxRight.evalEqZero_3 hspImpl
    have hy : logHeight y ≤ logHeight x := by
      have h1 : logHeight y ≤ logHeight (x ∘ Sum.inl) := by
        rw [hxe]; nlinarith [logHeight_nonneg y]
      exact h1.trans (logHeight_comp_le _ _)
    have hd : (finrank ℚ L' : ℝ) ≤ s := by exact_mod_cast filterInProof_55.degree
    have hN : 2 * (G^[9] (G s') * s) ≤ G' s' := by
      have a1 : G^[9] (G s') ≤ G^[10] s' := by rw [← Function.iterate_succ_apply]
      have a2 : s ≤ G^[10] s' := hsG.trans (hTrans.up (i := 1) (by simp) (by norm_num))
      have a3 := hTrans.mulLeMax a1 a2
      have a4Impl : 2 ≤ G^[11] s' := (hTrans.up (hTrans.powBoundInProof_7 s') (by norm_num)).trans' (by norm_num)
      exact hL.le (hTrans.mulLeMax a4Impl a3) (by norm_num)
    have hN' : (2 * (G^[9] (G s') * s) : ℝ) ≤ G' s' := by exact_mod_cast hN
    have hpos : 0 ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    have frameInProof_17 : (0 : ℝ) ≤ G^[9] (G s') := Nat.cast_nonneg _
    unfold BelowInProof
    nlinarith
  ·
    obtain ⟨f₀, hf₀⟩ := filterInProof_55.ne_zero.2
    have hExceptionalInl : ∀ {e : ℕ}, e ≤ G' s' → Exceptional e (x ∘ Sum.inl ∘ T') →
        Exceptional (G' s') (fun t : T => x t) := fun he hx => by
      rw [hxTImpl] at hx; exact exceptionalInProof he hx
    have h9Impl : G^[9] (G s') ≤ G' s' := by
      rw [← Function.iterate_succ_apply]; exact hL.le (i := 10) le_rfl (by norm_num)
    rcases hA G hTrans hT s (G s') g 𝒞 𝓗 E L' w a₀ T' aevalEqPolynomial x v E₀ f₀ hS hsG hFilterConditionEqHT filterInProof_55.isOpen
      filterInProof_55.ne_zero.1 hf₀ with hex | ⟨neZeroInProof_17, hDerivativeEqPos, hWBound, htan⟩
    · exact .inl (hExceptionalInl h9Impl hex)
    rcases hR G hTrans hT s (G s') g 𝒞 𝓗 E L' w a₀ T' aevalEqPolynomial x v hS hsG hFilterConditionEqHT with hex | ⟨k, col, hrw, hrx⟩
    · exact .inl (hExceptionalInl h9Impl hex)
    set submoduleMatrix_6 := G s' + 8 * (s' + 1) ^ 3 with hsK
    have hSubmoduleMatrixEqLeAddRight : G s' ≤ submoduleMatrix_6 := Nat.le_add_right _ _
    have hPowEqSqSqrt_3 : s ≤ submoduleMatrix_6 := hsG.trans hSubmoduleMatrixEqLeAddRight
    have hGK : G submoduleMatrix_6 ≤ G' s' := le_trans (by
      have := logBound_5 hL hs'
      nlinarith [Nat.one_le_pow 3 (s + 1) (by omega)]) (logBound_5 hL hs')
    have hdegImpl : finrank ℚ L' ≤ s := filterInProof_55.degree
    have hAlgebraMapEqBy_2 : finrank ℚ L ≤ finrank ℚ L' := by
      rw [← Module.finrank_mul_finrank ℚ L L']
      exact Nat.le_mul_of_pos_right _ Module.finrank_pos
    obtain ⟨hk, hP⟩ := logHeightInProof_8 s g (powLeAdd g n) k 𝒞 𝓗 E.τ L L' y x a₀ E₀ T' v col hS logHeightInProof_12 filterInProof_55 htan hrx
    have hK := depInProof_135 submoduleMatrix_6 g b k 𝒞 𝓗 E L' w a₀ T' aevalEqPolynomial x v E₀ col (sizedInProof hPowEqSqSqrt_3 hS) logHeightInProof_12 (by omega)
      (transLt_4 hPowEqSqSqrt_3 hbelowInProof) (hdegImpl.trans hPowEqSqSqrt_3) (filterCondition_2 hSubmoduleMatrixEqLeAddRight hFilterConditionEqHT) neZeroInProof_17 hDerivativeEqPos ⟨f₀, hWBound⟩ hrw
    dsimp only at hK
    rcases hK with hex | hK
    · exact .inl (hExceptionalInl hGK hex)
    have emptyInProof_10 : FilterCondition submoduleMatrix_6 E (w ∘ Sum.inl) a₀ T' aevalEqPolynomial (algebraMap L L' ∘ y) (fun t => v t ∘ Sum.inl) := by
      rw [← hxy]; exact filterCondition_2 hSubmoduleMatrixEqLeAddRight (filterConditionGtInl hFilterConditionEqHT)
    rcases liftInProof_38 submoduleMatrix_6 𝒞.θ E L L' (w ∘ Sum.inl) a₀ T' aevalEqPolynomial y (fun t => v t ∘ Sum.inl) ((hAlgebraMapEqBy_2.trans hdegImpl).trans hPowEqSqSqrt_3)
      emptyInProof_10 with hex | hG2Impl
    · left
      have := exceptionalGtAlgebraMap (algebraMap L L') hex
      refine hExceptionalInl hGK ?_
      rw [show x ∘ Sum.inl ∘ T' = (algebraMap L L' ∘ y) ∘ T' from by rw [← hxy]; rfl]
      exact this
    right
    unfold logHeightFinrank_3 at hG2Impl
    rw [← hxy] at hG2Impl
    rw [hxe] at hP hK
    have evalPderiv_4 := filterInProof_55.submoduleInProof_202
    have hfr := filterInProof_55.frames
    rw [hxe] at evalPderiv_4 hfr
    have hc0 : (0 : ℝ) ≤ G submoduleMatrix_6 := Nat.cast_nonneg _
    have hSubmoduleMatrixIdentity_98 : (G s : ℝ) ≤ G submoduleMatrix_6 := by exact_mod_cast hTrans.1 hPowEqSqSqrt_3
    have hd0Impl : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
    have hP' : 2 * logHeight (matrixGt (fun e (q : E.τ × 𝓗.E) => 𝓗.conjIdentity x a₀ (v q.1) e q.2) col) +
        (k * (card E.τ - 1 : ℝ) - 1 / (powLeAdd g n + 1 : ℝ)) * (finrank L L' * logHeight y) ≤
        k * logHeight (algebraicIndependentIdentity (x ∘ Sum.inl) fun t => v t ∘ Sum.inl) + G submoduleMatrix_6 * finrank ℚ L' := by
      have := mul_le_mul_of_nonneg_right hSubmoduleMatrixIdentity_98 hd0Impl
      have hc : ((k * (card E.τ - 1) : ℕ) : ℝ) = k * (card E.τ - 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (Fintype.card_pos)]; simp
      linarith
    have hfin := hC s submoduleMatrix_6 g n k 𝒞.k₁ (card E.τ) (G submoduleMatrix_6) (finrank L L') (finrank ℚ L') (logHeight y)
      (Real.log |(discr L : ℝ)|) (Real.log |(discr L' : ℝ)|) _ _ (logHeight fun E => aeval x (𝓗.D E))
      (logHeight fun f => aeval x (𝒞.W f)) hk (by have := hS.addLtCard; omega) (by omega)
      (le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 3)) (Nat.le_add_left _ _)) hc0 he1 (by exact_mod_cast hdegImpl) (logHeight_nonneg y) hdisc hP' hK hG2Impl
      (by linarith [mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ s from le_rfl) hd0Impl])
      (by linarith) (by have := filterInProof_55.discriminant; linarith)
    unfold BelowInProof
    have hfinalImpl : (10 * (s + 1) ^ 3 * (G submoduleMatrix_6 + 1) : ℝ) ≤ G' s' := by exact_mod_cast logBound_5 hL hs'
    linarith

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition
