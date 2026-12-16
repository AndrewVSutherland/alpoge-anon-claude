module
public import P.SerreUniformityBounds.TorsionPointValuations.ValuationIdentity
public import P.SerreUniformityBounds.TorsionPointValuations.PowEqAdd
public import P.SerreUniformityBounds.TorsionPointValuations.XRepIdentity
public import P.SerreUniformityBounds.TorsionPointValuations.AbsoluteValueHfdef
public import P.SerreUniformityBounds.TorsionPointValuations.ValuationValuation

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

open XRepWeierstrassCurveTheory

section Main

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma valuationLtR_2 {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < r)
    (hb : w.valuation L b < r) : w.valuation L (a + b) < r :=
  Valuation.map_add_lt _ ha hb

private lemma valuationLtOne_33 {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a ≤ 1)
    (hb : w.valuation L b < r) : w.valuation L (a * b) < r := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

private lemma valuationLtR {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < 1)
    (hb : w.valuation L b ≤ r) (hr : r ≠ 0) : w.valuation L (a * b) < r := by
  rw [map_mul]
  calc w.valuation L a * w.valuation L b ≤ w.valuation L a * r := by gcongr
    _ < 1 * r := mul_lt_mul_of_pos_right ha (zero_lt_iff.2 hr)
    _ = r := one_mul r

private lemma valuationLeOne_42 {a c : L} (h : w.valuation L (a - c) < 1) (hc : w.valuation L c ≤ 1) :
    w.valuation L a ≤ 1 := by
  have e : a = (a - c) + c := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h.le hc)

omit [NumberField L] in
private lemma xRepIdentity_24 {E : WeierstrassCurve L} {P Q : E.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h₁ =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' h₂ =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
      rw [h]

end Main

section Final

private lemma xRepIdentity_16 {F L : Type} [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F)
    (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (baseChangeToAffine_5 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    change (baseChangeToAffine_5 W σ 0).xRep 0 = σ ((0 : (W.baseChange L).toAffine.Point).xRep 0)
    rw [map_zero, Affine.Point.xRep_zero]; simp
  | some x y h => rfl

private lemma powEqZero_33 {L : Type} [Field L] {ξ : L} (hξ : IsPrimitiveRoot ξ 12) :
    (ξ ^ 3) ^ 2 + 1 = 0 := by
  have h12 : ξ ^ 12 = 1 := hξ.pow_eq_one
  have h6Impl : ξ ^ 6 ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have : (ξ ^ 6 - 1) * (ξ ^ 6 + 1) = 0 := by linear_combination h12
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) h6Impl
  · linear_combination h

private lemma leOfDvd {p : ℕ} (hPBound : 5 ≤ p) {c : ℤ} (hc0 : 0 < c) (hc : c ≤ 3)
    (h : (p : ℤ) ∣ c) : False := by
  have := Int.le_of_dvd hc0 h
  omega

theorem hcBaseChange : CorollariesCondition_371 := by
  intro hI hJImpl F L _ _ _ _ W p T w ξ hΔ hp hPBound hT hξ lmulCharpoly_4
  obtain ⟨h6Impl, hc', σ, hσ, cardInProof_130, S, hS, hSLeStep⟩ := lmulCharpoly_4
  have hBaseChangeEqAlgebraMap : (W.baseChange L).Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).2 hΔ
  have hValueNonneg_26 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hBaseChangeEqAlgebraMap
  have hc : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    have e1 : algebraMap F L (W.c₄ ^ 3 / W.Δ) =
        (W.baseChange L).c₄ ^ 3 / (W.baseChange L).Δ := by
      simp [WeierstrassCurve.baseChange]
    rw [e1, map_div₀] at hc'
    calc w.valuation L ((W.baseChange L).c₄ ^ 3)
        = w.valuation L ((W.baseChange L).c₄ ^ 3) / w.valuation L (W.baseChange L).Δ *
          w.valuation L (W.baseChange L).Δ := (div_mul_cancel₀ _ hValueNonneg_26).symm
      _ ≤ 1 * w.valuation L (W.baseChange L).Δ := by gcongr
      _ = _ := one_mul _
  have hG : SubmoduleNumberFieldCondition w (W.baseChange L) p := ⟨hBaseChangeEqAlgebraMap, hp, hPBound, h6Impl, hc⟩
  obtain ⟨v2, v3, -⟩ := valuationIdentity_44 w p h6Impl
  have h12 : w.valuation L 12 = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, v2, v3]; simp
  have hAddSubgroupIdentity_4 : baseChangeToAffine_5 W σ T ∈ AddSubgroup.zmultiples T := cardInProof_130
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hAddSubgroupIdentity_4
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have hT0Impl : T ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hT; exact hp.one_lt.ne hT
  obtain ⟨k, hk, hValuationIdentity_3⟩ := valuationIdentity_108 hI hJImpl hG T hT
  set P₀ := k • T with optionEquivLeftInProof_10
  have hcop : Nat.Coprime p k := by
    rcases hk with rfl | rfl
    · exact Nat.coprime_one_right p
    · exact (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
  have hAddOrderOfIdentity_6 : addOrderOf P₀ = p := by
    have hc2Impl : (addOrderOf T).Coprime k := by rw [hT]; exact hcop
    rw [optionEquivLeftInProof_10, hc2Impl.addOrderOf_nsmul, hT]
  have isOfFinAddOrderInProof_6 : ∀ m : ℤ, p • (m • P₀) = 0 := by
    intro m; rw [smul_comm, optionEquivLeftInProof_10, smul_comm p k T, hpT, smul_zero, smul_zero]
  have hdvd : ∀ m : ℤ, m • P₀ = 0 → (p : ℤ) ∣ m := by
    intro m hm; rw [← hAddOrderOfIdentity_6]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hm
  have hP₀ : p • P₀ = 0 := by simpa using isOfFinAddOrderInProof_6 1
  have hValueNeZero_45 : P₀ ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hAddOrderOfIdentity_6; exact hp.one_lt.ne hAddOrderOfIdentity_6
  have hXRep_17 : baseChangeToAffine_5 W σ P₀ = n • P₀ := by
    rw [optionEquivLeftInProof_10, map_nsmul, ← hn, smul_comm]
  have hMulIdentity_347 : ∀ m : ℤ, baseChangeToAffine_5 W σ (m • P₀) = (m * n) • P₀ := by
    intro m; rw [map_zsmul, hXRep_17, smul_smul]
  have hValuationIdentity_5 := valuationIdentity_64 hI hJImpl hG P₀ hP₀ hValueNeZero_45
  have hValueNeZero_17 : w.valuation L (toAffinePoint_28 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at hValuationIdentity_3; exact hValueNonneg_26 hValuationIdentity_3.symm
  have hValueNonneg_21 : w.valuation L (toAffinePoint_30 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at hValuationIdentity_5; exact hValueNonneg_26 hValuationIdentity_5.symm
  have hMatrixDetDistinct_2 : toAffinePoint_28 _ P₀ ≠ 0 := by simpa using hValueNeZero_17
  have hNeDistinct_8 : toAffinePoint_30 _ P₀ ≠ 0 := by simpa using hValueNonneg_21
  have hXLeMax : ∀ P : (W.baseChange L).toAffine.Point, p • P = 0 →
      w.valuation L (toAffinePoint_28 _ P) ≤ w.valuation L (toAffinePoint_28 _ P₀) := by
    intro P hP
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [hValuationIdentity_3]; exact (valuationBound_55 hI hG P hP).1
  have hQDistinct_4 : ∀ P Q : (W.baseChange L).toAffine.Point, p • P = 0 → p • Q = 0 → P ≠ 0 → Q ≠ 0 →
      w.valuation L (toAffinePoint_28 _ P - toAffinePoint_28 _ Q) < w.valuation L (toAffinePoint_28 _ P₀) →
      w.valuation L (toAffinePoint_30 _ P - toAffinePoint_30 _ Q) < w.valuation L (toAffinePoint_30 _ P₀) → P = Q := by
    intro P Q hP hQ hP0 hAevalGtElim hx hy
    refine pEqQ_10 hJImpl hG P Q hP hQ hP0 hAevalGtElim ?_ ?_
    · rw [← hValuationIdentity_3]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [← hValuationIdentity_5]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  obtain ⟨α, hEqCOfNatDegreeEqZeroIdentity⟩ : ∃ α, α = toAffinePoint_28 _ (baseChangeToAffine_5 W σ P₀) / toAffinePoint_28 _ P₀ := ⟨_, rfl⟩
  obtain ⟨χ, hRangeRestrict⟩ : ∃ χ, χ = toAffinePoint_30 _ (baseChangeToAffine_5 W σ P₀) / toAffinePoint_30 _ P₀ := ⟨_, rfl⟩
  have E1Impl : ∀ P, p • P = 0 →
      w.valuation L (toAffinePoint_28 _ (baseChangeToAffine_5 W σ P) - α * toAffinePoint_28 _ P) <
        w.valuation L (toAffinePoint_28 _ P₀) := by
    intro P hP; rw [hEqCOfNatDegreeEqZeroIdentity]; exact valuationStrictBound_9 hI hG hσ P₀ hValuationIdentity_3 P hP
  have E2 : ∀ P, p • P = 0 →
      w.valuation L (toAffinePoint_30 _ (baseChangeToAffine_5 W σ P) - χ * toAffinePoint_30 _ P) <
        w.valuation L (toAffinePoint_30 _ P₀) := by
    intro P hP; rw [hRangeRestrict]; exact valuationStrictBound_11 hI hJImpl hG hσ P₀ hP₀ hValueNeZero_45 P hP
  have hX1 : toAffinePoint_28 _ (baseChangeToAffine_5 W σ P₀) = α * toAffinePoint_28 _ P₀ := by rw [hEqCOfNatDegreeEqZeroIdentity, div_mul_cancel₀ _ hMatrixDetDistinct_2]
  have hHahnSeriesIdentity : toAffinePoint_30 _ (baseChangeToAffine_5 W σ P₀) = χ * toAffinePoint_30 _ P₀ := by rw [hRangeRestrict, div_mul_cancel₀ _ hNeDistinct_8]
  have hP1 : baseChangeToAffine_5 W σ P₀ = n • P₀ := hXRep_17
  have hP2 : baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀) = (n * n) • P₀ := by rw [hP1, hMulIdentity_347]
  have hdimLe : baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀)) = (n * n * n) • P₀ := by rw [hP2, hMulIdentity_347]
  have t1 : p • baseChangeToAffine_5 W σ P₀ = 0 := by rw [hP1]; exact isOfFinAddOrderInProof_6 n
  have t2 : p • baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀) = 0 := by rw [hP2]; exact isOfFinAddOrderInProof_6 _
  have hXRep_21 := E1Impl T hpT
  have hxTImpl : T.xRep 0 = 1 → (p : ℤ) ∣ n - 1 ∨ (p : ℤ) ∣ n + 1 := by
    intro h1
    have hx : (baseChangeToAffine_5 W σ T).xRep = T.xRep := by
      refine xRepIdentity_24 (valueNeZero_176 W σ hT0Impl) hT0Impl ?_
      rw [xRepIdentity_16, h1, map_one]
    have hd : ∀ c : ℤ, c • T = 0 → (p : ℤ) ∣ c := by
      intro c hc; rw [← hT]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hc
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hx with h | h
    · left; apply hd; rw [sub_smul, hn, h, one_smul, sub_self]
    · right; apply hd; rw [add_smul, hn, h, one_smul, neg_add_cancel]
  have hValuation_14 : ∀ c : L, w.valuation L c < 1 → ∀ P, p • P = 0 →
      w.valuation L (c * toAffinePoint_28 _ P) < w.valuation L (toAffinePoint_28 _ P₀) :=
    fun c hc P hP => valuationLtR hc (hXLeMax P hP) hValueNeZero_17
  have hv1 : ∀ c : L, w.valuation L c ≤ 1 → w.valuation L (c - 1) ≤ 1 := fun c hc =>
    le_trans (Valuation.map_sub _ _ _) (max_le hc (by simp))
  rcases valuationIdentity_112 hI hJImpl hG hσ P₀ hP₀ hValueNeZero_45 hValuationIdentity_3 S hS hSLeStep ξ hξ with
    ⟨hα, hχ, hc4Impl, hj⟩ | ⟨θ, hθ, hα, hχ, hc6Impl, hj⟩
  ·
    rw [← hEqCOfNatDegreeEqZeroIdentity] at hα
    rw [← hRangeRestrict] at hχ
    have hα1 : w.valuation L α ≤ 1 :=
      valuationLeOne_42 (c := -1) (by rwa [sub_neg_eq_add]) (by simp)
    have h2 : baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀) = -P₀ := by
      refine hQDistinct_4 _ _ t2 (by rw [smul_neg, hP₀, neg_zero])
        (valueNeZero_176 W σ (valueNeZero_176 W σ hValueNeZero_45))
        (neg_ne_zero.2 hValueNeZero_45) ?_ ?_
      · rw [(toAffineNegYEq _ P₀).1]
        have e : toAffinePoint_28 _ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀)) - toAffinePoint_28 _ P₀ =
            (toAffinePoint_28 _ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀)) - α * toAffinePoint_28 _ (baseChangeToAffine_5 W σ P₀)) +
              (α + 1) * ((α - 1) * toAffinePoint_28 _ P₀) := by rw [hX1]; ring
        rw [e]
        refine valuationLtR_2 (E1Impl _ t1) (valuationLtR hα ?_ hValueNeZero_17)
        rw [map_mul]; exact mul_le_of_le_one_left' (hv1 α hα1)
      · rw [(toAffineNegYEq _ P₀).2]
        have e : toAffinePoint_30 _ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀)) - -toAffinePoint_30 _ P₀ =
            (toAffinePoint_30 _ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀)) - χ * toAffinePoint_30 _ (baseChangeToAffine_5 W σ P₀)) +
              (χ ^ 2 + 1) * toAffinePoint_30 _ P₀ := by rw [hHahnSeriesIdentity]; ring
        rw [e]
        exact valuationLtR_2 (E2 _ t1) (valuationLtR hχ le_rfl hValueNonneg_21)
    have hdn : (p : ℤ) ∣ n * n + 1 := by
      apply hdvd; rw [add_smul, ← hP2, h2, one_smul, neg_add_cancel]
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = n % p :=
      ⟨(n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have hLogBound_42 : l • T = baseChangeToAffine_5 W σ T := by
      rw [← natCast_zsmul, hl, ← hn]
      have := mod_addOrderOf_zsmul T n
      rwa [hT] at this
    have hZMODEqModModEq : (l : ℤ) ≡ n [ZMOD p] := by rw [hl]; exact Int.mod_modEq n p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + 1 := by
      refine Int.modEq_zero_iff_dvd.1 (((hZMODEqModModEq.pow 2).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      rw [sq]; exact hdn
    obtain ⟨a, b, hab, hDistEqBy_15⟩ := powEqAdd_10 p hp l hdl
    have hValueNonneg_49 : l • T ≠ 0 := by rw [hLogBound_42]; exact valueNeZero_176 W σ hT0Impl
    have hXRepDistinct : T.xRep 0 ≠ 1 := by
      intro h1
      rcases hxTImpl h1 with h | h
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n + 1))
        rw [show n * n + 1 - (n - 1) * (n + 1) = 2 by ring] at this
        exact leOfDvd hPBound (by norm_num) (by norm_num) this
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n - 1))
        rw [show n * n + 1 - (n + 1) * (n - 1) = 2 by ring] at this
        exact leOfDvd hPBound (by norm_num) (by norm_num) this
    have hZImpl : w.valuation L (12 * ((l • T).xRep 0 - (-1) * T.xRep 0) +
        (1 - (-1)) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - (-1) * T.xRep 0) + (1 - (-1)) * (W.baseChange L).b₂ =
          (toAffinePoint_28 _ (baseChangeToAffine_5 W σ T) - α * toAffinePoint_28 _ T) + (α + 1) * toAffinePoint_28 _ T := by
        rw [← hLogBound_42, xRepIdentity_4 _ _ hValueNonneg_49, xRepIdentity_4 _ _ hT0Impl]; ring
      rw [e, ← hValuationIdentity_3]
      exact pow_lt_pow_left₀ (valuationLtR_2 hXRep_21 (hValuation_14 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨1728, a, b, l, ξ ^ 3, ⟨Or.inl ⟨rfl, powEqZero_33 hξ, hab, hdl⟩, hDistEqBy_15⟩,
      by push_cast; exact hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he hvImpl _
    exact xRepIdentity_8 (W.baseChange L) w T l 1728 (ξ ^ 3) (-1)
      (Or.inl ⟨rfl, rfl, hc4Impl⟩) h12 hT0Impl hXRepDistinct hValueNonneg_49 hZImpl L' w' e t₀ C ε T' he hvImpl
  ·
    rw [← hEqCOfNatDegreeEqZeroIdentity] at hα
    rw [← hRangeRestrict] at hχ
    have hPowEqPowMul_2 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have hAlgebraMapIdentity_60 : w.valuation L θ = 1 := by
      refine (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 ?_
      rw [← map_pow, hPowEqPowMul_2, map_one, one_pow]
    have hα1 : w.valuation L α ≤ 1 := valuationLeOne_42 hα hAlgebraMapIdentity_60.le
    obtain ⟨s, hs, hχs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w.valuation L (χ - s) < 1 := by
      rcases hχ with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa [sub_neg_eq_add] using h⟩
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hvs : w.valuation L (s : L) ≤ 1 := by rcases hs with rfl | rfl <;> simp
    have hOneIdentity_22 : w.valuation L χ ≤ 1 := valuationLeOne_42 hχs hvs
    have hsP : ∀ P : (W.baseChange L).toAffine.Point,
        toAffinePoint_28 _ (s • P) = toAffinePoint_28 _ P ∧ toAffinePoint_30 _ (s • P) = s * toAffinePoint_30 _ P := by
      intro P
      rcases hs with rfl | rfl
      · simp
      · refine ⟨by rw [neg_smul, one_smul, (toAffineNegYEq _ P).1], ?_⟩
        rw [neg_smul, one_smul, (toAffineNegYEq _ P).2]; push_cast; ring
    have hα3 : w.valuation L (α ^ 3 - 1) < 1 := by
      have e : α ^ 3 - 1 = (α ^ 2 + α * θ + θ ^ 2) * (α - θ) := by linear_combination hPowEqPowMul_2
      rw [e]
      refine valuationLtOne_33 ?_ hα
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le hα1
      · rw [map_mul, hAlgebraMapIdentity_60, mul_one]; exact hα1
      · rw [map_pow, hAlgebraMapIdentity_60, one_pow]
    have hValuationEqBy_48 : w.valuation L (χ ^ 3 - s) < 1 := by
      have e : χ ^ 3 - s = (χ ^ 2 + s * χ + s * s) * (χ - s) := by
        linear_combination (s : L) * (by exact_mod_cast hss : ((s : L) * s = 1))
      rw [e]
      refine valuationLtOne_33 ?_ hχs
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le hOneIdentity_22
      · rw [map_mul]; exact mul_le_one' hvs hOneIdentity_22
      · rw [map_mul]; exact mul_le_one' hvs hvs
    have h3 : baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀)) = s • P₀ := by
      refine hQDistinct_4 _ _ (by rw [hdimLe]; exact isOfFinAddOrderInProof_6 _) (by rw [smul_comm, hP₀, smul_zero])
        (valueNeZero_176 W σ (valueNeZero_176 W σ (valueNeZero_176 W σ hValueNeZero_45))) ?_ ?_ ?_
      · intro h0
        have := congrArg (toAffinePoint_28 _) h0
        rw [(hsP P₀).1] at this
        exact hMatrixDetDistinct_2 this
      · rw [(hsP P₀).1]
        have e : toAffinePoint_28 _ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀))) - toAffinePoint_28 _ P₀ =
            (toAffinePoint_28 _ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀))) -
              α * toAffinePoint_28 _ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀))) +
              α * (toAffinePoint_28 _ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀)) - α * toAffinePoint_28 _ (baseChangeToAffine_5 W σ P₀)) +
              (α ^ 3 - 1) * toAffinePoint_28 _ P₀ := by rw [hX1]; ring
        rw [e]
        exact valuationLtR_2 (valuationLtR_2 (E1Impl _ t2) (valuationLtOne_33 hα1 (E1Impl _ t1))) (valuationLtR hα3 le_rfl hValueNeZero_17)
      · rw [(hsP P₀).2]
        have e : toAffinePoint_30 _ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀))) - s * toAffinePoint_30 _ P₀ =
            (toAffinePoint_30 _ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀))) -
              χ * toAffinePoint_30 _ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀))) +
              χ * (toAffinePoint_30 _ (baseChangeToAffine_5 W σ (baseChangeToAffine_5 W σ P₀)) - χ * toAffinePoint_30 _ (baseChangeToAffine_5 W σ P₀)) +
              (χ ^ 3 - s) * toAffinePoint_30 _ P₀ := by rw [hHahnSeriesIdentity]; ring
        rw [e]
        exact valuationLtR_2 (valuationLtR_2 (E2 _ t2) (valuationLtOne_33 hOneIdentity_22 (E2 _ t1))) (valuationLtR hValuationEqBy_48 le_rfl hValueNonneg_21)
    have hMulEqBy_244 : (p : ℤ) ∣ n * n * n - s := by
      apply hdvd; rw [sub_smul, ← hdimLe, h3, sub_self]
    have hns : ¬ (p : ℤ) ∣ n - s := by
      intro h
      have h0 : (n - s) • P₀ = 0 := addOrderOf_dvd_iff_zsmul_eq_zero.1 (by rw [hAddOrderOfIdentity_6]; exact h)
      rw [sub_smul, sub_eq_zero, ← hP1] at h0
      have hx := congrArg (toAffinePoint_28 _) h0
      rw [(hsP P₀).1, hX1] at hx
      have hα' : α = 1 := by
        have := mul_right_cancel₀ hMatrixDetDistinct_2 (hx.trans (one_mul _).symm); exact this
      rw [hα'] at hα
      have e : (3 : L) = (2 + θ) * (1 - θ) := by linear_combination hθ
      have : w.valuation L (3 : L) < 1 := by
        rw [e]; refine valuationLtOne_33 ?_ hα
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ hAlgebraMapIdentity_60.le)
        have := v2; simp [this]
      rw [v3] at this; exact lt_irrefl _ this
    have logbInProof_3 : (p : ℤ) ∣ n * n + s * n + 1 := by
      have e : n * n * n - s = (n - s) * (n * n + s * n + 1) := by linear_combination n * hss
      rw [e] at hMulEqBy_244
      rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hMulEqBy_244 with h | h
      · exact absurd h hns
      · exact h
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = s * n % p :=
      ⟨(s * n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have hLogBound_42 : l • T = s • baseChangeToAffine_5 W σ T := by
      rw [← natCast_zsmul, hl, ← hn, smul_smul]
      have := mod_addOrderOf_zsmul T (s * n)
      rwa [hT] at this
    have hZMODEqModModEq : (l : ℤ) ≡ s * n [ZMOD p] := by rw [hl]; exact Int.mod_modEq _ p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + l + 1 := by
      refine Int.modEq_zero_iff_dvd.1 ((((hZMODEqModModEq.pow 2).add hZMODEqModModEq).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      have e : (s * n) ^ 2 + s * n + 1 = n * n + s * n + 1 := by linear_combination (n * n) * hss
      rw [e]; exact logbInProof_3
    obtain ⟨a, b, hab, hDistEqBy_15⟩ := powEqAdd_14 p hp hPBound l hdl
    have hValueNonneg_49 : l • T ≠ 0 := by
      rw [hLogBound_42]; intro h0
      rcases hs with rfl | rfl
      · rw [one_smul] at h0; exact valueNeZero_176 W σ hT0Impl h0
      · rw [neg_smul, one_smul, neg_eq_zero] at h0; exact valueNeZero_176 W σ hT0Impl h0
    have hXRepDistinct : T.xRep 0 ≠ 1 := by
      intro h1
      rcases hxTImpl h1 with h | h
      · have := dvd_sub logbInProof_3 (dvd_mul_of_dvd_left h (n + 1 + s))
        rw [show n * n + s * n + 1 - (n - 1) * (n + 1 + s) = 2 + s by ring] at this
        rcases hs with rfl | rfl
        · exact leOfDvd hPBound (by norm_num) (by norm_num) this
        · exact leOfDvd hPBound (by norm_num) (by norm_num) this
      · have := dvd_sub logbInProof_3 (dvd_mul_of_dvd_left h (n - 1 + s))
        rw [show n * n + s * n + 1 - (n + 1) * (n - 1 + s) = 2 - s by ring] at this
        rcases hs with rfl | rfl
        · exact leOfDvd hPBound (by norm_num) (by norm_num) this
        · exact leOfDvd hPBound (by norm_num) (by norm_num) this
    have hZImpl : w.valuation L (12 * ((l • T).xRep 0 - θ * T.xRep 0) +
        (1 - θ) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - θ * T.xRep 0) + (1 - θ) * (W.baseChange L).b₂ =
          (toAffinePoint_28 _ (baseChangeToAffine_5 W σ T) - α * toAffinePoint_28 _ T) + (α - θ) * toAffinePoint_28 _ T := by
        rw [← (hsP (baseChangeToAffine_5 W σ T)).1, ← hLogBound_42, xRepIdentity_4 _ _ hValueNonneg_49, xRepIdentity_4 _ _ hT0Impl]; ring
      rw [e, ← hValuationIdentity_3]
      exact pow_lt_pow_left₀ (valuationLtR_2 hXRep_21 (hValuation_14 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨0, a, b, l, θ, ⟨Or.inr ⟨rfl, hθ, hab, hdl⟩, hDistEqBy_15⟩, by push_cast; simpa using hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he hvImpl _
    exact xRepIdentity_8 (W.baseChange L) w T l 0 θ θ
      (Or.inr ⟨rfl, rfl, hc6Impl⟩) h12 hT0Impl hXRepDistinct hValueNonneg_49 hZImpl L' w' e t₀ C ε T' he hvImpl

theorem valuationValuation_5 : NumberFieldWeierstrassCurveCondition_56 :=
  hcBaseChange absoluteValueHfdef valuationValuation

end Final

end Corollaries
