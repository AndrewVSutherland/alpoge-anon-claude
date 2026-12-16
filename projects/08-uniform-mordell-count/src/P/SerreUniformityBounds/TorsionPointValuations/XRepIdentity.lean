module
public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace XRepWeierstrassCurveTheory

private lemma valuationIdentity_125 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (h12 : w.valuation L 12 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have := w.valuation_le_one (K := L) (2 : 𝓞 L)
    convert this using 2; rfl
  have h3 : w.valuation L 3 ≤ 1 := by
    have := w.valuation_le_one (K := L) (3 : 𝓞 L)
    convert this using 2; rfl
  have hValuationIdentity_11 : w.valuation L 2 * (w.valuation L 2 * w.valuation L 3) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num; exact h12
  have h23 : w.valuation L 2 * w.valuation L 3 ≤ 1 := mul_le_one' h2 h3
  have hb : w.valuation L 2 * w.valuation L 3 = 1 := by
    refine le_antisymm h23 ?_
    have := mul_le_of_le_one_left' (a := w.valuation L 2 * w.valuation L 3) h2
    rwa [hValuationIdentity_11] at this
  have ha : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    have := mul_le_of_le_one_right' (a := w.valuation L 2) h3
    rwa [hb] at this
  refine ⟨ha, ?_⟩
  rw [ha, one_mul] at hb
  exact hb

private lemma weierstrassCurveAffine_3 {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (ValFrameCondition_2 : WeierstrassCurve L) (P : ValFrameCondition_2.toAffine.Point) :
    (Affine.Point.map (W' := ValFrameCondition_2) (Algebra.ofId L L')
      (P : (ValFrameCondition_2.baseChange L).toAffine.Point)).xRep 0 =
      algebraMap L L' (P.xRep 0) := by
  cases P with
  | zero =>
    change ((0 : (ValFrameCondition_2.baseChange L').toAffine.Point)).xRep 0 = algebraMap L L' 1
    rw [Affine.Point.xRep_zero, map_one]; rfl
  | some h => rfl

private lemma xRepIdentity_7 {K : Type} [Field K] {W : WeierstrassCurve K}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some hP' =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some hQ' =>
      simp only [Affine.Point.xRep_some] at h ⊢
      simpa using h

lemma xRepIdentity_8 {L : Type} [Field L] [NumberField L] (ValFrameCondition_2 : WeierstrassCurve L)
    (w : HeightOneSpectrum (𝓞 L)) (T : ValFrameCondition_2.toAffine.Point) (l : ℕ) (j₀ : ℤ) (θ ρ : L)
    (hcaseImpl : (j₀ = 1728 ∧ ρ = -1 ∧ w.valuation L ValFrameCondition_2.c₄ ^ 3 = w.valuation L ValFrameCondition_2.Δ) ∨
      (j₀ = 0 ∧ ρ = θ ∧ w.valuation L ValFrameCondition_2.c₆ ^ 2 = w.valuation L ValFrameCondition_2.Δ))
    (h12 : w.valuation L 12 = 1) (hT0Impl : T ≠ 0) (coefficientNormInProof : T.xRep 0 ≠ 1)
    (hLogBound_42 : l • T ≠ 0)
    (hZImpl : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * ValFrameCondition_2.b₂) ^ 6 <
      w.valuation L ValFrameCondition_2.Δ) :
    ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (w' : HeightOneSpectrum (𝓞 L'))
      (e : ℕ) (t₀ : L') (C : VariableChange L')
      (ε : (C • ValFrameCondition_2.baseChange L').toAffine.Point ≃+ (ValFrameCondition_2.baseChange L').toAffine.Point)
      (T' : (C • ValFrameCondition_2.baseChange L').toAffine.Point), 0 < e →
      (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) →
      C • ValFrameCondition_2.baseChange L' = weierstrassCurve_2 j₀ t₀ →
      (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : L') ^ 2 * P.xRep 0 + C.r) →
      (ε T').xRep 0 = algebraMap L L' (T.xRep 0) →
        w'.valuation L' ((l • T').xRep 0 - corollariesInProof_9 j₀ (algebraMap L L' θ) (T'.xRep 0)) < 1 := by
  intro L' _ _ _ w' e t₀ C ε T' he hvImpl hC hε hT'
  have hf : Function.Injective (algebraMap L L') := (algebraMap L L').injective
  obtain ⟨h2, h3⟩ := valuationIdentity_125 w h12
  have hu : (C.u : L') ≠ 0 := C.u.ne_zero
  have hb2 : (C • ValFrameCondition_2.baseChange L').b₂ = 0 := by
    rw [hC]; unfold weierstrassCurve_2; split_ifs <;> simp [WeierstrassCurve.b₂]
  rw [variableChange_b₂] at hb2
  have hb2' : (ValFrameCondition_2.baseChange L').b₂ = algebraMap L L' ValFrameCondition_2.b₂ := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  have hr : 12 * C.r = - algebraMap L L' ValFrameCondition_2.b₂ := by
    have hu' : ((C.u⁻¹ : L'ˣ) : L') ^ 2 ≠ 0 := pow_ne_zero _ (C.u⁻¹).ne_zero
    have := (mul_eq_zero.mp hb2).resolve_left hu'
    rw [hb2'] at this
    linear_combination this
  have hValueNeZero_25 : T' ≠ 0 := by
    rintro rfl
    apply coefficientNormInProof
    apply hf
    rw [← hT', map_zero, Affine.Point.xRep_zero, map_one]
    rfl
  set leRflLtPowSelf : (ValFrameCondition_2.baseChange L').toAffine.Point :=
    Affine.Point.map (W' := ValFrameCondition_2) (Algebra.ofId L L') (T : (ValFrameCondition_2.baseChange L).toAffine.Point) with hAddOrderOfEqN
  have hMinpolyNePolynomial : ∀ P : (ValFrameCondition_2.baseChange L).toAffine.Point,
      Affine.Point.map (W' := ValFrameCondition_2) (Algebra.ofId L L') P = 0 → P = 0 := by
    intro P hP
    apply Affine.Point.map_injective (W' := ValFrameCondition_2) (Algebra.ofId L L')
    rw [hP, Affine.Point.map_zero]
  have hXRep_12 : leRflLtPowSelf ≠ 0 := fun h => hT0Impl (hMinpolyNePolynomial _ h)
  have hXRep_16 : ε T' ≠ 0 := by
    intro h; apply hValueNeZero_25; exact ε.injective (h.trans (map_zero ε).symm)
  have hxr : (ε T').xRep = leRflLtPowSelf.xRep := by
    apply xRepIdentity_7 hXRep_16 hXRep_12
    rw [hT', hAddOrderOfEqN, weierstrassCurveAffine_3]
  have hpmImpl := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
  have hAffineIdentity_2 : l • leRflLtPowSelf = Affine.Point.map (W' := ValFrameCondition_2) (Algebra.ofId L L')
      ((l • T : ValFrameCondition_2.toAffine.Point) : (ValFrameCondition_2.baseChange L).toAffine.Point) := by
    rw [hAddOrderOfEqN]
    exact (map_nsmul (Affine.Point.map (W' := ValFrameCondition_2) (Algebra.ofId L L')) l
      (T : (ValFrameCondition_2.baseChange L).toAffine.Point)).symm
  have hPresheafIdentity : ε (l • T') = l • leRflLtPowSelf ∨ ε (l • T') = -(l • leRflLtPowSelf) := by
    rw [map_nsmul]
    rcases hpmImpl with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h, smul_neg])
  have hXRep_14 : l • leRflLtPowSelf ≠ 0 := by
    rw [hAffineIdentity_2]; intro h; exact hLogBound_42 (hMinpolyNePolynomial _ h)
  have hXRep_20 : l • T' ≠ 0 := by
    intro h
    rw [h, map_zero] at hPresheafIdentity
    rcases hPresheafIdentity with h' | h'
    · exact hXRep_14 h'.symm
    · exact hXRep_14 (neg_eq_zero.mp h'.symm)
  have hxl : (ε (l • T')).xRep 0 = algebraMap L L' ((l • T).xRep 0) := by
    have : (ε (l • T')).xRep = (l • leRflLtPowSelf).xRep := by
      rcases hPresheafIdentity with h | h
      · rw [h]
      · rw [h, Affine.Point.xRep_neg]
    rw [this, hAffineIdentity_2, weierstrassCurveAffine_3]
  have e1 := hε _ hXRep_20
  have e2 := hε _ hValueNeZero_25
  rw [hxl] at e1
  rw [hT'] at e2
  have hv' : ∀ x : L, w.valuation L x = 1 → w'.valuation L' (algebraMap L L' x) = 1 := by
    intro x hx; rw [hvImpl, hx, one_pow]
  have h6Impl : w.valuation L 6 = 1 := by
    have : (6 : L) = 2 * 3 := by norm_num
    rw [this, map_mul, h2, h3, one_mul]
  have hValuationEqOne_2 : w'.valuation L' 6 = 1 := by
    have := hv' 6 h6Impl; rwa [map_ofNat] at this
  have hEquivIdentity_7 : w'.valuation L' 12 = 1 := by
    have := hv' 12 h12; rwa [map_ofNat] at this
  have maxInProof_112 : w'.valuation L' (C.u : L') ^ 12 = w.valuation L ValFrameCondition_2.Δ ^ e := by
    rcases hcaseImpl with ⟨rfl, -, hc⟩ | ⟨rfl, -, hc⟩
    · have hc4Impl : (C • ValFrameCondition_2.baseChange L').c₄ = 1296 := by
        rw [hC]; unfold weierstrassCurve_2; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄]; norm_num
      rw [variableChange_c₄] at hc4Impl
      have hBaseChangeEqAlgebraMap_2 : (ValFrameCondition_2.baseChange L').c₄ = algebraMap L L' ValFrameCondition_2.c₄ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      rw [hBaseChangeEqAlgebraMap_2] at hc4Impl
      have key : algebraMap L L' ValFrameCondition_2.c₄ = 6 ^ 4 * (C.u : L') ^ 4 := by
        have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
        linear_combination (C.u : L') ^ 4 * hc4Impl - algebraMap L L' ValFrameCondition_2.c₄ *
          (((C.u⁻¹ : L'ˣ) : L') ^ 3 * (C.u : L') ^ 3 + ((C.u⁻¹ : L'ˣ) : L') ^ 2 * (C.u : L') ^ 2 +
            ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') + 1) * hinv
      have := congrArg (w'.valuation L') key
      rw [hvImpl, map_mul, map_pow, map_pow, hValuationEqOne_2, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 3 e, pow_mul, this, ← pow_mul]
    · have hc6Impl : (C • ValFrameCondition_2.baseChange L').c₆ = 46656 := by
        rw [hC]; unfold weierstrassCurve_2; simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆]; norm_num
      rw [variableChange_c₆] at hc6Impl
      have hBaseChangeEqAlgebraMap_3 : (ValFrameCondition_2.baseChange L').c₆ = algebraMap L L' ValFrameCondition_2.c₆ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      rw [hBaseChangeEqAlgebraMap_3] at hc6Impl
      have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
      have key : algebraMap L L' ValFrameCondition_2.c₆ = 6 ^ 6 * (C.u : L') ^ 6 := by
        have hMulLeOne_2 : (((C.u⁻¹ : L'ˣ) : L') * (C.u : L')) ^ 6 = 1 := by rw [hinv, one_pow]
        linear_combination (C.u : L') ^ 6 * hc6Impl - algebraMap L L' ValFrameCondition_2.c₆ * hMulLeOne_2
      have := congrArg (w'.valuation L') key
      rw [hvImpl, map_mul, map_pow, map_pow, hValuationEqOne_2, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 2 e, pow_mul, this, ← pow_mul]
  have matrixZMod_46 : corollariesInProof_9 j₀ (algebraMap L L' θ) (T'.xRep 0) = algebraMap L L' ρ * T'.xRep 0 := by
    rcases hcaseImpl with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [corollariesInProof_9]
  rw [matrixZMod_46]
  set q := (l • T').xRep 0 - algebraMap L L' ρ * T'.xRep 0 with circleMapInProof_6
  have hq : q * (12 * (C.u : L') ^ 2) = algebraMap L L'
      (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * ValFrameCondition_2.b₂) := by
    simp only [circleMapInProof_6, map_add, map_mul, map_sub, map_ofNat, map_one]
    linear_combination (-12) * e1 + 12 * algebraMap L L' ρ * e2 - (1 - algebraMap L L' ρ) * hr
  have polynomialAeval_26 := congrArg (w'.valuation L') hq
  rw [hvImpl, map_mul, map_mul, map_pow, hEquivIdentity_7, one_mul] at polynomialAeval_26
  have hlt : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * ValFrameCondition_2.b₂) ^ e <
      w'.valuation L' (C.u : L') ^ 2 := by
    apply lt_of_pow_lt_pow_left' 6
    rw [← pow_mul, mul_comm e 6, pow_mul, ← pow_mul _ 2 6, maxInProof_112]
    exact pow_lt_pow_left₀ hZImpl zero_le he.ne'
  by_contra hcon
  have h1 : 1 ≤ w'.valuation L' q := not_lt.mp hcon
  have := le_mul_of_one_le_left' (a := w'.valuation L' (C.u : L') ^ 2) h1
  rw [polynomialAeval_26] at this
  exact absurd hlt (not_lt.mpr this)


end XRepWeierstrassCurveTheory

end Corollaries
