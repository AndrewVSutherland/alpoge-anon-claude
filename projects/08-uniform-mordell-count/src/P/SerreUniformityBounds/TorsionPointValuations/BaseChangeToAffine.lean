module
public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace XRepWeierstrassCurveTheory

section SchemeBranchSmoothCurveIntegralData

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma mulStrictBound_36 {a b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0) (h : a < b) :
    c * a < c * b := by
  exact mul_lt_mul_of_pos_left h (zero_lt_iff.2 hc)

private lemma aEqOne_2 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 := by
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have := mul_lt_one_of_lt_of_le hlt hb
  rw [h] at this
  exact lt_irrefl _ this

private lemma valuationLeOne_46 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  have := w.valuation_le_one (K := L) (n : 𝓞 L)
  exact_mod_cast this

lemma valuationIdentity_44 (p : ℕ) (h6Impl : w.valuation L (6 * p : L) = 1) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have h2 := valuationLeOne_46 w 2
  have h3 := valuationLeOne_46 w 3
  have hp := valuationLeOne_46 w p
  push_cast at h2 h3
  have e : (6 * p : L) = 2 * (3 * p) := by ring
  rw [e, map_mul, map_mul] at h6Impl
  have hValuationEqMulLeOne : w.valuation L 3 * w.valuation L (p : L) ≤ 1 := mul_le_one' h3 hp
  have a2 := aEqOne_2 h2 hValuationEqMulLeOne h6Impl
  rw [a2, one_mul] at h6Impl
  exact ⟨a2, aEqOne_2 h3 hp h6Impl, by rw [mul_comm] at h6Impl; exact aEqOne_2 hp h3 h6Impl⟩

end SchemeBranchSmoothCurveIntegralData

section Points

variable {L : Type} [Field L]

noncomputable def toAffinePoint_28 (E : WeierstrassCurve L) : E.toAffine.Point → L
  | .zero => 0
  | .some x _ _ => 12 * x + E.b₂

noncomputable def toAffinePoint_30 (E : WeierstrassCurve L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => 2 * y + E.a₁ * x + E.a₃

lemma toAffineNegYEq (E : WeierstrassCurve L) (P : E.toAffine.Point) :
    toAffinePoint_28 E (-P) = toAffinePoint_28 E P ∧ toAffinePoint_30 E (-P) = -toAffinePoint_30 E P := by
  cases P with
  | zero => exact ⟨rfl, by simp [toAffinePoint_30]; rfl⟩
  | some x y h =>
    refine ⟨rfl, ?_⟩
    show 2 * E.toAffine.negY x y + E.a₁ * x + E.a₃ = -(2 * y + E.a₁ * x + E.a₃)
    simp only [Affine.negY]
    ring

private lemma powIdentity_650 (E : WeierstrassCurve L) (P : E.toAffine.Point) (hP : P ≠ 0) :
    432 * toAffinePoint_30 E P ^ 2 = toAffinePoint_28 E P ^ 3 - 3 * E.c₄ * toAffinePoint_28 E P - 2 * E.c₆ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have he := h.1
    rw [Affine.equation_iff] at he
    simp only [toAffinePoint_28, toAffinePoint_30, c₄, c₆, b₂, b₄, b₆]
    linear_combination 1728 * he

lemma xRepIdentity_4 (E : WeierstrassCurve L) (P : E.toAffine.Point) (hP : P ≠ 0) :
    toAffinePoint_28 E P = 12 * P.xRep 0 + E.b₂ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => simp [toAffinePoint_28, Affine.Point.xRep_some]

variable [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (E : WeierstrassCurve L) (p : ℕ)

structure SubmoduleNumberFieldCondition : Prop where
  hΔ : E.Δ ≠ 0
  hp : p.Prime
  hPBound : 5 ≤ p
  h6Impl : w.valuation L (6 * p : L) = 1
  hc : w.valuation L (E.c₄ ^ 3) ≤ w.valuation L E.Δ

variable {w E p}

lemma valuationBound_55 (hI : NumberFieldWeierstrassCurveCondition_20) (hG : SubmoduleNumberFieldCondition w E p)
    (P : E.toAffine.Point) (hP : p • P = 0) :
    w.valuation L (toAffinePoint_28 E P) ^ 6 ≤ w.valuation L E.Δ ∧
      w.valuation L (toAffinePoint_30 E P) ^ 4 ≤ w.valuation L E.Δ := by
  cases P with
  | zero => simp [toAffinePoint_28, toAffinePoint_30]
  | some x y h =>
    obtain ⟨h1, h2⟩ := hI L E w p x y h hG.hΔ hG.hp hG.h6Impl hG.hc hP
    rw [map_pow] at h1 h2
    exact ⟨h1, h2⟩

lemma pEqQ_10 (hJImpl : NumberFieldWeierstrassCurveCondition_21) (hG : SubmoduleNumberFieldCondition w E p)
    (P Q : E.toAffine.Point) (hP : p • P = 0) (hQ : p • Q = 0) (hP0 : P ≠ 0) (hAevalGtElim : Q ≠ 0)
    (hX : w.valuation L (toAffinePoint_28 E P - toAffinePoint_28 E Q) ^ 6 < w.valuation L E.Δ)
    (hY : w.valuation L (toAffinePoint_30 E P - toAffinePoint_30 E Q) ^ 4 < w.valuation L E.Δ) : P = Q := by
  cases P with
  | zero => exact absurd rfl hP0
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact absurd rfl hAevalGtElim
    | some x₂ y₂ h₂ =>
      have ex : 12 * (x₁ - x₂) = toAffinePoint_28 E (.some x₁ y₁ h₁) - toAffinePoint_28 E (.some x₂ y₂ h₂) := by
        simp only [toAffinePoint_28]; ring
      have eyImpl : 2 * (y₁ - y₂) + E.a₁ * (x₁ - x₂) =
          toAffinePoint_30 E (.some x₁ y₁ h₁) - toAffinePoint_30 E (.some x₂ y₂ h₂) := by
        simp only [toAffinePoint_30]; ring
      obtain ⟨rfl, rfl⟩ := hJImpl L E w p x₁ y₁ x₂ y₂ h₁ h₂ hG.hΔ hG.hp hG.h6Impl hG.hc hP hQ
        (by rw [ex, map_pow]; exact hX) (by rw [eyImpl, map_pow]; exact hY)
      rfl

private lemma gDistinct (hG : SubmoduleNumberFieldCondition w E p) (P : E.toAffine.Point) (hP : p • P = 0)
    (hP0 : P ≠ 0) : P ≠ -P := by
  intro h
  have h2 : (2 : ℕ) • P = 0 := by rw [two_nsmul]; nth_rewrite 2 [h]; exact add_neg_cancel P
  have hodd : Odd p := hG.hp.odd_of_ne_two (by have := hG.hPBound; omega)
  obtain ⟨k, hk⟩ := hodd
  have : p • P = P := by rw [hk, add_smul, one_smul, mul_comm, mul_smul, h2, smul_zero, zero_add]
  exact hP0 (this.symm.trans hP)

lemma valuationIdentity_64 (hI : NumberFieldWeierstrassCurveCondition_20) (hJImpl : NumberFieldWeierstrassCurveCondition_21)
    (hG : SubmoduleNumberFieldCondition w E p) (P : E.toAffine.Point) (hP : p • P = 0) (hP0 : P ≠ 0) :
    w.valuation L (toAffinePoint_30 E P) ^ 4 = w.valuation L E.Δ := by
  refine le_antisymm (valuationBound_55 hI hG P hP).2 (not_lt.1 fun hlt => ?_)
  have hValueNonneg_26 : w.valuation L E.Δ ≠ 0 := by simpa using hG.hΔ
  refine gDistinct hG P hP hP0 (pEqQ_10 hJImpl hG P (-P) hP (by rw [smul_neg, hP, neg_zero])
    hP0 (neg_ne_zero.2 hP0) ?_ ?_)
  · rw [(toAffineNegYEq E P).1, sub_self, map_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hValueNonneg_26
  · rw [(toAffineNegYEq E P).2, sub_neg_eq_add, ← two_mul, map_mul,
      (valuationIdentity_44 w p hG.h6Impl).1, one_mul]
    exact hlt

end Points

section Action

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)}

noncomputable def baseChangeToAffine_5 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L) :
    (W.baseChange L).toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  Affine.Point.map (W' := W) (σ : L →ₐ[F] L)

omit [NumberField L] in
lemma baseChangeIdentity_3 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L) :
    σ (W.baseChange L).b₂ = (W.baseChange L).b₂ ∧ σ (W.baseChange L).a₁ = (W.baseChange L).a₁ ∧
    σ (W.baseChange L).a₃ = (W.baseChange L).a₃ ∧ σ (W.baseChange L).c₄ = (W.baseChange L).c₄ ∧
    σ (W.baseChange L).c₆ = (W.baseChange L).c₆ ∧ σ (W.baseChange L).Δ = (W.baseChange L).Δ := by
  simp only [WeierstrassCurve.baseChange, map_b₂, map_a₁, map_a₃, map_c₄, map_c₆, map_Δ,
    AlgEquiv.commutes, and_self]

lemma baseChangeMapAddEq_2 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    toAffinePoint_28 _ (baseChangeToAffine_5 W σ P) = σ (toAffinePoint_28 _ P) ∧
      toAffinePoint_30 _ (baseChangeToAffine_5 W σ P) = σ (toAffinePoint_30 _ P) := by
  obtain ⟨hb, ha1Impl, ha3Impl, -⟩ := baseChangeIdentity_3 W σ
  cases P with
  | zero => exact ⟨by simp [baseChangeToAffine_5, toAffinePoint_28]; rfl, by simp [baseChangeToAffine_5, toAffinePoint_30]; rfl⟩
  | some x y h =>
    refine ⟨?_, ?_⟩
    · show 12 * σ x + (W.baseChange L).b₂ = σ (12 * x + (W.baseChange L).b₂)
      rw [map_add, map_mul, hb, map_ofNat]
    · show 2 * σ y + (W.baseChange L).a₁ * σ x + (W.baseChange L).a₃ =
        σ (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃)
      rw [map_add, map_add, map_mul, map_mul, ha1Impl, ha3Impl, map_ofNat]

omit [NumberField L] in
lemma valueNeZero_176 (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) : baseChangeToAffine_5 W σ P ≠ 0 := by
  intro h
  apply hP
  apply Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [map_zero]
  exact h

private lemma valuationEqOne_155 {σ : L ≃ₐ[F] L} (hσ : ValuationCondition_9 w σ) {z : L}
    (hz : w.valuation L z = 1) : w.valuation L (σ z) = 1 := by
  have e : σ z = z + (σ z - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hz]; exact hσ z hz.le)]
  exact hz

lemma valuationIdentity_80 (W : WeierstrassCurve F) {σ : L ≃ₐ[F] L} (hσ : ValuationCondition_9 w σ)
    (hΔ : (W.baseChange L).Δ ≠ 0) {a : L} {k : ℕ}
    (ha : w.valuation L a ^ k = w.valuation L (W.baseChange L).Δ) :
    w.valuation L (σ a) ^ k = w.valuation L (W.baseChange L).Δ := by
  have hValueNonneg_26 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hΔ
  have h1 : w.valuation L (a ^ k / (W.baseChange L).Δ) = 1 := by
    rw [map_div₀, map_pow, ha, div_self hValueNonneg_26]
  have h2 := valuationEqOne_155 hσ h1
  rw [map_div₀, map_pow, (baseChangeIdentity_3 W σ).2.2.2.2.2] at h2
  rw [map_div₀, map_pow] at h2
  rwa [div_eq_one_iff_eq hValueNonneg_26] at h2

private lemma valuationStrictBound_44 {σ : L ≃ₐ[F] L} (hσ : ValuationCondition_9 w σ) {a b : L} (hb : b ≠ 0)
    (hab : w.valuation L a ≤ w.valuation L b) (hvb : w.valuation L (σ b) = w.valuation L b) :
    w.valuation L (σ a - σ b / b * a) < w.valuation L b := by
  have hValuationDistinct_7 : w.valuation L b ≠ 0 := by simpa using hb
  have hMapZeroDistinct : σ b ≠ 0 := by intro h; rw [h, map_zero] at hvb; exact hValuationDistinct_7 hvb.symm
  have hz : w.valuation L (a / b) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hab zero_le
  have hinImpl := hσ (a / b) hz
  rw [map_div₀] at hinImpl
  have e : σ a - σ b / b * a = σ b * (σ a / σ b - a / b) := by field_simp
  rw [e, map_mul, hvb]
  simpa using mulStrictBound_36 hValuationDistinct_7 hinImpl

end Action


section baseChangeInProof_11

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma valuationLtD_4 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n < D) (hb : w.valuation L b ^ n < D) :
    w.valuation L (a + b) ^ n < D := by
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_right h).le) n) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_left h).le) n) ha

private lemma valuationLeD {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n ≤ D) (hb : w.valuation L b ^ n ≤ D) :
    w.valuation L (a + b) ^ n ≤ D := by
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_right h).le) n).trans hb
  · exact (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_left h).le) n).trans ha

private lemma valuationLtD {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n < D) (hb : w.valuation L b ^ n < D) :
    w.valuation L (a - b) ^ n < D := by
  rw [sub_eq_add_neg]
  exact valuationLtD_4 ha (by rwa [Valuation.map_neg])

private lemma valuationLeD_2 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n ≤ D) (hb : w.valuation L b ^ n ≤ D) :
    w.valuation L (a - b) ^ n ≤ D := by
  rw [sub_eq_add_neg]
  exact valuationLeD ha (by rwa [Valuation.map_neg])

private lemma powIdentity_737 (x : WithZero (Multiplicative ℤ)) (m n : ℕ) :
    (x ^ m) ^ n = x ^ (m * n) := (pow_mul x m n).symm

end baseChangeInProof_11

lemma valuationIdentity_108 (hI : NumberFieldWeierstrassCurveCondition_20) (hJImpl : NumberFieldWeierstrassCurveCondition_21)
    {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {E : WeierstrassCurve L}
    {p : ℕ} (hG : SubmoduleNumberFieldCondition w E p) (T : E.toAffine.Point) (hT : addOrderOf T = p) :
    ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ w.valuation L (toAffinePoint_28 E (k • T)) ^ 6 = w.valuation L E.Δ := by
  set D := w.valuation L E.Δ with hD
  have hD0 : D ≠ 0 := by simpa [hD] using hG.hΔ
  have hPBound := hG.hPBound
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have hT0Impl : T ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hT
    omega
  have hPowEqLeTrans_3 : p • (2 • T) = 0 := by rw [smul_comm, hpT, smul_zero]
  have hBaseChange_8 : 2 • T ≠ 0 := by
    intro h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hT] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  obtain ⟨h2, h3, -⟩ := valuationIdentity_44 w p hG.h6Impl
  by_contra hNeInProof
  push Not at hNeInProof
  have hX1 : w.valuation L (toAffinePoint_28 E T) ^ 6 < D := by
    have h1 := hNeInProof 1 (Or.inl rfl)
    rw [one_nsmul] at h1
    exact lt_of_le_of_ne (valuationBound_55 hI hG T hpT).1 h1
  have hX2 : w.valuation L (toAffinePoint_28 E (2 • T)) ^ 6 < D :=
    lt_of_le_of_ne (valuationBound_55 hI hG _ hPowEqLeTrans_3).1 (hNeInProof 2 (Or.inr rfl))
  have hc6Impl : w.valuation L E.c₄ ^ 6 ≤ D ^ 2 := by
    have hc := hG.hc
    rw [map_pow] at hc
    have := pow_le_pow_left₀ zero_le hc 2
    rwa [powIdentity_737] at this
  have toIntegerInProof : ∀ X : L, w.valuation L X ^ 6 < D → w.valuation L (X ^ 3) ^ 2 < D := by
    intro X hX
    rw [map_pow, powIdentity_737]
    exact hX
  have htermImpl : ∀ X : L, w.valuation L X ^ 6 < D →
      w.valuation L (3 * (E.c₄ * X)) ^ 2 < D := by
    intro X hX
    rw [map_mul, h3, one_mul, map_mul]
    refine lt_of_pow_lt_pow_left₀ 3 zero_le ?_
    calc ((w.valuation L E.c₄ * w.valuation L X) ^ 2) ^ 3
        = w.valuation L E.c₄ ^ 6 * w.valuation L X ^ 6 := by
          rw [powIdentity_737, mul_pow]
      _ ≤ D ^ 2 * w.valuation L X ^ 6 := by gcongr
      _ < D ^ 2 * D := mul_lt_mul_of_pos_left hX (pow_pos (zero_lt_iff.2 hD0) 2)
      _ = D ^ 3 := by rw [← pow_succ]
  have e : (432 : L) * ((toAffinePoint_30 E T - toAffinePoint_30 E (2 • T)) * (toAffinePoint_30 E T + toAffinePoint_30 E (2 • T))) =
      (toAffinePoint_28 E T ^ 3 + -(toAffinePoint_28 E (2 • T) ^ 3)) +
        (-(3 * (E.c₄ * toAffinePoint_28 E T)) + 3 * (E.c₄ * toAffinePoint_28 E (2 • T))) := by
    linear_combination powIdentity_650 E T hT0Impl - powIdentity_650 E (2 • T) hBaseChange_8
  have hLogIdentity_47 : w.valuation L (432 : L) = 1 := by
    rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3,
      one_pow, one_pow, mul_one]
  have hrhs : w.valuation L ((toAffinePoint_28 E T ^ 3 + -(toAffinePoint_28 E (2 • T) ^ 3)) +
      (-(3 * (E.c₄ * toAffinePoint_28 E T)) + 3 * (E.c₄ * toAffinePoint_28 E (2 • T)))) ^ 2 < D :=
    valuationLtD_4 (valuationLtD_4 (toIntegerInProof _ hX1) (by rw [Valuation.map_neg]; exact toIntegerInProof _ hX2))
      (valuationLtD_4 (by rw [Valuation.map_neg]; exact htermImpl _ hX1) (htermImpl _ hX2))
  rw [← e, map_mul, hLogIdentity_47, one_mul, map_mul, mul_pow] at hrhs
  have hbT := valuationBound_55 hI hG T hpT
  have hValuationBoundIdentity_8 := valuationBound_55 hI hG _ hPowEqLeTrans_3
  rcases lt_or_eq_of_le (valuationLeD_2 hbT.2 hValuationBoundIdentity_8.2) with hA | hA
  · have h := pEqQ_10 hJImpl hG T (2 • T) hpT hPowEqLeTrans_3 hT0Impl hBaseChange_8 (valuationLtD hX1 hX2) hA
    apply hT0Impl
    calc T = 2 • T - T := by rw [two_nsmul, add_sub_cancel_right]
      _ = 0 := by rw [← h, sub_self]
  rcases lt_or_eq_of_le (valuationLeD hbT.2 hValuationBoundIdentity_8.2) with hB | hB
  · have h := pEqQ_10 hJImpl hG T (-(2 • T)) hpT (by rw [smul_neg, hPowEqLeTrans_3, neg_zero]) hT0Impl
      (neg_ne_zero.2 hBaseChange_8) (by rw [(toAffineNegYEq E _).1]; exact valuationLtD hX1 hX2)
      (by rw [(toAffineNegYEq E _).2, sub_neg_eq_add]; exact hB)
    have realInProof_81 : (3 : ℕ) • T = 0 := by
      calc (3 : ℕ) • T = T + 2 • T := by rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]
        _ = -(2 • T) + 2 • T := by rw [← h]
        _ = 0 := neg_add_cancel _
    have hd := addOrderOf_dvd_of_nsmul_eq_zero realInProof_81
    rw [hT] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hsq := pow_lt_pow_left₀ hrhs zero_le two_ne_zero
  rw [mul_pow, powIdentity_737, powIdentity_737, hA, hB, sq] at hsq
  exact lt_irrefl _ hsq


section Character

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

lemma valuationStrictBound_9 (hI : NumberFieldWeierstrassCurveCondition_20) (hG : SubmoduleNumberFieldCondition w (W.baseChange L) p)
    {σ : L ≃ₐ[F] L} (hσ : ValuationCondition_9 w σ) (P₀ : (W.baseChange L).toAffine.Point)
    (hValuationIdentity_3 : w.valuation L (toAffinePoint_28 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    w.valuation L (toAffinePoint_28 _ (baseChangeToAffine_5 W σ P) -
        toAffinePoint_28 _ (baseChangeToAffine_5 W σ P₀) / toAffinePoint_28 _ P₀ * toAffinePoint_28 _ P) <
      w.valuation L (toAffinePoint_28 _ P₀) := by
  have hValueNonneg_26 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hb : toAffinePoint_28 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hValuationIdentity_3; exact hValueNonneg_26 hValuationIdentity_3.symm
  have hab : w.valuation L (toAffinePoint_28 _ P) ≤ w.valuation L (toAffinePoint_28 _ P₀) := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [hValuationIdentity_3]; exact (valuationBound_55 hI hG P hP).1
  have hvb : w.valuation L (σ (toAffinePoint_28 _ P₀)) = w.valuation L (toAffinePoint_28 _ P₀) := by
    refine (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1 ?_
    rw [hValuationIdentity_3]; exact valuationIdentity_80 W hσ hG.hΔ hValuationIdentity_3
  rw [(baseChangeMapAddEq_2 W σ P).1, (baseChangeMapAddEq_2 W σ P₀).1]
  exact valuationStrictBound_44 hσ hb hab hvb

lemma valuationStrictBound_11 (hI : NumberFieldWeierstrassCurveCondition_20) (hJImpl : NumberFieldWeierstrassCurveCondition_21)
    (hG : SubmoduleNumberFieldCondition w (W.baseChange L) p)
    {σ : L ≃ₐ[F] L} (hσ : ValuationCondition_9 w σ) (P₀ : (W.baseChange L).toAffine.Point)
    (hP₀ : p • P₀ = 0) (hValueNeZero_45 : P₀ ≠ 0)
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    w.valuation L (toAffinePoint_30 _ (baseChangeToAffine_5 W σ P) -
        toAffinePoint_30 _ (baseChangeToAffine_5 W σ P₀) / toAffinePoint_30 _ P₀ * toAffinePoint_30 _ P) <
      w.valuation L (toAffinePoint_30 _ P₀) := by
  have hValuationIdentity_5 := valuationIdentity_64 hI hJImpl hG P₀ hP₀ hValueNeZero_45
  have hValueNonneg_26 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hb : toAffinePoint_30 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hValuationIdentity_5; exact hValueNonneg_26 hValuationIdentity_5.symm
  have hab : w.valuation L (toAffinePoint_30 _ P) ≤ w.valuation L (toAffinePoint_30 _ P₀) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le ?_
    rw [hValuationIdentity_5]; exact (valuationBound_55 hI hG P hP).2
  have hvb : w.valuation L (σ (toAffinePoint_30 _ P₀)) = w.valuation L (toAffinePoint_30 _ P₀) := by
    refine (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1 ?_
    rw [hValuationIdentity_5]; exact valuationIdentity_80 W hσ hG.hΔ hValuationIdentity_5
  rw [(baseChangeMapAddEq_2 W σ P).2, (baseChangeMapAddEq_2 W σ P₀).2]
  exact valuationStrictBound_44 hσ hb hab hvb

end Character

end XRepWeierstrassCurveTheory

end Corollaries
