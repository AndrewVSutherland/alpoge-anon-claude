module
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrixCondition
public import P.AbcRelativeForms.PadicValuations.ValuationIdentityCastPos

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open NumberField IsDedekindDomain Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.BlowupSubstitution

variable {L : Type} [Field L] [NumberField L]

theorem valuationIdentityEqZero_7 (w : PrImpl L) : valuationIdentity w (1 : L) = 0 := by
  unfold valuationIdentity
  rw [map_one, WithZero.log_one, neg_zero]

theorem valuationIdentityIdentity_76 (w : PrImpl L) {y : L} (hy : y ≠ 0) : valuationIdentity w y⁻¹ = -valuationIdentity w y := by
  have h := valuationIdentityIdentity_20 w hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, valuationIdentityEqZero_7] at h
  omega

theorem valuationLeOne_39 {w : PrImpl L} {γ : L ≃ₐ[ℚ] L} (hγ : ValuationCondition_2 w γ) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (γ y) ≤ 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_le _ (hγ y hy).le hy

theorem valuationLtOne_81 {w : PrImpl L} {γ : L ≃ₐ[ℚ] L} (hγ : ValuationCondition_2 w γ) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (γ y) < 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_lt _ (hγ y hy.le) hy

theorem valuationIdentityNonneg_7 {w : PrImpl L} {γ : L ≃ₐ[ℚ] L} (hγ : ValuationCondition_2 w γ) {y : L} (hy : y ≠ 0)
    (h : 0 ≤ valuationIdentity w y) : 0 ≤ valuationIdentity w (γ y) :=
  (valuationIffValuationIdentity_2 w ((map_ne_zero γ).2 hy)).1.1
    (valuationLeOne_39 hγ ((valuationIffValuationIdentity_2 w hy).1.2 h))

theorem valuationIdentityPos_9 {w : PrImpl L} {γ : L ≃ₐ[ℚ] L} (hγ : ValuationCondition_2 w γ) {y : L} (hy : y ≠ 0)
    (h : 0 < valuationIdentity w y) : 0 < valuationIdentity w (γ y) := by
  have memIntegerIff : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have hvImpl : w.valuation L y < 1 := lt_of_le_of_ne ((valuationIffValuationIdentity_2 w hy).1.2 h.le)
    fun he => by
      have := (valuationIffValuationIdentity_2 w hy).2.1 he
      omega
  have hv' := valuationLtOne_81 hγ hvImpl
  have h1 := (valuationIffValuationIdentity_2 w memIntegerIff).1.1 hv'.le
  have h2 : valuationIdentity w (γ y) ≠ 0 := fun h0 => hv'.ne ((valuationIffValuationIdentity_2 w memIntegerIff).2.2 h0)
  omega

theorem valuationIdentityIdentity_112 {w : PrImpl L} {γ : L ≃ₐ[ℚ] L} (hγ : ValuationCondition_2 w γ) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : valuationIdentity w y = valuationIdentity w z) : valuationIdentity w (γ y) = valuationIdentity w (γ z) := by
  have memIntegerIff : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have hHsuppIdentity : γ z ≠ 0 := (map_ne_zero γ).2 hz
  have a := valuationIdentityNonneg_7 hγ (div_ne_zero hy hz) (by rw [valuationIdentityIdentity_21 w hy hz]; omega)
  have b := valuationIdentityNonneg_7 hγ (div_ne_zero hz hy) (by rw [valuationIdentityIdentity_21 w hz hy]; omega)
  rw [map_div₀, valuationIdentityIdentity_21 w memIntegerIff hHsuppIdentity] at a
  rw [map_div₀, valuationIdentityIdentity_21 w hHsuppIdentity memIntegerIff] at b
  omega

theorem valuationIdentityIdentity_73 {w : PrImpl L} {γ : L ≃ₐ[ℚ] L} (hγ : ValuationCondition_2 w γ) {π : L} (hπ : valuationIdentity w π = 1)
    {y : L} (hy : y ≠ 0) : valuationIdentity w (γ y) = valuationIdentity w y * valuationIdentity w (γ π) := by
  have hValueNeZero : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [valuationIdentity] at hπ
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (valuationIdentity w y)
  · have h1 : valuationIdentity w y = valuationIdentity w (π ^ n) := by rw [valuationIdentityIdentity_19, hπ, hn, mul_one]
    rw [valuationIdentityIdentity_112 hγ hy (pow_ne_zero                   n hValueNeZero) h1, map_pow, valuationIdentityIdentity_19, hn]
  · have h1 : valuationIdentity w y⁻¹ = valuationIdentity w (π ^ n) := by rw [valuationIdentityIdentity_76 w hy, valuationIdentityIdentity_19, hπ, hn, mul_one, neg_neg]
    have h2 := valuationIdentityIdentity_112 hγ (inv_ne_zero                 hy) (pow_ne_zero n hValueNeZero) h1
    rw [map_inv₀, valuationIdentityIdentity_76 w ((map_ne_zero              γ).2 hy), map_pow, valuationIdentityIdentity_19] at h2
    rw [hn]
    linear_combination -h2

end Arithmetic.WittVectorMethod.NumberFieldSide

theorem Arithmetic.WittVectorMethod.NumberFieldSide.arithmeticSubmoduleMatrix_55 : Arithmetic.WittVectorMethod.NumberFieldSide.NumberFieldValuationCondition_5 := by
  intro L _ _ w γ hγ y
  obtain ⟨π, hValuationLtOne⟩ := w.valuation_exists_uniformizer L
  have hπ : Arithmetic.WittVectorMethod.Core.valuationIdentity w π = 1 := by
    unfold Arithmetic.WittVectorMethod.Core.valuationIdentity
    rw [hValuationLtOne]
    simp
  have hValueNeZero : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [Arithmetic.WittVectorMethod.Core.valuationIdentity] at hπ
  have hk : 0 < Arithmetic.WittVectorMethod.Core.valuationIdentity w (γ π) :=
    Arithmetic.WittVectorMethod.NumberFieldSide.valuationIdentityPos_9 hγ hValueNeZero (by rw [hπ]; exact one_pos)
  have h1 := Arithmetic.WittVectorMethod.NumberFieldSide.valuationIdentityIdentity_73 hγ hπ ((map_ne_zero γ.symm).2 hValueNeZero)
  rw [AlgEquiv.apply_symm_apply, hπ] at h1
  have hk1Impl : Arithmetic.WittVectorMethod.Core.valuationIdentity w (γ π) = 1 := by
    have ha : 1 ≤ Arithmetic.WittVectorMethod.Core.valuationIdentity w (γ.symm π) := by
      by_contra hc
      have hc' : Arithmetic.WittVectorMethod.Core.valuationIdentity w (γ.symm π) ≤ 0 := by omega
      nlinarith [mul_le_mul_of_nonneg_right hc' hk.le]
    have hk' : 1 ≤ Arithmetic.WittVectorMethod.Core.valuationIdentity w (γ π) := by omega
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hk')]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have h2 := Arithmetic.WittVectorMethod.NumberFieldSide.valuationIdentityIdentity_73 hγ hπ hy
    rw [hk1Impl, mul_one] at h2
    unfold Arithmetic.WittVectorMethod.Core.valuationIdentity at h2
    rw [← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 ((map_ne_zero γ).2 hy)),
      ← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)]
    congr 1
    omega
