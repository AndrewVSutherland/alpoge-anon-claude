module

public import P.SerreUniformityBounds.TorsionPointValuations.HprimeExacts2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical


private theorem iLeJ {x y : WithZero (Multiplicative ℤ)} {r : ℕ} (hr : r ≠ 0)
    (h : x ^ r ≤ y ^ r) : x ≤ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow hr] at h
    exact absurd (le_zero_iff.mp h) (pow_ne_zero _ hx)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_le_coe] at h
  exact WithZero.coe_le_coe.mpr ((pow_le_pow_iff_left hr).mp h)

private theorem bEqOne {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem factorialNeZero_2 (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (((6 * (3 * n + 1).factorial : ℕ) : K)) ^ (100 * n) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))

private theorem powerSeriesIdentity_49 (xRepInProof_4 : PolynomialNatDegreeCondition_3) {L L' : Type} [Field L] [Field L']
    [CharZero L] [CharZero L'] [Algebra L L'] (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (u : L)
    (hu : u ≠ 0) (φ' : L'⟦X⟧) (h' : PowerSeriesCoeffCondition (j₀ : L') (algebraMap L L' u) φ') :
    ∃ φ : L⟦X⟧, PowerSeriesCoeffCondition (j₀ : L) u φ ∧ PowerSeries.map (algebraMap L L') φ = φ' := by
  obtain ⟨P, -, hP⟩ := xRepInProof_4 j₀ hj
  set φ : L⟦X⟧ := PowerSeries.mk fun n =>
    Polynomial.aeval u (P n) / (((6 * (3 * n + 1).factorial : ℕ) : L)) ^ (100 * n) with hφ
  refine ⟨φ, (hP L u φ hu).mpr fun n => ?_, ?_⟩
  · rw [hφ, coeff_mk, mul_div_cancel₀ _ (factorialNeZero_2 L n)]
  · ext n
    have hn := (hP L' (algebraMap L L' u) φ'
      ((map_ne_zero (algebraMap L L')).mpr hu)).mp h' n
    rw [coeff_map, hφ, coeff_mk, map_div₀, map_pow, map_natCast,
      ← Polynomial.aeval_algebraMap_apply, ← hn, mul_div_cancel_left₀ _ (factorialNeZero_2 L' n)]


private theorem algebraMapIdentity_366 {L L' : Type} [Field L] [Field L'] [CharZero L] [Algebra L L']
    (p : ℕ) (hp : p ≠ 0) (j₀ : ℤ) {ξ : L} (hξ : IsPrimitiveRoot ξ 12) {u' : L'}
    (h : CorollariesCondition_14 p j₀ u') :
    ∃ u : L, CorollariesCondition_14 p j₀ u ∧ algebraMap L L' u = u' ∧ u ≠ 0 := by
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h6Impl : ξ ^ 6 = -1 :=
    (hξ.pow_of_dvd (by norm_num : 6 ≠ 0) (by norm_num : 6 ∣ 12)).eq_neg_one_of_two_right
  have hω : (ξ ^ 4) ^ 2 + ξ ^ 4 + 1 = 0 := by
    have h3 := hξ.pow_of_dvd (by norm_num : 4 ≠ 0) (by norm_num : 4 ∣ 12)
    have hs := h3.geom_sum_eq_zero (by norm_num : 1 < 12 / 4)
    norm_num [Finset.sum_range_succ] at hs
    linear_combination hs
  obtain ⟨a, b, θ', h1 | h2⟩ := h
  · obtain ⟨rfl, hθ, hab, hu⟩ := h1
    have oneLeExpExp : (θ' - algebraMap L L' (ξ ^ 3)) * (θ' + algebraMap L L' (ξ ^ 3)) = 0 := by
      have : algebraMap L L' (ξ ^ 3) ^ 2 = -1 := by
        rw [← map_pow, ← pow_mul, h6Impl, map_neg, map_one]
      linear_combination hθ - this
    obtain ⟨θ, hIsIntegralIdentity_4, hAlgebraMap_7⟩ : ∃ θ : L, θ ^ 2 + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp oneLeExpExp with h | h
      · exact ⟨ξ ^ 3, by rw [← pow_mul, h6Impl]; ring, (sub_eq_zero.mp h).symm⟩
      · refine ⟨-ξ ^ 3, by rw [neg_sq, ← pow_mul, h6Impl]; ring, ?_⟩
        rw [map_neg]; linear_combination -h
    have hPowEqCast : (a : L) ^ 2 + (b : L) ^ 2 = p := by exact_mod_cast congrArg (Int.cast (R := L)) hab
    have hNeInProof : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← hPowEqCast]
      linear_combination ((a : L) - b * θ) * h0 + (b : L) ^ 2 * hIsIntegralIdentity_4
    refine ⟨((a : L) + b * θ) ^ 4 / (p : L) ^ 2, ⟨a, b, θ, Or.inl ⟨rfl, hIsIntegralIdentity_4, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have hProjEqEp : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        hAlgebraMap_7, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ hProjEqEp)]
    · exact div_ne_zero (pow_ne_zero _ hNeInProof) (pow_ne_zero _ hpL)
  · obtain ⟨rfl, hθ, hab, hu⟩ := h2
    have oneLeExpExp : (θ' - algebraMap L L' (ξ ^ 4)) * (θ' - algebraMap L L' ((ξ ^ 4) ^ 2)) = 0 := by
      have e1 : algebraMap L L' (ξ ^ 4) + algebraMap L L' ((ξ ^ 4) ^ 2) = -1 := by
        rw [← map_add, show ξ ^ 4 + (ξ ^ 4) ^ 2 = -1 by linear_combination hω, map_neg, map_one]
      have e2 : algebraMap L L' (ξ ^ 4) * algebraMap L L' ((ξ ^ 4) ^ 2) = 1 := by
        rw [← map_mul, show ξ ^ 4 * (ξ ^ 4) ^ 2 = 1 by
          rw [← pow_succ', ← pow_mul]; exact hξ.pow_eq_one, map_one]
      linear_combination hθ - θ' * e1 + e2
    obtain ⟨θ, hIsIntegralIdentity_4, hAlgebraMap_7⟩ : ∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp oneLeExpExp with h | h
      · exact ⟨ξ ^ 4, hω, (sub_eq_zero.mp h).symm⟩
      · refine ⟨(ξ ^ 4) ^ 2, ?_, (sub_eq_zero.mp h).symm⟩
        linear_combination ((ξ ^ 4) ^ 2 - ξ ^ 4 + 1) * hω
    have hPowEqCast : (a : L) ^ 2 - a * b + (b : L) ^ 2 = p := by
      exact_mod_cast congrArg (Int.cast (R := L)) hab
    have hNeInProof : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← hPowEqCast]
      linear_combination ((a : L) - b - b * θ) * h0 + (b : L) ^ 2 * hIsIntegralIdentity_4
    refine ⟨((a : L) + b * θ) ^ 6 / (p : L) ^ 3, ⟨a, b, θ, Or.inr ⟨rfl, hIsIntegralIdentity_4, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have hProjEqEp : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        hAlgebraMap_7, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ hProjEqEp)]
    · exact div_ne_zero (pow_ne_zero _ hNeInProof) (pow_ne_zero _ hpL)


private theorem weierstrassCurveAffine_3 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (P : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (Algebra.ofId K K') P).xRep 0 = algebraMap K K' (P.xRep 0) := by
  cases P with
  | zero => exact (map_one (algebraMap K K')).symm
  | some x y h => simp [Affine.Point.map_some]

private theorem icoXRepBaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (p : ℕ) (T : (W.baseChange K).toAffine.Point) :
    icoXRep (W.baseChange K') p (Affine.Point.map (W' := W) (Algebra.ofId K K') T) =
      algebraMap K K' (icoXRep (W.baseChange K) p T) := by
  have hx : ∀ k : ℕ, (k • Affine.Point.map (W' := W) (Algebra.ofId K K') T).xRep 0 =
      algebraMap K K' ((k • T).xRep 0) := fun k => by
    rw [← map_nsmul, weierstrassCurveAffine_3]
  simp only [icoXRep, icoTwoCubic, twoCubic, hx]
  simp [WeierstrassCurve.baseChange, map_sum, map_prod, map_ofNat]

private theorem jInvEqAlgebraMap {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) : jInv (W.baseChange K') = algebraMap K K' (jInv W) := by
  simp [jInv, WeierstrassCurve.baseChange]

private theorem jInvIdentity_5 {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) : jInv (C • W) = jInv W := by
  simp only [jInv, variableChange_c₄, variableChange_Δ]
  rcases eq_or_ne W.Δ 0 with h | h
  · simp [h]
  · field_simp


private theorem valuationLeOne_3 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem valuationIdentity_44 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (h6Impl : w.valuation L 6 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 1728 = 1 := by
  have h2 := valuationLeOne_3 w 2
  have h3 := valuationLeOne_3 w 3
  push_cast at h2 h3
  obtain ⟨e2, e3Impl⟩ := bEqOne h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, h6Impl])
  refine ⟨e2, e3Impl, ?_⟩
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, e3Impl]
  simp

private theorem valuationIdentity_180 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L (p : L) = 1 := by
  have h6Impl := valuationLeOne_3 w 6
  push_cast at h6Impl
  exact bEqOne h6Impl (valuationLeOne_3 w p) (by rw [← map_mul, h])


private theorem xRepIdentity_26 (hVC : WeierstrassCurveVariableChange) {L : Type} [Field L] (j₀ : ℤ)
    (θ : L) (hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0) :
    ∃ e : (weierstrassCurve_2 j₀ (0 : L)).toAffine.Point ≃+ (weierstrassCurve_2 j₀ (0 : L)).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = corollariesInProof_9 j₀ θ (P.xRep 0) := by
  rcases hθ with ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩
  · have hValuePos_26 : θ ≠ 0 := by rintro rfl; norm_num at hθ
    let C : VariableChange L    := ⟨Units.mk0 θ hValuePos_26, 0, 0, 0⟩
    have hC : C • weierstrassCurve_2       1728 (0 : L) = weierstrassCurve_2 1728 (0 : L) := by
      have h4 : θ ^ 4 = 1 :=    by linear_combination (θ ^ 2 - 1) * hθ
      ext <;> simp [C, weierstrassCurve_2, variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      field_simp
      linear_combination -27    * h4
    have key := hVC L (weierstrassCurve_2 1728 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, corollariesInProof_9,      ↓reduceIte, Units.val_mk0, add_zero]
    linear_combination P.xRep   0 * hθ
  · have hPowEqPowMul_2 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have hValuePos_26 : θ ^ 2 ≠ 0 := by
      intro h; rw [show θ ^ 3 =     θ ^ 2 * θ by ring, h, zero_mul] at hPowEqPowMul_2; exact zero_ne_one hPowEqPowMul_2
    let C : VariableChange L :=     ⟨Units.mk0 (θ ^ 2) hValuePos_26, 0, 0, 0⟩
    have hC : C • weierstrassCurve_2 0 (0      : L) = weierstrassCurve_2 0 (0 : L) := by
      have h12 : (θ ^ 2) ^ 6 = 1    := by
        rw [← pow_mul, show 2 *     6 = 3 * 4 by norm_num, pow_mul, hPowEqPowMul_2, one_pow]
      ext <;> simp [C, weierstrassCurve_2,     variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      have hValuationIdentity_11 : θ ^ 12 = 1 :=  by rw [show 12 = 3 * 4 by norm_num, pow_mul, hPowEqPowMul_2, one_pow]
      have hinv : θ⁻¹ ^ 12 = 1 :=   by rw [inv_pow, hValuationIdentity_11, inv_one]
      linear_combination 54 * hinv
    have key := hVC L (weierstrassCurve_2  0 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, corollariesInProof_9, Units.val_mk0, add_zero]
    norm_num
    left
    linear_combination θ * hPowEqPowMul_2

private def NumberFieldHeightOneSpectrum_117 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (weierstrassCurve_2 j₀ (0 : L)).toAffine.Point)
    (T : (weierstrassCurve_2 j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → CorollariesCondition_11 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - corollariesInProof_9 j₀ θ (T.xRep 0)) < 1 →
      ∃ (u : L) (φ : L⟦X⟧), CorollariesCondition_14 p j₀ u ∧ PowerSeriesCoeffCondition (j₀ : L) u φ ∧
        w.valuation L (jInv (weierstrassCurve_2 j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (icoXRep (weierstrassCurve_2 j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (jInv (weierstrassCurve_2 j₀ t₀) - j₀)) ≤
              w.valuation L (jInv (weierstrassCurve_2 j₀ t₀) - j₀) ^ μ



private theorem jInvEqPow_2 {L : Type} [Field L] [CharZero L] (j₀ : ℤ) (t : L)
    (hj : j₀ = 0 ∨ j₀ = 1728) (h1 : j₀ = 1728 → 1 - t ^ 2 ≠ 0) (h0 : j₀ = 0 → t ^ 3 - 1 ≠ 0) :
    jInv (weierstrassCurve_2 j₀ t) - j₀ =
      if j₀ = 1728 then 1728 * t ^ 2 / (1 - t ^ 2) else 1728 * t ^ 3 / (t ^ 3 - 1) := by
  rcases hj with rfl | rfl
  · have h := h0 rfl
    simp only [jInv, weierstrassCurve_2, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring
  · have h := h1 rfl
    simp only [jInv, weierstrassCurve_2, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_sub' (by
      intro h'; apply h; linear_combination h' / 1259712), div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring


private theorem valuationIdentity_251 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (hj : j₀ = 0 ∨ j₀ = 1728)
    (h6Impl : w.valuation L 6 = 1) (ht : w.valuation L t₀ < 1) :
    w.valuation L (jInv (weierstrassCurve_2 j₀ t₀) - j₀) =
      w.valuation L t₀ ^ (if j₀ = 1728 then 2 else 3) := by
  obtain ⟨-, -, h1728⟩ := valuationIdentity_44 w h6Impl
  have hsq : w.valuation L (t₀ ^ 2) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have hcu : w.valuation L (t₀ ^ 3) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have e1 : w.valuation L (1 - t₀ ^ 2) = 1 := Valuation.map_one_sub_of_lt _ hsq
  have e0 : w.valuation L (t₀ ^ 3 - 1) = 1 := by
    rw [← neg_sub, Valuation.map_neg]; exact Valuation.map_one_sub_of_lt _ hcu
  have n1 : 1 - t₀ ^ 2 ≠ 0 := fun h => by rw [h, map_zero] at e1; exact zero_ne_one e1
  have n0 : t₀ ^ 3 - 1 ≠ 0 := fun h => by rw [h, map_zero] at e0; exact zero_ne_one e0
  rw [jInvEqPow_2 j₀ t₀ hj (fun _ => n1) (fun _ => n0)]
  split_ifs
  · rw [map_div₀, map_mul, h1728, e1, map_pow]; simp
  · rw [map_div₀, map_mul, h1728, e0, map_pow]; simp

private def NumberFieldHeightOneSpectrum_129 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (weierstrassCurve_2 j₀ (0 : L)).toAffine.Point)
    (T : (weierstrassCurve_2 j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → CorollariesCondition_11 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - corollariesInProof_9 j₀ θ (T.xRep 0)) < 1 →
      ∃ P₀ : (weierstrassCurve_2 j₀ (0 : L)).toAffine.Point, addOrderOf P₀ = p ∧
        (l • P₀).xRep 0 = corollariesInProof_9 j₀ θ (P₀.xRep 0) ∧
        (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
          w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) ∧
        ∀ k : ℕ, 0 < k → k < p →
          w.valuation L (((weierstrassCurve_2 j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1

private def NumberFieldHeightOneSpectrum_112 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (weierstrassCurve_2 j₀ t₀).toAffine.Point)
    (P₀ : (weierstrassCurve_2 j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → CorollariesCondition_11 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = corollariesInProof_9 j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((weierstrassCurve_2 j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), CorollariesCondition_14 p j₀ u ∧ PowerSeriesCoeffCondition (j₀ : L) u φ ∧
        w.valuation L (jInv (weierstrassCurve_2 j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (icoXRep (weierstrassCurve_2 j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (jInv (weierstrassCurve_2 j₀ t₀) - j₀)) ≤
              w.valuation L (jInv (weierstrassCurve_2 j₀ t₀) - j₀) ^ μ


private theorem hprimeExacts_3 (hVC : WeierstrassCurveVariableChange) (iSupConstZero : NumberFieldHeightOneSpectrum_20)
    (hRed : NumberFieldHeightOneSpectrum_79) : NumberFieldHeightOneSpectrum_129 := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp hPBound hprime valuationInProof_87 ht₀ hs hPBoundHprime hT hclImpl
  have hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 := by
    rcases hprime.1 with h | h
    exacts [Or.inl ⟨h.1, h.2.1⟩, Or.inr ⟨h.1, h.2.1⟩]
  have hMulLeAdd : j₀ = 0 ∨ j₀ = 1728 := by rcases hθ with h | h; exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨P₀, hP₀, aevalInProof_80⟩ := hRed L w j₀ t₀ p s T hMulLeAdd hp hPBound valuationInProof_87 ht₀ hs hPBoundHprime hT
  obtain ⟨e, he⟩ := xRepIdentity_26 hVC j₀ θ hθ
  have hplImpl : ¬ (p : ℤ) ∣ (l : ℤ) := by
    intro hdvd
    have hp1 : (p : ℤ) ∣ 1 := by
      rcases hprime.1 with h | h
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_pow hdvd two_ne_zero))] at this
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_add (dvd_pow hdvd two_ne_zero) hdvd))] at this
    have := Int.eq_one_of_dvd_one (by positivity) hp1
    exact hp.one_lt.ne' (by exact_mod_cast this)
  set m := l % p with hm
  have hm0 : m ≠ 0 := by
    intro h
    exact hplImpl (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := Nat.mod_lt _ hp.pos
  have hLogBound_42 : l • T = m • T := by rw [hm, ← hT, mod_addOrderOf_nsmul]
  have hValueNonneg_30 : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  have hNsmulNeZeroOfLtAddOrderOfDistinct : m • P₀ ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hm0 (hP₀ ▸ hmp)
  have hXRep_18 : ∀ k : ℕ, p • (k • P₀) = 0 := fun k => by
    rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, nsmul_zero]
  have hMvPolynomialOptionEquivPolynomial : P₀ ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hP₀
    exact hp.ne_one hP₀.symm
  have hAevalGtElim : e P₀ ≠ 0 := (map_ne_zero_iff e e.injective).mpr hMvPolynomialOptionEquivPolynomial
  have hpQ : p • e P₀ = 0 := by rw [← map_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, map_zero]
  obtain ⟨-, -, hsep⟩ :=
    iSupConstZero L w j₀ p s hMulLeAdd hp hPBound valuationInProof_87 hs hPBoundHprime (m • P₀) (e P₀) (hXRep_18 m) hpQ hNsmulNeZeroOfLtAddOrderOfDistinct
  have hXRep_11 : ∀ x y : L,
      corollariesInProof_9 j₀ θ x - corollariesInProof_9 j₀ θ y = corollariesInProof_9 j₀ θ (x - y) := by
    intro x y; unfold corollariesInProof_9; split_ifs <;> ring
  have hValuationEqBy_42 : ∀ z : L, w.valuation L (corollariesInProof_9 j₀ θ z) ≤ w.valuation L z := by
    intro z
    unfold corollariesInProof_9
    split_ifs with h
    · rw [Valuation.map_neg]
    · have hPowEqPowMul_2 : θ ^ 3 = 1 := by
        rcases hθ with h' | h'
        · exact absurd h'.1 h
        · linear_combination (θ - 1) * h'.2
      have hAlgebraMapIdentity_60 : w.valuation L θ ≤ 1 := by
        refine iLeJ (r := 3) (by norm_num) ?_
        rw [← map_pow, hPowEqPowMul_2, map_one, one_pow]
      rw [map_mul]
      calc w.valuation L θ * w.valuation L z ≤ 1 * w.valuation L z := by gcongr
        _ = w.valuation L z := one_mul _
  have hc : w.valuation L ((m • P₀).xRep 0 - (e P₀).xRep 0) < 1 := by
    have e1 := aevalInProof_80 m (Nat.pos_of_ne_zero hm0) hmp
    have e3Impl : w.valuation L (corollariesInProof_9 j₀ θ (T.xRep 0) - corollariesInProof_9 j₀ θ (P₀.xRep 0)) < 1 := by
      rw [hXRep_11]
      exact lt_of_le_of_lt (hValuationEqBy_42 _) (by simpa using aevalInProof_80 1 one_pos hp.one_lt)
    have hsum : (m • P₀).xRep 0 - (e P₀).xRep 0 =
        -((m • T).xRep 0 - (m • P₀).xRep 0) + ((l • T).xRep 0 - corollariesInProof_9 j₀ θ (T.xRep 0)) +
          (corollariesInProof_9 j₀ θ (T.xRep 0) - corollariesInProof_9 j₀ θ (P₀.xRep 0)) := by
      rw [he P₀ hMvPolynomialOptionEquivPolynomial, hLogBound_42]; ring
    rw [hsum]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ hclImpl) e3Impl
    rwa [Valuation.map_neg]
  have hQeq : e P₀ = m • P₀ ∨ e P₀ = -(m • P₀) := by
    by_contra h
    push Not at h
    have := hsep hAevalGtElim h.1 h.2
    rw [this] at hc
    exact lt_irrefl _ hc
  have coreInProof : ∀ k : ℕ, 0 < k → k < p → k • P₀ ≠ 0 := fun k hk hkp =>
    nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP₀ ▸ hkp)
  refine ⟨P₀, hP₀, ?_, fun k hk hkp => ⟨?_, aevalInProof_80 k hk hkp⟩, fun k hk hkp => ?_⟩
  · rw [hValueNonneg_30, ← he P₀ hMvPolynomialOptionEquivPolynomial]
    rcases hQeq with h | h
    · rw [h]
    · rw [h, Affine.Point.xRep_neg]
  · exact (iSupConstZero L w j₀ p s hMulLeAdd hp hPBound valuationInProof_87 hs hPBoundHprime (k • P₀) (k • P₀) (hXRep_18 k) (hXRep_18 k)
      (coreInProof k hk hkp)).1
  · exact (iSupConstZero L w j₀ p s hMulLeAdd hp hPBound valuationInProof_87 hs hPBoundHprime (k • P₀) (k • P₀) (hXRep_18 k) (hXRep_18 k)
      (coreInProof k hk hkp)).2.1

private theorem hprimeHcong (hDiv : WeierstrassCurveToAffineCondition) (onePointZMod_41 : CharZeroWeierstrassCurveCondition_2)
    (skelInProof_7 : CharZeroWeierstrassCurveCondition) (hInt : NumberFieldHeightOneSpectrum_26) : NumberFieldHeightOneSpectrum_112 := by
  intro L _ _ w j₀ a b l θ t₀ p T P₀ hp hPBound hprime valuationInProof_87 ht₀ hT hP₀ matrixZMod_46 hk hderImpl
  obtain ⟨u, φ, hu, hφ, hcong⟩ := hprimeExacts hDiv onePointZMod_41 skelInProof_7 hInt L w j₀ a b l θ
    t₀ p T P₀ hp hPBound hprime valuationInProof_87 ht₀ hT hP₀ matrixZMod_46 hk hderImpl
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  refine ⟨u, φ, hu, hφ, ?_, hcong⟩
  rw [valuationIdentity_251 w j₀ t₀ hj (valuationIdentity_180 w p valuationInProof_87).1 ht₀]
  exact pow_lt_one₀ zero_le ht₀ (by split_ifs <;> norm_num)

private theorem hprimeHprimeExacts (hVC : WeierstrassCurveVariableChange) (hDiv : WeierstrassCurveToAffineCondition)
    (iSupConstZero : NumberFieldHeightOneSpectrum_20) (hRed : NumberFieldHeightOneSpectrum_79) (onePointZMod_41 : CharZeroWeierstrassCurveCondition_2)
    (skelInProof_7 : CharZeroWeierstrassCurveCondition) (hInt : NumberFieldHeightOneSpectrum_26) : NumberFieldHeightOneSpectrum_117 := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp hPBound hprime valuationInProof_87 ht₀ hs hPBoundHprime hT hclImpl
  obtain ⟨P₀, hP₀, matrixZMod_46, hk, hderImpl⟩ :=
    hprimeExacts_3 hVC iSupConstZero hRed L w j₀ a b l θ t₀ p s T hp hPBound hprime valuationInProof_87 ht₀ hs hPBoundHprime hT hclImpl
  exact hprimeHcong hDiv onePointZMod_41 skelInProof_7 hInt L w j₀ a b l θ t₀ p T P₀ hp hPBound hprime valuationInProof_87 ht₀
    hT hP₀ matrixZMod_46 hk hderImpl

private theorem hprimeExacts_4 (hVC : WeierstrassCurveVariableChange)
    (xRepInProof_4 : PolynomialNatDegreeCondition_3) (hNF : NumberFieldWeierstrassCurveCondition_71) (realInProof_73 : WeierstrassCurveVariableChange_3)
    (xRepInProof_5 : NumberFieldWeierstrassCurveCondition_56) (finInfLeD : NumberFieldHeightOneSpectrum_117) : NumberFieldWeierstrassCurveCondition_34 := by
  intro F L _ _ _ _ W p T w ξ hΔ hp hPBound hT hξ subgroupSubgroupEquiv_5
  obtain ⟨j₀, a, b, l, θ, hprime, aevalInProof_80, univInvFun⟩ := xRepInProof_5 F L W p T w ξ hΔ hp hPBound hT hξ subgroupSubgroupEquiv_5
  have hMulLeAdd : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨valuationInProof_87, hCoeffIdentity_27, -⟩ := subgroupSubgroupEquiv_5
  obtain ⟨h6Impl, -⟩ := valuationIdentity_180 w p valuationInProof_87
  obtain ⟨-, -, h1728⟩ := valuationIdentity_44 w h6Impl
  have hBaseChangeEqAlgebraMap : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have hjL : jInv (W.baseChange L) = algebraMap F L (W.c₄ ^ 3 / W.Δ) := jInvEqAlgebraMap W
  have hc₄ : j₀ = 1728 → (W.baseChange L).c₄ ≠ 0 := by
    rintro rfl h0
    have : jInv (W.baseChange L) = 0 := by simp [jInv, h0]
    rw [this] at aevalInProof_80
    norm_num [h1728] at aevalInProof_80
  have hValueNeZero_19 : j₀ = 0 → (W.baseChange L).c₆ ≠ 0 := by
    rintro rfl h0
    have : jInv (W.baseChange L) = 1728 := by
      rw [jInv, div_eq_iff hBaseChangeEqAlgebraMap]
      linear_combination ((W.baseChange L).c_relation).symm + (W.baseChange L).c₆ * h0
    rw [this] at aevalInProof_80
    norm_num [h1728] at aevalInProof_80
  obtain ⟨L', _, _, _, w', r, t₀, C, s, hr, hvalImpl, ht₀, hC, hs, hPBoundHprime⟩ :=
    hNF L (W.baseChange L) w j₀ p hBaseChangeEqAlgebraMap hp hMulLeAdd hc₄ hValueNeZero_19 h6Impl (hjL ▸ hCoeffIdentity_27) aevalInProof_80
  obtain ⟨ε, hε⟩ := hVC L' ((W.baseChange L).baseChange L') C
  let matrixInProof_24 : ((W.baseChange L).baseChange L').toAffine.Point :=
    Affine.Point.map (W' := W.baseChange L) (Algebra.ofId L L') T
  have hMatrixEqAlgebraMap_3 : matrixInProof_24.xRep 0 = algebraMap L L' (T.xRep 0) := weierstrassCurveAffine_3 (W.baseChange L) T
  have hAddOrderOfIdentity_3 : addOrderOf matrixInProof_24 = p := by
    rw [← hT]
    exact addOrderOf_injective _ (Affine.Point.map_injective _) T
  let T' := ε.symm matrixInProof_24
  have hXRepEqAlgebraMap : (ε T').xRep 0 = algebraMap L L' (T.xRep 0) := by
    simp only [T', AddEquiv.apply_symm_apply, hMatrixEqAlgebraMap_3]
  have hMaxContactReductionEqBy : addOrderOf T' = p := by
    rw [← hAddOrderOfIdentity_3]
    exact addOrderOf_injective ε.symm.toAddMonoidHom ε.symm.injective matrixInProof_24
  have hclImpl := univInvFun L' w' r t₀ C ε T' hr hvalImpl ht₀ hC hε hXRepEqAlgebraMap
  have hValuationIdentity_60 : w'.valuation L' (6 * p : L') = 1 := by
    have := hvalImpl (6 * p : L)
    rw [valuationInProof_87, one_pow, map_mul, map_natCast, map_ofNat] at this
    exact this
  have hprime' : CorollariesCondition_11 p j₀ a b l (algebraMap L L' θ) := by
    obtain ⟨h1 | h2, hd⟩ := hprime
    · obtain ⟨e1, e2, e3Impl, e4⟩ := h1
      refine ⟨Or.inl ⟨e1, ?_, e3Impl, e4⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, e2, map_zero]
    · obtain ⟨e1, e2, e3Impl, e4⟩ := h2
      refine ⟨Or.inr ⟨e1, ?_, e3Impl, e4⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, ← map_add, e2, map_zero]
  have key := finInfLeD L' w' j₀ a b l (algebraMap L L' θ) t₀ p s
  rw [← hC] at key
  obtain ⟨u', φ', hu', hφ', -, hValuation_6⟩ := key T' hp hPBound hprime' hValuationIdentity_60 ht₀ hs hPBoundHprime hMaxContactReductionEqBy hclImpl
  have hBaseChangeDistinct_7 : ((W.baseChange L).baseChange L').Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hBaseChangeEqAlgebraMap
  have hJImpl : jInv (C • (W.baseChange L).baseChange L') =
      algebraMap L L' (jInv (W.baseChange L)) := by
    rw [jInvIdentity_5, jInvEqAlgebraMap]
  have hQ : icoXRep (C • (W.baseChange L).baseChange L') p T' =
      algebraMap L L' (icoXRep (W.baseChange L) p T) := by
    rw [realInProof_73 L' ((W.baseChange L).baseChange L') C ε p T' hBaseChangeDistinct_7 hε hp hMaxContactReductionEqBy]
    simp only [T', AddEquiv.apply_symm_apply]
    exact icoXRepBaseChange (W.baseChange L) p T
  obtain ⟨u, hu, hmapImpl, hu0⟩ := algebraMapIdentity_366 p hp.ne_zero j₀ hξ hu'
  rw [← hmapImpl] at hφ'
  obtain ⟨φ, hφ, hAlgebraMapIdentity_102⟩ := powerSeriesIdentity_49 xRepInProof_4 j₀ hMulLeAdd u hu0 φ' hφ'
  refine ⟨j₀, u, φ, hu, hφ, aevalInProof_80, fun μ => ⟨?_, ?_⟩⟩
  · obtain ⟨c1, -⟩ := hValuation_6 μ
    rw [← hAlgebraMapIdentity_102, coeff_map, hvalImpl] at c1
    exact iLeJ hr.ne' (by rwa [one_pow])
  · obtain ⟨-, c2⟩ := hValuation_6 μ
    have hMulStrictBound : ((j₀ : ℤ) : L') = algebraMap L L' (j₀ : L) := (map_intCast _ _).symm
    rw [hQ, hJImpl, ← hAlgebraMapIdentity_102, trunc_map, hMulStrictBound, ← map_sub, Polynomial.eval_map,
      ← map_sub (algebraMap L L') (jInv (W.baseChange L)) (j₀ : L), Polynomial.eval₂_at_apply,
      ← map_sub, hvalImpl, hvalImpl, ← pow_mul, mul_comm, pow_mul] at c2
    exact iLeJ hr.ne' c2

theorem hprimeExacts_2 : CorollariesCondition_324 :=
  fun hVC xRepInProof_4 hNF realInProof_73 xRepInProof_5 hDiv iSupConstZero hRed onePointZMod_41 skelInProof_7 hInt =>
    hprimeExacts_4 hVC xRepInProof_4 hNF realInProof_73 xRepInProof_5
      (hprimeHprimeExacts hVC hDiv iSupConstZero hRed onePointZMod_41 skelInProof_7 hInt)

end Corollaries
