import P.AbcPolynomialMethod.FinalStage.LinearOrderArchPlaceData

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.SymbolBound
open Polynomial NumberField IsDedekindDomain NumberFieldAbc.FinalStage

namespace ArithmeticVariantsCondition_29

section FiniteDimensionalSubalgebraCondition
variable {L : Type} [Field L] [NumberField L]

theorem orderIdentity_2 (w : HeightOneSpectrum (𝓞 L)) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (y * z) = SharpInequalityReduction.sInfMatrixGt w y + SharpInequalityReduction.sInfMatrixGt w z := by
  unfold SharpInequalityReduction.sInfMatrixGt
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

theorem valuationIdentityPos_2 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : SharpInequalityReduction.AlgebraMapDefsCondition w q) :
    0 < SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have hNeInProof : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have h := (WithZero.log_lt_log hNeInProof one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold SharpInequalityReduction.sInfMatrixGt
  omega

theorem mulEqAdd_39 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : SharpInequalityReduction.AlgebraMapDefsCondition w q) {y : L}
    (hy : y ≠ 0) :
    SharpInequalityReduction.clsInProof_2 w q ((q : L) * y) = 1 + SharpInequalityReduction.clsInProof_2 w q y := by
  have hq0Impl : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have h : (0 : ℝ) < SharpInequalityReduction.sInfMatrixGt w (q : L) := by exact_mod_cast valuationIdentityPos_2 hq
  unfold SharpInequalityReduction.clsInProof_2
  rw [orderIdentity_2 w hq0Impl hy]
  push_cast
  field_simp

theorem valueEqZero_310 {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    SharpInequalityReduction.clsInProof_2 w q y = 0 := by
  simp [SharpInequalityReduction.clsInProof_2, SharpInequalityReduction.sInfMatrixGt, h]

theorem maxEqZero_3 {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h₀ : w.valuation L y = 1)
    (h₁ : w.valuation L (1 - y) = 1) : SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 w q) y = 0 :=
        by
  simp [SharpInequalityReduction.maxInProof_10, valueEqZero_310 q h₀, valueEqZero_310 q h₁]

theorem valuationEqOne_92 {F : Type} [Field F] [NumberField F] (ψ : F →ₐ[ℚ] L)
    (P : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F}
    (hy : P.valuation F y = 1) : w.valuation L (ψ y) = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h₁ : 1 ≤ w.valuation L (ψ y) := not_lt.1 fun h => (hP y).2 h |>.ne hy
  have h₂ : 1 ≤ w.valuation L (ψ y⁻¹) :=
      not_lt.1 fun h => (hP y⁻¹).2 h |>.ne (by rw [map_inv₀, hy, inv_one])
  have h₃ : w.valuation L (ψ y) * w.valuation L (ψ y⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one, map_one]
  exact le_antisymm (h₃ ▸ le_mul_of_one_le_right' h₂) h₁

end FiniteDimensionalSubalgebraCondition

theorem valueNonneg_266 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) :
    0 ≤ valuationValuationIdentity P q x₀ := by
  unfold valuationValuationIdentity
  split_ifs
  · have h : (1 : ℝ) / (SharpInequalityReduction.sInfMatrixGt P (q : F) : ℝ) ≤ 1 := by
      rcases le_or_gt (SharpInequalityReduction.sInfMatrixGt P (q : F)) 0 with h | h
      · exact (div_nonpos_of_nonneg_of_nonpos zero_le_one (by exact_mod_cast h)).trans zero_le_one
      · rw [div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    linarith
  · exact zero_le_one

section Padic
variable {q : ℕ} [Fact q.Prime]

theorem padicNormLeOne {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero h]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
        (neg_nonpos.2 ht)

theorem padicNormLtOne {t : ℚ} (ht : 0 ≤ padicValRat q t) :
    padicNorm q (q * t) < 1 := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  have h₁ := padicNormLeOne (q := q) ht
  have h₂ : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  exact (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg q)) h₁).trans_lt h₂

end Padic

theorem valuationIdentityIdentity_14 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) : valuationIdentity_9 t (fun l => ∑ b, c b * v b l) f = ∑ b,
        c b * valuationIdentity_9 t (v b) f := by
  unfold valuationIdentity_9
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem valuationIdentityIdentity_22 {d : ℕ} (t u : Fin d → ℚ) (r : ℚ) (f : MvPolynomial (Fin d) ℚ) :
    valuationIdentity_9 t (r • u) f = r * valuationIdentity_9 t u f := by
  unfold valuationIdentity_9
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem valuationIdentityEqMul_2 {d s : ℕ} {ι : Type} (t : Fin d → ℚ) (C' : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ)
    (f : MvPolynomial (Fin d) ℚ) (l : ι)
    (hl : ∀ b, V b l / x l = valuationIdentity_9 t (v b) f) (a : Fin s) :
    valuationIdentity_9 t ((C' * v) a) f = (C' * V) a l / x l := by
  have h : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  rw [h, valuationIdentityIdentity_14]
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc, hl]

end ArithmeticVariantsCondition_29

open ArithmeticVariantsCondition_29 in
theorem hrowsValuationIdentity : ArithmeticVariantsCondition_29 := by
  intro indepInProof_39 hSLImpl hMulEqOne_2 errInProof_14 hMem_2 F L ι _ _ _ _ d s e x₀ v x V ψ P w q C hG hw hDLtQ hP hdetImpl hC hrows
  obtain ⟨hd, hx0, hx1, -, lmulCharpoly_4, hsym⟩ := hG
  rcases s with _ | n
  · simp [SharpInequalityReduction.clsInProof_2, SharpInequalityReduction.sInfMatrixGt]
  have : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨C', a₀, hHrows_4, ⟨c, hc, hclImpl⟩, hint⟩ := indepInProof_39 ι n q x V C hw.1 hrows
  have hDetIdentity_2 : (matrixInProof_164 x₀ ψ (C * v)).det = (matrixInProof_164 x₀ ψ (C' * v)).det := by
    rw [hMulEqOne_2, hMulEqOne_2, hHrows_4]
  have inlInr : (matrixInProof_164 x₀ ψ (C' * v)).det ≠ 0 := by
    rw [hMulEqOne_2, hHrows_4]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) hdetImpl
  have hsum : ∑ a, ∑ a', (if a = a₀ then valuationValuationIdentity (P a') q x₀ else 0) = ∑ a',
      valuationValuationIdentity (P a') q x₀ := by
    rw [Finset.sum_comm]
    simp
  rw [hDetIdentity_2, Finset.sum_sub_distrib, ← hsum]
  refine hMem_2 L w q (n + 1) _
      (fun a' => SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 w q) (ψ a' x₀))
    (fun a a' => if a = a₀ then valuationValuationIdentity (P a') q x₀ else 0) hw
    (fun a a' => by split_ifs; exacts [valueNonneg_266 _ _ _, le_rfl]) ?_ inlInr
  intro a a' hNeInProof
  simp only [matrixInProof_164, Matrix.of_apply] at hNeInProof ⊢
  have equationInProof : FinalStage.valuationIdentity_5 x₀ ((C' * v) a) ≠ 0 := fun h => hNeInProof (by rw [h, map_zero])
  have mulLeAdd : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  split_ifs with ha
  ·
    rw [← ha] at hclImpl
    have hValuationIdentity_53 : FinalStage.valuationIdentity_5 x₀ (0 : Fin d → ℚ) = 0 := by simpa using hSLImpl F d x₀ 1 0 0
    have hslImpl : FinalStage.valuationIdentity_5 x₀ ((q : ℚ) • (C' * v) a) = (q : F) * FinalStage.valuationIdentity_5 x₀ ((C' * v) a) := by
      simpa [hValuationIdentity_53] using hSLImpl F d x₀ q ((C' * v) a) 0
    have hψ : ψ a' (FinalStage.valuationIdentity_5 x₀ ((q : ℚ) • (C' * v) a)) = (q : L) * ψ a' (FinalStage.valuationIdentity_5 x₀ ((C' *
        v) a)) := by
      rw [hslImpl, map_mul, map_natCast]
    have hValuationIdentityDistinct_2 : FinalStage.valuationIdentity_5 x₀ ((q : ℚ) • (C' * v) a) ≠ 0 := by
      rw [hslImpl]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hw.1.ne_zero) equationInProof
    have hov : SharpInequalityReduction.clsInProof_2 w q (ψ a' (FinalStage.valuationIdentity_5 x₀ ((q : ℚ) • (C' * v) a))) =
        1 + SharpInequalityReduction.clsInProof_2 w q (ψ a' (FinalStage.valuationIdentity_5 x₀ ((C' * v) a))) := by
      rw [hψ, mulEqAdd_39 hw hNeInProof]
    obtain ⟨γ, hγ⟩ := lmulCharpoly_4 ((q : ℚ) • C' a)
    have hu : (fun l => ∑ b, ((q : ℚ) • C' a) b * v b l) = (q : ℚ) • (C' * v) a := by
      funext l
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [hu] at hγ
    have hcong : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f ≠ 0 →
        padicNorm q (valuationIdentity_9 (SharpInequalityReduction.lmulCharpoly d x₀) ((q : ℚ) • (C' * v) a) f -
          (q * c) * padicValRat q (MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f)) < 1 := by
      intro f hf h0
      obtain ⟨l, hxl, hl⟩ := hsym f hf h0
      have hfac : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
      have hvImpl : padicValRat q (x l) = padicValRat q (MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀)
          f) := by
        rw [hxl, padicValRat.mul (pow_ne_zero _ hfac) h0, padicValRat.pow, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd ((Nat.Prime.dvd_factorial hw.1).not.2 (by omega))]
        simp
      rw [valuationIdentityIdentity_22, valuationIdentityEqMul_2 _ C' v x V f l hl, ← hvImpl]
      have h : (q : ℚ) * ((C' * V) a l / x l) - q * c * padicValRat q (x l) =
          q * ((C' * V) a l / x l - c * padicValRat q (x l)) := by ring
      rw [h]
      exact padicNormLtOne (hclImpl l)
    have hint' : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        padicNorm q (valuationIdentity_9 (SharpInequalityReduction.lmulCharpoly d x₀) ((q : ℚ) • (C' * v) a) f) ≤ 1 := by
      intro f hf
      by_cases h0 : MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f = 0
      · simp [valuationIdentity_9, h0]
      have hρ : padicNorm q ((q : ℚ) * c * padicValRat q
          (MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f)) ≤ 1 := by
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans
            (padicNormLeOne hc)
      calc padicNorm q (valuationIdentity_9 (SharpInequalityReduction.lmulCharpoly d x₀) ((q : ℚ) • (C' * v) a) f)
          = padicNorm q ((valuationIdentity_9 (SharpInequalityReduction.lmulCharpoly d x₀) ((q : ℚ) • (C' * v) a) f -
              (q * c) * padicValRat q (MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f)) +
              (q * c) * padicValRat q (MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f)) := by
                rw [sub_add_cancel]
        _ ≤ _ := padicNorm.nonarchimedean
        _ ≤ 1 := max_le (hcong f hf h0).le hρ
    have hHintIdentity := errInProof_14 F L (ψ a') w q d x₀ ((q : ℚ) • (C' * v) a) γ hd hw hx0 hx1 hγ hValuationIdentityDistinct_2 hint'
    unfold valuationValuationIdentity
    split_ifs with hunit
    · have hw0 := valuationEqOne_92 (ψ a') (P a') w (hP a') hunit.1
      have hw1 : w.valuation L (1 - ψ a' x₀) = 1 := by
        rw [Valuation.map_sub_swap, ← map_one (ψ a'), ← map_sub]
        exact valuationEqOne_92 (ψ a') (P a') w (hP a') hunit.2
      rw [maxEqZero_3 q hw0 hw1]
      have h := hHintIdentity.2.2 hDLtQ ((q : ℚ) * c) (padicNormLeOne hc) hcong hw0 (P a') (hP a')
      rw [hov] at h
      linarith
    · have h := hHintIdentity.2.1 hDLtQ
      rw [hov] at h
      linarith
  ·
    obtain ⟨γ, hγ⟩ := lmulCharpoly_4 (C' a)
    rw [← mulLeAdd] at hγ
    rw [sub_zero]
    refine (errInProof_14 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ equationInProof ?_).2.1 hDLtQ
    intro f hf
    by_cases h0 : MvPolynomial.eval (SharpInequalityReduction.lmulCharpoly d x₀) f = 0
    · simp [valuationIdentity_9, h0]
    obtain ⟨l, -, hl⟩ := hsym f hf h0
    rw [valuationIdentityEqMul_2 _ C' v x V f l hl]
    exact padicNormLeOne (hint a ha l)

end ExplicitBounds.NumberFieldAbc.SymbolBound
