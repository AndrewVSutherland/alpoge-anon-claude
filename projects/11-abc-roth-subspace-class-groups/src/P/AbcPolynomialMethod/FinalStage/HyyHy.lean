import P.AbcPolynomialMethod.FinalStage.PrimesPadicValIntCondition

section

noncomputable section

namespace ExplicitBounds.PadicValRatPadicValNatTheory

open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem valuationIdentityIdentity_20 (w : SharpInequalityReduction.heightOneSpectrum_3 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (y * y') = SharpInequalityReduction.sInfMatrixGt w y + SharpInequalityReduction.sInfMatrixGt w y' := by
  unfold SharpInequalityReduction.sInfMatrixGt
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

theorem valuationIdentityIdentity_21 (w : SharpInequalityReduction.heightOneSpectrum_3 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (y / y') = SharpInequalityReduction.sInfMatrixGt w y - SharpInequalityReduction.sInfMatrixGt w y' := by
  have h := valuationIdentityIdentity_20 w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

theorem orderIdentity_3 (w : SharpInequalityReduction.heightOneSpectrum_3 L) (y : L) (n : ℕ) : SharpInequalityReduction.sInfMatrixGt w (y ^ n) = n *
    SharpInequalityReduction.sInfMatrixGt w y := by
  unfold SharpInequalityReduction.sInfMatrixGt
  rw [map_pow, WithZero.log_pow]
  ring

theorem valuationIdentityIdentity_6 (w : SharpInequalityReduction.heightOneSpectrum_3 L) (y : L) : SharpInequalityReduction.sInfMatrixGt w (-y) =
    SharpInequalityReduction.sInfMatrixGt w y := by
  unfold SharpInequalityReduction.sInfMatrixGt
  rw [Valuation.map_neg]

theorem valuationIffValuationIdentity_2 (w : SharpInequalityReduction.heightOneSpectrum_3 L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ SharpInequalityReduction.sInfMatrixGt w y) ∧ (w.valuation L y = 1 ↔
        SharpInequalityReduction.sInfMatrixGt w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold SharpInequalityReduction.sInfMatrixGt
  refine ⟨?_, ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem valuationEqOne_77 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw :
    SharpInequalityReduction.AlgebraMapDefsCondition w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem valuationIdentityPos_2 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) : 0 <
    SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  obtain ⟨h1, h2⟩ := valuationIffValuationIdentity_2 w (Nat.cast_ne_zero.2 hw.1.ne_zero)
  exact (h1.1 hlt.le).lt_of_ne fun h ↦ hlt.ne (h2.2 h.symm)

theorem valuationIdentityEqZero {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q)
    {m : ℕ} (hm : ¬ q ∣ m) :
    SharpInequalityReduction.sInfMatrixGt w (m : L) = 0 := by
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm (dvd_zero q))
  refine (valuationIffValuationIdentity_2 w hm0).2.1 ?_
  exact_mod_cast valuationEqOne_77 hw (u := m) (by exact_mod_cast hm)

theorem valuationIdentityEqAsIdeal {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) {n : ℕ}
    (hn : n ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (n : L) = padicValNat q n * SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have hPrimeNatAbs : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h ↦ hPrimeNatAbs (h ▸ dvd_zero q)
  have hq0Impl : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
  rw [Nat.cast_mul, Nat.cast_pow, valuationIdentityIdentity_20 w (pow_ne_zero _ hq0Impl) hm0, orderIdentity_3,
    valuationIdentityEqZero hw hPrimeNatAbs, Nat.factorization_def n hw.1, add_zero]

theorem valuationIdentityEqPadicValInt {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) {m : ℤ}
    (hm : m ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (m : L) = padicValInt q m * SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have key : SharpInequalityReduction.sInfMatrixGt w (m : L) = SharpInequalityReduction.sInfMatrixGt w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h <;> conv_lhs => rw [h]
    · rw [Int.cast_natCast]
    · rw [Int.cast_neg, Int.cast_natCast, valuationIdentityIdentity_6]
  rw [key, valuationIdentityEqAsIdeal hw (Int.natAbs_ne_zero.2 hm)]
  rfl

theorem valuationIdentityEqPadicValRat {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) {a : ℚ}
    (ha : a ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (a : L) = padicValRat q a * SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, valuationIdentityIdentity_21 w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    valuationIdentityEqPadicValInt hw hnum, valuationIdentityEqAsIdeal hw a.den_nz, padicValRat]
  ring

theorem valuationLeOne_4 (w : SharpInequalityReduction.heightOneSpectrum_3 L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 :=
  w.valuation_le_one (⟨x, hx⟩ : 𝓞 L)

theorem castPosHy : NumberFieldPadicValRatCondition := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < SharpInequalityReduction.sInfMatrixGt w (q : L) := Int.cast_pos.2 (valuationIdentityPos_2 hw)
  refine ⟨fun a ha ↦ ?_, fun y y' hy hy' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [SharpInequalityReduction.clsInProof_2, valuationIdentityEqPadicValRat hw ha, Int.cast_mul, mul_div_assoc, div_self
      hq.ne', mul_one]
  · rw [SharpInequalityReduction.clsInProof_2, SharpInequalityReduction.clsInProof_2, SharpInequalityReduction.clsInProof_2,
      valuationIdentityIdentity_20 w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuationIffValuationIdentity_2 w hy
    rw [h1, h2, SharpInequalityReduction.clsInProof_2, le_div_iff₀ hq, zero_mul, div_eq_zero_iff, or_iff_left
        hq.ne']
    constructor <;> norm_cast

theorem hyyHy_2 : NumberFieldIsIntegralCondition_6 := by
  intro L _ _ w q v y y' hw hvImpl hyy' hy hy'
  have hv0Impl : (v : L) ≠ 0 := Int.cast_ne_zero.2 hvImpl
  have hy0 := left_ne_zero_of_mul_eq_one hyy'
  have hValuationDistinct := right_ne_zero_of_mul_eq_one hyy'
  have hint : ∀ z : L, z ≠ 0 → IsIntegral ℤ ((v : L) * z) → 0 ≤ SharpInequalityReduction.sInfMatrixGt w (v : L) +
      SharpInequalityReduction.sInfMatrixGt w z :=
    fun z hz h ↦ valuationIdentityIdentity_20 w hv0Impl hz ▸
      (valuationIffValuationIdentity_2 w (mul_ne_zero hv0Impl hz)).1.1
        (valuationLeOne_4 w h)
  have h1 := hint y hy0 hy
  have h2 := hint y' hValuationDistinct hy'
  have h3 : SharpInequalityReduction.sInfMatrixGt w y + SharpInequalityReduction.sInfMatrixGt w y' = 0 := by
    rw [← valuationIdentityIdentity_20 w hy0 hValuationDistinct, hyy']
    simp [SharpInequalityReduction.sInfMatrixGt]
  rw [valuationIdentityEqPadicValInt hw hvImpl] at h1 h2
  have hZImpl : |SharpInequalityReduction.sInfMatrixGt w y| ≤ (padicValInt q v : ℤ) * SharpInequalityReduction.sInfMatrixGt w (q : L) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hq : (0 : ℝ) < SharpInequalityReduction.sInfMatrixGt w (q : L) := Int.cast_pos.2 (valuationIdentityPos_2 hw)
  rw [SharpInequalityReduction.clsInProof_2, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact_mod_cast hZImpl

end ExplicitBounds.PadicValRatPadicValNatTheory
