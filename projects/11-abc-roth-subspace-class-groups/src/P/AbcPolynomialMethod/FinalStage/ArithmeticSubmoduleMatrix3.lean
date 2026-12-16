import P.AbcPolynomialMethod.FinalStage.Shift
import P.AbcPolynomialMethod.FinalStage.PrimesPadicValIntCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.FiniteDimensionalSubalgebraCondition.CoprimeOrdComplOrdProjMulOrdComplTheory_2
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem valuationIdentityIdentity_20 (w : SharpInequalityReduction.heightOneSpectrum_3 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠
    0) :
    SharpInequalityReduction.sInfMatrixGt w (y * y') = SharpInequalityReduction.sInfMatrixGt w y + SharpInequalityReduction.sInfMatrixGt w y' := by
  unfold SharpInequalityReduction.sInfMatrixGt
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

private theorem valuationIdentityIdentity_21 (w : SharpInequalityReduction.heightOneSpectrum_3 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠
    0) :
    SharpInequalityReduction.sInfMatrixGt w (y / y') = SharpInequalityReduction.sInfMatrixGt w y - SharpInequalityReduction.sInfMatrixGt w y' := by
  have h := valuationIdentityIdentity_20 w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

private theorem valuationIdentityIdentity_19 (w : SharpInequalityReduction.heightOneSpectrum_3 L) (y : L) (n : ℕ) : SharpInequalityReduction.sInfMatrixGt w (y
    ^ n) = n * SharpInequalityReduction.sInfMatrixGt w y := by
  unfold SharpInequalityReduction.sInfMatrixGt
  rw [map_pow, WithZero.log_pow]
  ring

private theorem valuationIdentityIdentity_26 (w : SharpInequalityReduction.heightOneSpectrum_3 L) (y : L) : SharpInequalityReduction.sInfMatrixGt w (-y) =
    SharpInequalityReduction.sInfMatrixGt w y := by
  unfold SharpInequalityReduction.sInfMatrixGt
  rw [Valuation.map_neg]

private theorem valuationIffValuationIdentity_2 (w : SharpInequalityReduction.heightOneSpectrum_3 L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ SharpInequalityReduction.sInfMatrixGt w y) ∧ (w.valuation L y = 1 ↔
        SharpInequalityReduction.sInfMatrixGt w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold SharpInequalityReduction.sInfMatrixGt
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  · constructor
    · intro h1
      simp [h1]
    · intro h0
      rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem valuationIdentityPos_2 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q)
    : 0 < SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have hq0Impl : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 :=
        (w.valuation_lt_one_iff_mem _).2 hw.2
    simpa using h
  have h := valuationIffValuationIdentity_2 w hq0Impl
  have h1 := h.1.1 hlt.le
  have h2 : SharpInequalityReduction.sInfMatrixGt w (q : L) ≠ 0 := fun h0 => hlt.ne (h.2.2 h0)
  omega

private theorem valuationIdentityEqZero {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw :
    SharpInequalityReduction.AlgebraMapDefsCondition w q) {m : ℕ} (hm : ¬ q ∣ m) :
    SharpInequalityReduction.sInfMatrixGt w (m : L) = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero q)
  have hmem : (m : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    obtain ⟨a, b, hab⟩ :=
      (Nat.isCoprime_iff_coprime.2 (hw.1.coprime_iff_not_dvd.2 hm)).map (Int.castRingHom (𝓞 L))
    simp only [eq_intCast, Int.cast_natCast] at hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hw.2) (Ideal.mul_mem_left _ b hmem)
  have h1 : w.valuation L (m : L) = 1 := by
    have hle : w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    have hnlt : ¬ w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) < 1 :=
      fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)
    simp only [map_natCast] at hle hnlt
    exact le_antisymm hle (not_lt.1 hnlt)
  exact (valuationIffValuationIdentity_2 w (Nat.cast_ne_zero.2 hm0)).2.1 h1

private theorem valuationIdentityEqAsIdeal {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q)
    {n : ℕ} (hn : n ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (n : L) = padicValNat q n * SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have hPrimeNatAbs : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h] at hPrimeNatAbs
    exact hPrimeNatAbs (dvd_zero q)
  have hq0Impl : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← hsplit]
  rw [Nat.cast_mul, Nat.cast_pow, valuationIdentityIdentity_20 w (pow_ne_zero _ hq0Impl) hm0, valuationIdentityIdentity_19,
    valuationIdentityEqZero hw hPrimeNatAbs, Nat.factorization_def n hw.1, add_zero]

private theorem valuationIdentityEqPadicValInt {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q)
    {m : ℤ} (hm : m ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (m : L) = padicValInt q m * SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have key : SharpInequalityReduction.sInfMatrixGt w (m : L) = SharpInequalityReduction.sInfMatrixGt w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, valuationIdentityIdentity_26]
  rw [key, valuationIdentityEqAsIdeal hw (Int.natAbs_ne_zero.2 hm)]
  rfl

private theorem valuationIdentityEqPadicValRat {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q)
    {a : ℚ} (ha : a ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (a : L) = padicValRat q a * SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, valuationIdentityIdentity_21 w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    valuationIdentityEqPadicValInt hw hnum, valuationIdentityEqAsIdeal hw a.den_nz, padicValRat]
  ring

end ExplicitBounds.NumberFieldAbc.FiniteDimensionalSubalgebraCondition.CoprimeOrdComplOrdProjMulOrdComplTheory_2

namespace ExplicitBounds.NumberFieldAbc.FiniteDimensionalSubalgebraCondition
open NumberField IsDedekindDomain CoprimeOrdComplOrdProjMulOrdComplTheory_2

theorem arithmeticSubmoduleMatrix_35 : PadicValRatPadicValNatTheory.NumberFieldPadicValRatCondition := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < SharpInequalityReduction.sInfMatrixGt w (q : L) := Int.cast_pos.2 (valuationIdentityPos_2 hw)
  refine ⟨fun a ha => ?_, fun y y' hy hy' => ?_, fun y hy => ?_⟩
  · unfold SharpInequalityReduction.clsInProof_2
    rw [valuationIdentityEqPadicValRat hw ha, Int.cast_mul, mul_div_assoc, div_self hq.ne', mul_one]
  · unfold SharpInequalityReduction.clsInProof_2
    rw [valuationIdentityIdentity_20 w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuationIffValuationIdentity_2 w hy
    unfold SharpInequalityReduction.clsInProof_2
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [le_div_iff₀ hq, zero_mul]
      constructor <;> intro h <;> exact_mod_cast h
    · rw [div_eq_zero_iff, or_iff_left hq.ne']
      constructor <;> intro h <;> exact_mod_cast h

end ExplicitBounds.NumberFieldAbc.FiniteDimensionalSubalgebraCondition
