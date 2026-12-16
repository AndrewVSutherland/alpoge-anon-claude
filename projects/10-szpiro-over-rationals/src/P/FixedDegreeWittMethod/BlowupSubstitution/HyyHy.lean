module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition2

@[expose] public section

namespace Arithmetic.WittVectorMethod.BlowupSubstitution

open NumberField IsDedekindDomain Arithmetic.WittVectorMethod.Core

variable {L : Type} [Field L] [NumberField L]

theorem asIdealNotMem {w : PrImpl L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : (u : 𝓞 L) ∉ w.asIdeal := by
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem valuationEqOne_77 {w : PrImpl L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact asIdealNotMem hw hu

theorem valuationLtOne_27 {w : PrImpl L} {q : ℕ} (hw : Over w q) : w.valuation L (q : L) < 1 := by
  rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
    HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact hw.2

theorem valuationLeOne_4 (w : PrImpl L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 := by
  rw [show x = algebraMap (𝓞 L) L ⟨x, hx⟩ from rfl]
  exact w.valuation_le_one _

theorem valuationIdentityPos_8 {w : PrImpl L} {q : ℕ} {v : ℤ} {y y' : L} (hw : Over w q) (hvImpl : v ≠ 0)
    (hyy' : y * y' = 1) (hy : IsIntegral ℤ ((v : L) * y)) (hy' : IsIntegral ℤ ((v : L) * y')) :
    0 < valuationIdentity w (q : L) ∧ |valuationIdentity w y| ≤ (padicValInt q v : ℤ) * valuationIdentity w (q : L) := by
  haveI : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := q) v
  have hLogBound_46 : ¬ (q : ℤ) ∣ u := by
    rintro ⟨c, rfl⟩
    have hdvd : (q : ℤ) ^ (padicValInt q v + 1) ∣ v := ⟨c, hu.trans (by ring)⟩
    rcases (padicValInt_dvd_iff (padicValInt q v + 1) v).1 hdvd with h | h
    · exact hvImpl h
    · omega
  have algebraMapInProof_161 : (v : L) = (q : L) ^ padicValInt q v * (u : L) := by
    have h := congrArg (fun t : ℤ => (t : L)) hu
    push_cast at h
    exact h
  have hq0Impl : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul_eq_one hyy')
  have hValuationDistinct : w.valuation L y' ≠ 0 := (Valuation.ne_zero_iff _).2 (right_ne_zero_of_mul_eq_one hyy')
  have hValuationNePowNeZero : w.valuation L (q : L) ^ padicValInt q v ≠ 0 := pow_ne_zero _ hq0Impl
  have hVv : w.valuation L (v : L) = w.valuation L (q : L) ^ padicValInt q v := by
    rw [algebraMapInProof_161, map_mul, map_pow, valuationEqOne_77 hw hLogBound_46, mul_one]
  have hb : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one, WithZero.log_lt_log hq0Impl one_ne_zero]
    exact valuationLtOne_27 hw
  have key : ∀ z : L, w.valuation L z ≠ 0 → IsIntegral ℤ ((v : L) * z) →
      (padicValInt q v : ℤ) * WithZero.log (w.valuation L (q : L)) + WithZero.log (w.valuation L z) ≤ 0 := by
    intro z hz hint
    have h1 := valuationLeOne_4 w hint
    rw [map_mul, hVv] at h1
    rw [← WithZero.log_le_log (mul_ne_zero hValuationNePowNeZero hz) one_ne_zero, WithZero.log_one,
      WithZero.log_mul hValuationNePowNeZero hz, WithZero.log_pow, nsmul_eq_mul] at h1
    exact h1
  have h1 := key y hy0 hy
  have h2 := key y' hValuationDistinct hy'
  have h3 : WithZero.log (w.valuation L y) + WithZero.log (w.valuation L y') = 0 := by
    rw [← WithZero.log_mul hy0 hValuationDistinct, ← map_mul, hyy', map_one, WithZero.log_one]
  unfold valuationIdentity
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem hyyHy : NumberFieldOverCondition_6 := by
  intro L _ _ w q v y y' hw hvImpl hyy' hy hy'
  obtain ⟨hq, hle⟩ := valuationIdentityPos_8 hw hvImpl hyy' hy hy'
  have hMulLeM : (0 : ℝ) < (valuationIdentity w (q : L) : ℝ) := by exact_mod_cast hq
  unfold pMemIdeal
  rw [abs_div, abs_of_pos hMulLeM, div_le_iff₀ hMulLeM]
  exact_mod_cast hle

end Arithmetic.WittVectorMethod.BlowupSubstitution
