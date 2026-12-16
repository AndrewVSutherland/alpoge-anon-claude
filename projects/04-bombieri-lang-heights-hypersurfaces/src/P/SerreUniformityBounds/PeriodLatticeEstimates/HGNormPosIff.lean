module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionExpConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairIndepTheory

open Real

namespace CorollariesCondition_160

private lemma valueNeZero_180 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private lemma oddInProof_2 (l : ℝ) (T : ℕ) : Odd (corollariesInProof_69 l T) := by
  unfold corollariesInProof_69
  exact odd_two_mul_add_one _

private lemma expBound_217 (Λ : PeriodPair) (p T a : ℕ) (l : ℝ) (hp : 0 < p) (ha : a ≤ T)
    (hω : ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100)) :
    (p : ℝ) * (a + 1) * expInProof_62 p T l ≤ Real.exp (-l ^ 2) * ‖Λ.ω₁‖ := by
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (valueNeZero_180 Λ)
  have hValueEqZero_17 : (0 : ℝ) < p := by exact_mod_cast hp
  have hE : 0 < Real.exp (l / 100) := Real.exp_pos _
  have hr : 0 < Real.exp (-l ^ 2) := Real.exp_pos _
  have haTImpl : (a : ℝ) + 1 ≤ T + 1 := by gcongr
  have hT : (0 : ℝ) < T + 1 := by positivity
  have hinv : 1 ≤ ‖Λ.ω₁‖ * Real.exp (l / 100) := by
    rw [inv_le_iff_one_le_mul₀ hw] at hω
    rwa [mul_comm] at hω
  unfold expInProof_62
  rw [show (p : ℝ) * (a + 1) * (Real.exp (-l ^ 2) / (p * (T + 1) * Real.exp (l / 100))) =
      Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) / Real.exp (l / 100) by
    field_simp]
  rw [div_le_iff₀ hE]
  have hq : ((a : ℝ) + 1) / (T + 1) ≤ 1 := by rw [div_le_one hT]; exact haTImpl
  calc Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) ≤ Real.exp (-l ^ 2) * 1 := by gcongr
    _ ≤ Real.exp (-l ^ 2) * (‖Λ.ω₁‖ * Real.exp (l / 100)) := by gcongr
    _ = Real.exp (-l ^ 2) * ‖Λ.ω₁‖ * Real.exp (l / 100) := by ring

end CorollariesCondition_160

open CorollariesCondition_160 in
theorem hGNormPosIff : CorollariesCondition_160 := by
  intro hGInProof_3 hGInProof_17 argumentInProof_6 argumentInProof_31 hquotInProof_2 p _ Λ N T l S S' G G' c hp3 hodd hl hred hω hplImpl hT hPowEqPolynomial hN hG hG' hc hcb hRangeBoundEqOnePoint a ha k hk
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (valueNeZero_180 Λ)
  obtain ⟨hrn, hrlImpl, hCastGtIdentity⟩ := hquotInProof_2 p N T l ‖Λ.ω₁‖ hp3 hl hw hω hplImpl hT hPowEqPolynomial hN
  have hl1Impl : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hY : (1 : ℝ) ≤ l ^ 7 := one_le_pow₀ hl1Impl
  have coefficientNormInProof : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ hl1Impl) hT
    exact_mod_cast this
  have hMulEqBy_11 : 1 / (8 * l) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hr4 : Real.exp (-l ^ 2) ≤ 1 / 4 := hrlImpl.trans hMulEqBy_11
  have hr2Impl : Real.exp (-l ^ 2) ≤ 1 / 2 := hr4.trans (by norm_num)
  have hn₁ : 1 ≤ corollariesInProof_69 l T := by unfold corollariesInProof_69; omega
  have hbounds := hGInProof_17 p Λ l (l ^ 7) (N * 2 ^ T * Real.exp l) S S' G G' c (by positivity) hG hG' hc hcb
  obtain ⟨hA1, hA2, logHeightInProof_8⟩ := hbounds
  have fIdentity := hGInProof_3 (polynomialMvPolynomial_29 G G' c) (l ^ 7) (modelInProof_9 p N T l ‖Λ.ω₁‖)
    (Real.exp (-(3 * l ^ 2 * T))) (Real.exp (-l ^ 2)) (corollariesInProof_69 l T) (2 * T)
    (oddInProof_2 l T) hY (by omega) (Real.exp_pos _) hr2Impl hA1 hA2
    (fun t s ht hs => ⟨(logHeightInProof_8 t s ht hs).1, by
      refine (logHeightInProof_8 t s ht hs).2.trans ?_
      unfold modelInProof_9; linarith⟩)
    (fun i hi j hj => by simpa using hRangeBoundEqOnePoint i hi j hj)
  have hσ : (0 : ℝ) < (8 * l) ^ (-(12 * l * l ^ 7)) := Real.rpow_pos_of_pos (by linarith) _
  have hR : 0 < expInProof_62 p T l := by unfold expInProof_62; positivity
  have matrixInProof_954 := argumentInProof_31 p Λ c S S' (polynomialMvPolynomial_29 G G' c) a k (corollariesInProof_69 l T) (Real.exp (-l ^ 2))
    (expInProof_62 p T l) (expInProof_76 p N T l ‖Λ.ω₁‖) ((8 * l) ^ (-(12 * l * l ^ 7)))
    hodd hred hn₁ hR hσ hrn hr4 (expBound_217 Λ p T a l (by omega) ha hω)
    (fun t ht => ⟨hG.2.1 t (ht.trans hrlImpl), hG'.2.1 t (ht.trans hrlImpl)⟩)
    (fun t s ht hs => by simpa [expInProof_76] using fIdentity t s ht hs)
    (fun t s ht htsImpl => argumentInProof_6 p Λ l (l ^ 7) S S' G G' c t s hodd hred (by positivity) hG hG' ht htsImpl)
  exact matrixInProof_954.trans_lt (hCastGtIdentity k hk)

end Corollaries.EllipticTranscendence.PeriodPairIndepTheory
