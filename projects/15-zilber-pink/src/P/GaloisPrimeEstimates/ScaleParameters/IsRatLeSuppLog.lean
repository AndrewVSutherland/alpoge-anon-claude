module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.GaloisPrimeEstimates.ScaleParameters.Mono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData)

theorem isRatLeSuppLog_2 {σ : Type} (s : Finset σ) {N : ℕ} (hs : s.card ≤ N) (p : σ → w.A.M.F)
    (hp0 : ∀ i ∈ s, (p i).firstMoment = 0) {R δ S E : ℝ} (B e : σ → ℝ) (hp : ∀ i ∈ s, w.IsHomogeneousSubalgebraCondition (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) (hE : E = ∑ i ∈ s, e i + 4 * N * δ) :
    ∃ v : w.A.M.F, IsRat w.d v (2 * S) (∑ i ∈ s, B i + N * 2000 * S * Real.log (2 * S / δ)) ∧
      dist v (boxSum s p) ≤ E ∧ ∀ ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A,
        w.d.suppLog ν v ≤ ∑ i ∈ s, (B i - boundedDegreeMembership ν (p i)) + N * 2000 * S * Real.log (2 * S / δ) + E * suppLog_2 ν := by
  classical
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hE0 : 0 ≤ E - ∑ i ∈ s, e i := by rw [hE]; simp only [add_sub_cancel_left]; positivity
  rcases s.eq_empty_or_nonempty with rfl | hNeInProof
  · have hK : 0 ≤ (N : ℝ) * 2000 * S * Real.log (2 * S / δ) := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · simp [h0]
      · have hN : (1 : ℝ) ≤ N := by exact_mod_cast hpos
        have frameInProof_2 : R + 2 ≤ S := by rw [hS]; nlinarith
        have hl : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
        positivity
    simp only [Finset.sum_empty] at hE0 ⊢
    refine ⟨0, (IsRat.aevalIff w.bGt).mono (by linarith) (by linarith), ?_, fun ν => ?_⟩
    · simp [boxSum]
      linarith
    · rw [suppLogEqZero]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ E) (valueNonneg_25 ν)
      linarith
  · have hN1 : 1 ≤ N := le_trans (Finset.card_pos.mpr hNeInProof) hs
    have hLogBound : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have frameInProof_2 : R + 2 ≤ S := by rw [hS]; nlinarith
    have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
    have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
    have key : ∀ i ∈ s, ∃ q : w.A.M.F, w.A.IsFiniteStepGenerated q ∧ StepLogCondition q δ (R + 2) ∧ w.d.D q ≤ B i ∧
        dist q (p i) ≤ e i + 2 * δ ∧ |q.firstMoment| ≤ 2 * δ := fun i hi => heightLeDist_2 w (hp i hi) hδ hδ1
    choose! q hq using key
    have hFilterIdentity_2 := foldrLeSuppLog w hδ hδ1 hR hS (s.toList.map q) (by simpa using hs) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_toList] at hi
      exact ⟨(hq i hi).1, (hq i hi).2.1⟩)
    have hsum : ∀ f : w.A.M.F → ℝ, ((s.toList.map q).map f).sum = ∑ i ∈ s, f (q i) := fun f => by
      rw [List.map_map]
      exact Finset.sum_map_toList s _
    have hlen : (s.toList.map q).length = s.card := by simp
    have hne' : s.toList.map q ≠ [] := by simpa using hNeInProof.ne_empty
    have hy : (s.toList.map q).foldr (· ⊞₂ ·) 0 = boxSum s q := rfl
    rw [hy, hlen] at hFilterIdentity_2
    obtain ⟨hfin, realInProof_63, hToList_3⟩ := hFilterIdentity_2
    have spanUniv_33 : |(boxSum s q).firstMoment| ≤ 2 * N * δ := by
      rw [spanEqZero_2]
      calc |∑ i ∈ s, (q i).firstMoment| ≤ ∑ i ∈ s, |(q i).firstMoment| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ s, 2 * δ := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.2
        _ = s.card * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * N * δ := by nlinarith
    have hDLtQ : dist (boxSum s q) (boxSum s p) ≤ ∑ i ∈ s, e i + 2 * s.card * δ := by
      calc dist (boxSum s q) (boxSum s p) ≤ ∑ i ∈ s, dist (q i) (p i) := distBound_7 s q p
        _ ≤ ∑ i ∈ s, (e i + 2 * δ) := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.1
        _ = ∑ i ∈ s, e i + 2 * s.card * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
    have hToList_2 : ∀ ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A, ∀ i ∈ s,
        w.d.suppLog ν (q i) ≤ B i - boundedDegreeMembership ν (p i) + (e i + 2 * δ) * suppLog_2 ν := by
      intro ν i hi
      have h1 := (abs_le.mp (distUnfold ν (q i) (p i))).1
      have h2 := mul_le_mul_of_nonneg_right (hq i hi).2.2.2.1 (valueNonneg_25 ν)
      have h3 := (hq i hi).2.2.1
      rw [suppLogEqHeight]
      linarith
    refine ⟨(boxSum s q).shiftByNegFirstMoment, ⟨?_, valueEqZero_302 _, ?_, ?_⟩, ?_, fun ν => ?_⟩
    · rw [L2Filtration.shiftByNegFirstMoment]
      exact hfin.natAbsInProof _
    · have hm := realInProof_63 hne'
      have hr : StepCondition (boxSum s q) S := StepCondition.mono ⟨hm.2.1, hm.2.2⟩ (by nlinarith)
      have h := hr.natAbsInProof (-(boxSum s q).firstMoment)
      rw [abs_neg] at h
      rw [L2Filtration.shiftByNegFirstMoment]
      exact StepCondition.mono h (by nlinarith)
    · rw [heightIdentity_6]
      have h := hToList_3 (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv w.A)
      rw [hsum] at h
      simp only [ArakelovDegree.trivIdentity] at h
      have h2 : ∑ i ∈ s, w.d.D (q i) ≤ ∑ i ∈ s, B i := Finset.sum_le_sum fun i hi => (hq i hi).2.2.1
      have h4 : (s.card : ℝ) * (2000 * S * Real.log (2 * S / δ)) ≤ N * (2000 * S * Real.log (2 * S / δ)) :=
        mul_le_mul_of_nonneg_right hcard hK
      linarith
    · calc dist (boxSum s q).shiftByNegFirstMoment (boxSum s p) ≤ dist (boxSum s q).shiftByNegFirstMoment (boxSum s q) + dist (boxSum s q) (boxSum s p) :=
            dist_triangle _ _ _
        _ ≤ E := by
          rw [distIdentity_34, hE]
          nlinarith
    · rw [suppLogIdentity_2]
      have h := hToList_3 ν
      rw [hsum] at h
      have h2 : ∑ i ∈ s, w.d.suppLog ν (q i) ≤
          ∑ i ∈ s, (B i - boundedDegreeMembership ν (p i) + (e i + 2 * δ) * suppLog_2 ν) :=
        Finset.sum_le_sum fun i hi => hToList_2 ν i hi
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h2
      have htsImpl := valueNonneg_25 ν
      have h3 : (∑ i ∈ s, (e i + 2 * δ)) * suppLog_2 ν ≤ E * suppLog_2 ν := by
        refine mul_le_mul_of_nonneg_right ?_ htsImpl
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hE]
        nlinarith
      have h4 : (s.card : ℝ) * (2000 * S * Real.log (2 * S / δ)) ≤ N * (2000 * S * Real.log (2 * S / δ)) :=
        mul_le_mul_of_nonneg_right hcard hK
      linarith

theorem isRatLeSuppLog {w₁ p : w.A.M.F} {R₁ B₁ R B e δ S E : ℝ} (h₁ : IsRat w.d w₁ R₁ B₁) (hp0 : p.firstMoment = 0)
    (hp : w.IsHomogeneousSubalgebraCondition p R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR₁ : 1 ≤ R₁) (hR : 1 ≤ R) (hS : S = R₁ + R + 4)
    (hE : E = e + 8 * δ) :
    ∃ v : w.A.M.F, IsRat w.d v (2 * S) (B₁ + B + 2000 * S * Real.log (2 * S / δ)) ∧ dist v (w₁ ⊞₂ p) ≤ E ∧
      ∀ ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A,
        w.d.suppLog ν v ≤ w.d.suppLog ν w₁ + B - boundedDegreeMembership ν p + 2000 * S * Real.log (2 * S / δ) + E * suppLog_2 ν := by
  have hw₁ : w.IsHomogeneousSubalgebraCondition w₁ R₁ (w.d.D w₁) 0 := ⟨w₁, ⟨h₁.fin, h₁.mean, h₁.range, le_rfl⟩, by simp⟩
  obtain ⟨a, ha, ham, hPowBound_85, sumBound, hSumBound_10⟩ := heightLeDist_2 w hw₁ hδ hδ1
  obtain ⟨b, hb, hbmImpl, algebraMapInProof_157, hbdImpl, hToList_4⟩ := heightLeDist_2 w hp hδ hδ1
  have hIsRatBound : R₁ + 2 ≤ S := by linarith
  have hSb : R + 2 ≤ S := by linarith
  have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have prodMulDistribHprod : ∀ ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A, w.d.suppLog ν (a ⊞₂ b) ≤
      w.d.suppLog ν a + w.d.suppLog ν b + 2000 * S * Real.log (2 * S / δ) := fun ν =>
    w.d.logBound_30 ν w.bGt.box hδ (by linarith) ha hb (StepLogCondition.mono' ham hIsRatBound) (StepLogCondition.mono' hbmImpl hSb)
  have spanUniv_33 : |(a ⊞₂ b).firstMoment| ≤ 4 * δ := by
    rw [L2Filtration.addIdentity]
    calc |a.firstMoment + b.firstMoment| ≤ |a.firstMoment| + |b.firstMoment| := abs_add_le _ _
      _ ≤ 4 * δ := by linarith
  have hPowBound_73 : w.d.D w₁ ≤ B₁ := h₁.ht
  refine ⟨(a ⊞₂ b).shiftByNegFirstMoment, ⟨?_, valueEqZero_302 _, ?_, ?_⟩, ?_, fun ν => ?_⟩
  · rw [L2Filtration.shiftByNegFirstMoment]
    exact (ha.box hb).natAbsInProof _
  · have hm := StepLogCondition.box hδ ham hbmImpl
    have hr : StepCondition (a ⊞₂ b) S := StepCondition.mono ⟨hm.2.1, hm.2.2⟩ (by linarith)
    have h := hr.natAbsInProof (-(a ⊞₂ b).firstMoment)
    rw [abs_neg] at h
    rw [L2Filtration.shiftByNegFirstMoment]
    exact StepCondition.mono h (by linarith)
  · rw [heightIdentity_6]
    have h := prodMulDistribHprod (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv w.A)
    simp only [ArakelovDegree.trivIdentity] at h
    linarith
  · calc dist (a ⊞₂ b).shiftByNegFirstMoment (w₁ ⊞₂ p) ≤ dist (a ⊞₂ b).shiftByNegFirstMoment (a ⊞₂ b) + dist (a ⊞₂ b) (w₁ ⊞₂ p) :=
          dist_triangle _ _ _
      _ ≤ 4 * δ + (dist a w₁ + dist b p) := by
          rw [distIdentity_34]
          exact add_le_add spanUniv_33 (distBound a b w₁ p)
      _ ≤ E := by rw [hE]; linarith
  · rw [suppLogIdentity_2]
    have h := prodMulDistribHprod ν
    have htsImpl := valueNonneg_25 ν
    have ha1Impl := (abs_le.mp (distUnfold ν a w₁)).1
    have hb1 := (abs_le.mp (distUnfold ν b p)).1
    have ha2Impl := mul_le_mul_of_nonneg_right sumBound htsImpl
    have hb2 := mul_le_mul_of_nonneg_right hbdImpl htsImpl
    have hE2Impl : (0 + 2 * δ + (e + 2 * δ)) * suppLog_2 ν ≤ E * suppLog_2 ν :=
      mul_le_mul_of_nonneg_right (by rw [hE]; linarith) htsImpl
    simp only [suppLogEqHeight] at h ⊢
    linarith

end ZeroFreeHalfPlane
