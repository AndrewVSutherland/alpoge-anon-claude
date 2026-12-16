import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.CircleAverageFunSumCircleAverageTheory

open Arithmetic.Hyperbolic

variable {N n : ℕ}

theorem logCons (fderivInProof_19 : DepLamAllDepData) {y : Space N} (hy : y ≠ 0) {V : Fin n → Space N}
    (hV : 0 < cardEqT (Fin.cons y V : Fin (n + 1) → Space N)) :
    (n : ℝ) - ∑ j, measurableEqCons y (V j) ≤
      -Real.log (cardEqT (Fin.cons y V : Fin (n + 1) → Space N)) + (n + 1) * Real.log (detIdentity y) := by
  set S := ∑ j, measurableEqCons y (V j) with hSdef
  set g := cardEqT (Fin.cons y V : Fin (n + 1) → Space N) with hg
  have hG := (fderivInProof_19 N n).2 y hy
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ((hG.2 (V j)).2.1)
  have hle : g ≤ detIdentity y ^ (n + 1) * (S / n) ^ n := hG.1 V
  have hprodImpl : 0 < detIdentity y ^ (n + 1) * (S / n) ^ n := lt_of_lt_of_le hV hle
  have ha : detIdentity y ^ (n + 1) ≠ 0 := fun h => by rw [h, zero_mul] at hprodImpl; exact lt_irrefl _ hprodImpl
  have hb : (S / n) ^ n ≠ 0 := fun h => by rw [h, mul_zero] at hprodImpl; exact lt_irrefl _ hprodImpl
  have differentiableOnEqExp : Real.log g ≤ (n + 1) * Real.log (detIdentity y) + n * Real.log (S / n) := by
    have := Real.log_le_log hV hle
    rw [Real.log_mul ha hb, Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hkeyImpl : (n : ℝ) * Real.log (S / n) ≤ S - n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [hSdef]
    · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
      have hSn : S / n ≠ 0 := fun h => hb (by rw [h]; exact zero_pow hpos.ne')
      have hSPos : 0 < S / n := lt_of_le_of_ne (div_nonneg hS0 hn.le) (Ne.symm hSn)
      have := Real.log_le_sub_one_of_pos hSPos
      calc (n : ℝ) * Real.log (S / n) ≤ n * (S / n - 1) := mul_le_mul_of_nonneg_left this hn.le
        _ = S - n := by field_simp
  linarith

private lemma distBoundIdentity {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : Space k) :
    distBound_4 H (c • V) = ‖c‖ ^ 2 * distBound_4 H V := by
  unfold distBound_4
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma spaceGtDistBound {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × Space k => distBound_4 (Matrix.of p.1) p.2 := by
  unfold distBound_4
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

theorem circleAverageLeN (formHeightImpl : SpaceContinuousOnCondition) (C : ConeSpaceToConeEqnData N n) {δ : ℝ} {φ : Space N → ℝ}
    (hφ : ContDiffOnCondition φ) {X : ℂ → Space N} {b : ℂ → Fin n → Space N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.natDegreeIdentity δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.natDegreeIdentity δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, hHc, hH⟩ := (formHeightImpl N n C δ φ hφ).1
  have hSphereMembership_2 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.natDegreeIdentity δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have hXc : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have hHLeAdd : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := hHc.comp hXc fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (spaceGtDistBound (k := N)).comp_continuousOn (hHLeAdd.prodMk hV)
    refine (hQ.mono hSphereMembership_2).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (hSphereMembership_2 hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.natDegreeIdentity δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have hz1Impl : ‖z‖ = 1 := by simpa using hz
    have hValueEqZero_22 := hXC z (hSphereMembership_2 hz)
    calc ∑ j, C.natDegreeIdentity δ φ (X z) (z • b z j) = ∑ j, C.natDegreeIdentity δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) hValueEqZero_22).2, (hH (X z) hValueEqZero_22).2, distBoundIdentity, hz1Impl, one_pow, one_mul]
      _ ≤ n := hs z hz

end Arithmetic.Hyperbolic.CircleAverageFunSumCircleAverageTheory
