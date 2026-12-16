module
public import P.SerreUniformityBounds.ThetaSeriesBounds.CorollariesCondition2
public import P.SerreUniformityBounds.ThetaSeriesBounds.BaseChangeGoal

@[expose] public section

namespace Corollaries

open AbcStatement GoalMapBaseChangeTheory IsDedekindDomain NumberField Real Module
open scoped Classical

private theorem valueNeCoeff {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ)
    (hp : 13 ≤ p) (x y : F) (L : Type) [Field L] [NumberField L] [Algebra F L] (r : Fin 2 → L)
    (hr : ∀ i, r i ≠ 0) (hx : algebraMap F L x = r 0 + r 1) (hy : algebraMap F L y = r 0 * r 1)
    (hloc : ∀ (P : HeightOneSpectrum (𝓞 L)) (i : Fin 2),
        (0 ≤ vAdd P (algebraMap F L (jInv W)) → vAdd P (r i) ≤ 12 * (p - 1) * vAdd P (6 : L)) ∧
        (vAdd P (algebraMap F L (jInv W)) < 0 →
          vAdd P (r i) ≤ (p - 1) * vAdd P (algebraMap F L (jInv W)) ∨
          p * vAdd P (r i) = -(p - 1) * vAdd P (algebraMap F L (jInv W))))
    (h1 : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv W) → w.valuation F (p : F) = 1 →
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1))
    (h2 : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv W) → w.valuation F (p : F) < 1 →
      -((p : ℤ) ^ 2 - 1) * vAdd w (jInv W) ≤ 12 * vAdd w (p : F) ∨
        ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1))
    (w : HeightOneSpectrum (𝓞 F)) :
    vAdd w y + ((p : ℤ) - 2) * max 0 (-vAdd w (jInv W)) ≤
      24 * p * vAdd w ((6 : ℕ) : F) + vAdd w (p : F) := by
  obtain ⟨P, e, he, hMvPolynomialEqZero_2⟩ := valuationIdentity_36 (L := L) w
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact mul_ne_zero (hr 0) (hr 1) hy.symm
  have hpz : (13 : ℤ) ≤ p := by exact_mod_cast hp
  have hValueEqZero_24 : (0 : ℤ) < e := by exact_mod_cast he
  have h6Impl : 0 ≤ vAdd w ((6 : ℕ) : F) := vAddNonneg w 6
  have hpo : 0 ≤ vAdd w (p : F) := vAddNonneg w p
  set O := vAdd w (jInv W) with hO
  set a := vAdd P (r 0) with ha
  set b := vAdd P (r 1) with hb
  have hab : (e : ℤ) * vAdd w y = a + b := by
    rw [← (hMvPolynomialEqZero_2 y).2, hy, vAddIdentity_2 P (hr 0) (hr 1)]
  have hValuationEqBy_3 : vAdd P (algebraMap F L (jInv W)) = e * O := (hMvPolynomialEqZero_2 _).2
  have hVAddIdentity_9 : vAdd P (6 : L) = e * vAdd w ((6 : ℕ) : F) := by
    rw [← (hMvPolynomialEqZero_2 _).2, map_natCast]
    norm_num
  rcases le_or_gt 0 O with hSqrtEqMulNonneg_3 | hSqrtEqMulNonneg_3
  · have hj0 : 0 ≤ vAdd P (algebraMap F L (jInv W)) := by rw [hValuationEqBy_3]; positivity
    have ha' := (hloc P 0).1 hj0
    have hb' := (hloc P 1).1 hj0
    rw [hVAddIdentity_9, ← ha] at ha'
    rw [hVAddIdentity_9, ← hb] at hb'
    have hm : max 0 (-O) = 0 := max_eq_left (by linarith)
    rw [hm, mul_zero, add_zero]
    have key : (e : ℤ) * vAdd w y ≤ e * (24 * (p - 1) * vAdd w ((6 : ℕ) : F)) := by
      rw [hab]; nlinarith
    have := le_of_mul_le_mul_left key hValueEqZero_24
    nlinarith
  · have hVAddEqBy_4 : vAdd P (algebraMap F L (jInv W)) < 0 := by
      rw [hValuationEqBy_3]; exact mul_neg_of_pos_of_neg hValueEqZero_24 hSqrtEqMulNonneg_3
    have ha' := (hloc P 0).2 hVAddEqBy_4
    have hb' := (hloc P 1).2 hVAddEqBy_4
    rw [hValuationEqBy_3, ← ha] at ha'
    rw [hValuationEqBy_3, ← hb] at hb'
    set E := (e : ℤ) * O with hE
    have hm : max 0 (-O) = -O := max_eq_right (by linarith)
    rw [hm]
    have hOMembership_5 : (e : ℤ) * O < 0 := mul_neg_of_pos_of_neg hValueEqZero_24 hSqrtEqMulNonneg_3
    have finsuppSingle_53 : (p * a = -(p - 1) * (e * O) ∧ p * b = -(p - 1) * (e * O)) →
        w.valuation F x < 1 ∧ w.valuation F y < 1 := by
      rintro ⟨h0, h1Impl⟩
      have hpa : 0 < a := by nlinarith
      have hpb : 0 < b := by nlinarith
      have v0 := (vAddIffValuation_5 P (hr 0)).1 hpa
      have v1 := (vAddIffValuation_5 P (hr 1)).1 hpb
      refine ⟨?_, ?_⟩
      · have hxv : P.valuation L (algebraMap F L x) < 1 := by
          rw [hx]; exact Valuation.map_add_lt _ v0 v1
        rw [(hMvPolynomialEqZero_2 x).1] at hxv
        exact (pow_lt_one_iff he.ne').mp hxv
      · have : 0 < vAdd w y := by
          have : 0 < (e : ℤ) * vAdd w y := by rw [hab]; linarith
          exact pos_of_mul_pos_right this hValueEqZero_24.le
        exact (vAddIffValuation_5 w hy0).1 this
    have hOneBound_32 : 1 < w.valuation F (jInv W) := (vAddIffValuation_4 w _).1 hSqrtEqMulNonneg_3
    have canon : ¬ (p * a = -(p - 1) * (e * O) ∧ p * b = -(p - 1) * (e * O)) →
        vAdd w y + (p - 2) * -O ≤ 24 * p * vAdd w ((6 : ℕ) : F) + vAdd w (p : F) := by
      intro hnot
      have key : (p : ℤ) * (e * vAdd w y) ≤ p * ((p - 2) * (e * O)) := by
        rw [hab]
        have hp0 : (0 : ℤ) ≤ p := by linarith
        rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
        · have s : a + b ≤ (p - 2) * E := by nlinarith
          exact mul_le_mul_of_nonneg_left s hp0
        · nlinarith [mul_le_mul_of_nonneg_left ha' hp0]
        · nlinarith [mul_le_mul_of_nonneg_left hb' hp0]
        · exact absurd ⟨ha', hb'⟩ hnot
      have k2Impl := le_of_mul_le_mul_left key (by linarith)
      have k3 : (e : ℤ) * vAdd w y ≤ e * ((p - 2) * O) := by linarith
      have := le_of_mul_le_mul_left k3 hValueEqZero_24
      nlinarith
    rcases (valuationLeOne_3 w p).lt_or_eq with hvImpl | hvImpl
    · rcases h2 w hOneBound_32 hvImpl with hordImpl | hnc
      ·
        have isNonarchimedeanFactorial : a ≤ -(e * O) := by
          rcases ha' with ha' | ha'
          · nlinarith
          · nlinarith
        have cardFactorial : b ≤ -(e * O) := by
          rcases hb' with hb' | hb'
          · nlinarith
          · nlinarith
        have k3 : (e : ℤ) * vAdd w y ≤ e * (-2 * O) := by rw [hab]; linarith
        have k4 := le_of_mul_le_mul_left k3 hValueEqZero_24
        have k5 : 12 * ((p : ℤ) * -O) ≤ 12 * vAdd w (p : F) := by nlinarith
        nlinarith
      · exact canon (fun h => hnc (finsuppSingle_53 h))
    · exact canon (fun h => h1 w hOneBound_32 hvImpl (finsuppSingle_53 h))
private theorem logBound_634 {F : Type} [Field F] (p : ℕ) (j x y : F)
    (hy : y ≠ 0)
    (φ : F →+* ℂ)
    (h3 : ∀ r : ℂ, r ^ 2 - φ x * r + φ y = 0 → -log (max 1 ‖φ j‖) - 24 * log p - 1000 ≤ log ‖r‖)
    (h4 : log (max 1 ‖φ j‖) ≤ 8 * log p ^ 20 ∨ ∃ r : ℂ, r ^ 2 - φ x * r + φ y = 0 ∧
      ((p : ℝ) - 1) * (log (max 1 ‖φ j‖) - 10) ≤ log ‖r‖ + 20 * log p) :
    ((p : ℝ) - 2) * log (max 1 ‖φ j‖) - (8 * p * log p ^ 20 + 10 * p + 48 * log p + 2000) ≤
      log ‖φ y‖ := by
  have hJImpl : 0 ≤ log (max 1 ‖φ j‖) := Real.log_nonneg (le_max_left _ _)
  have hL : 0 ≤ log (p : ℝ) := Real.log_natCast_nonneg p
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hB : 0 ≤ 8 * (p : ℝ) * log p ^ 20 := by positivity
  have hContDiffAtIdentity_3 : φ y ≠ 0 := (map_ne_zero φ).2 hy
  have split : ∀ s : ℂ, s ^ 2 - φ x * s + φ y = 0 →
      log ‖φ y‖ = log ‖s‖ + log ‖φ x - s‖ ∧ (φ x - s) ^ 2 - φ x * (φ x - s) + φ y = 0 := by
    intro s hs
    have e1 : φ y = s * (φ x - s) := by linear_combination hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_mul] at e1
      exact hContDiffAtIdentity_3 e1
    have hs1 : φ x - s ≠ 0 := by
      intro h
      rw [h, mul_zero] at e1
      exact hContDiffAtIdentity_3 e1
    refine ⟨?_, by linear_combination hs⟩
    rw [e1, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hs0) (norm_ne_zero_iff.2 hs1)]
  rcases h4 with finsuppSingle_53 | ⟨s, hs, hbig⟩
  · obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 - φ x * s + φ y = 0 := by
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1 : ℂ) (-φ x) (φ y))
      obtain ⟨s, hs⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨d, hd⟩
      exact ⟨s, by linear_combination hs⟩
    obtain ⟨e, hs'⟩ := split s hs
    have a1 := h3 s hs
    have a2 := h3 _ hs'
    have : (p : ℝ) * log (max 1 ‖φ j‖) ≤ p * (8 * log p ^ 20) :=
      mul_le_mul_of_nonneg_left finsuppSingle_53 hp0
    nlinarith
  · obtain ⟨e, hs'⟩ := split s hs
    have a2 := h3 _ hs'
    nlinarith

private theorem logIdentity_174 {t : ℝ} (ht : 0 ≤ t) : log (max 1 t) = log⁺ t := by
  rcases le_total t 1 with h | h
  · rw [max_eq_left h, Real.log_one, Real.posLog, max_eq_left (Real.log_nonpos ht h)]
  · rw [max_eq_right h, Real.posLog, max_eq_right (Real.log_nonneg h)]

private theorem nIdentity_6 {F : Type} [Field F] (v : InfinitePlace F)
    (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem heightOneSpectrumEqFinrank_4 {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : n ≠ 0) :
    ∑ᶠ w : HeightOneSpectrum (𝓞 F), (vAdd w (n : F) : ℝ) * log (Ideal.absNorm w.asIdeal) =
      finrank ℚ F * log n := by
  rw [← infinitePlaceEqHeightOneSpectrum (by exact_mod_cast hn : (n : F) ≠ 0)]
  simp_rw [nIdentity_6]
  rw [← Finset.sum_mul, infinitePlaceEqFinrank_5]

private theorem heightLeFinrank_10 {F : Type} [Field F] [NumberField F] (j y : F) (hy : y ≠ 0)
    (c' k : ℤ)
    (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (B : ℝ)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 F),
      vAdd w y + c' * max 0 (-vAdd w j) ≤ k * vAdd w (m : F) + vAdd w (n : F))
    (hinf : ∀ v : InfinitePlace F, (c' : ℝ) * log⁺ (v j) - B ≤ log (v y)) :
    (c' : ℝ) * Height.logHeight₁ j ≤ finrank ℚ F * (B + k * log m + log n) := by
  have inlInr : ∀ w : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
    fun w => Real.log_natCast_nonneg _
  have fin := (((supportGtVAdd y).union (supportGtVAdd j)).union
    ((supportGtVAdd (m : F)).union (supportGtVAdd (n : F))))
  set S := fin.toFinset with hS
  have out : ∀ (z : F) (w : HeightOneSpectrum (𝓞 F)), z = y ∨ z = j ∨ z = (m : F) ∨ z = (n : F) →
      w ∉ S → vAdd w z = 0 := by
    intro z w hz hw
    by_contra h
    apply hw
    rw [hS, Set.Finite.mem_toFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have toS : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ w ∉ S, f w = 0) → ∑ᶠ w, f w = ∑ w ∈ S, f w := by
    intro f hf
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h
    exact hw (hf w h)
  have eyImpl := infinitePlaceEqHeightOneSpectrum hy
  rw [toS _ (fun w hw => by rw [out y w (Or.inl rfl) hw]; simp)] at eyImpl
  have em := heightOneSpectrumEqFinrank_4 (F := F) hm
  rw [toS _ (fun w hw => by rw [out _ w (Or.inr (Or.inr (Or.inl rfl))) hw]; simp)] at em
  have en := heightOneSpectrumEqFinrank_4 (F := F) hn
  rw [toS _ (fun w hw => by rw [out _ w (Or.inr (Or.inr (Or.inr rfl))) hw]; simp)] at en
  have submoduleGt_4 := logHeightEqInfinitePlace j
  rw [toS _ (fun w hw => by rw [out j w (Or.inr (Or.inl rfl)) hw]; simp)] at submoduleGt_4
  have hsum : ∑ w ∈ S, ((vAdd w y + c' * max 0 (-vAdd w j) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal : ℝ) ≤
      ∑ w ∈ S, ((k * vAdd w (m : F) + vAdd w (n : F) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal : ℝ) :=
    Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hfin w) (inlInr w)
  have l1 : ∑ w ∈ S, ((vAdd w y + c' * max 0 (-vAdd w j) : ℤ) : ℝ) *
      log (Ideal.absNorm w.asIdeal : ℝ) =
      ∑ w ∈ S, (vAdd w y : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        (c' : ℝ) * ∑ w ∈ S, ((max 0 (-vAdd w j) : ℤ) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have r1 : ∑ w ∈ S, ((k * vAdd w (m : F) + vAdd w (n : F) : ℤ) : ℝ) *
      log (Ideal.absNorm w.asIdeal : ℝ) =
      (k : ℝ) * ∑ w ∈ S, (vAdd w (m : F) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        ∑ w ∈ S, (vAdd w (n : F) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have hInfinitePlaceMult : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((c' : ℝ) * log⁺ (v j) - B) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  have l2Impl : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((c' : ℝ) * log⁺ (v j) - B) =
      (c' : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v j) - B * finrank ℚ F := by
    rw [← infinitePlaceEqFinrank_5, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [l1, r1, em, en] at hsum
  rw [l2Impl] at hInfinitePlaceMult
  rw [submoduleGt_4, mul_add]
  have eq : (k : ℝ) * (finrank ℚ F * log m) + finrank ℚ F * log n + B * finrank ℚ F =
      finrank ℚ F * (B + k * log m + log n) := by ring
  linarith

private theorem logLePow_12 {P L : ℝ} (hP : 100 ≤ P) (hL : 100 ≤ L) (hLP : L ≤ P) :
    8 * P * L ^ 20 + 10 * P + 48 * L + 2000 + 24 * P * log 6 + L ≤ (P - 2) * L ^ 21 := by
  have ht : 100 ≤ L ^ 20 := le_trans hL (le_self_pow₀ (by linarith) (by norm_num))
  have hLogLePow_17 : log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have f1 : P * log 6 ≤ P * 5 := mul_le_mul_of_nonneg_left hLogLePow_17 (by linarith)
  have f2 : P * 100 ≤ P * L ^ 20 := mul_le_mul_of_nonneg_left ht (by linarith)
  have f3Impl : (P - 2) * 100 * L ^ 20 ≤ (P - 2) * L * L ^ 20 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by linarith)) (by positivity)
  have f4 : 0 ≤ L ^ 20 * (90 * P - 200) := mul_nonneg (by positivity) (by linarith)
  have e21 : L ^ 21 = L * L ^ 20 := by ring
  rw [e21]
  nlinarith

private def corollariesInProof_290 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem corollariesIdentity : corollariesInProof_4 = corollariesInProof_290 160 := rfl

private theorem powBoundInProof_1742 (k : ℕ) (hk : 8 ≤ k) : 2 ^ 200 ≤ corollariesInProof_290 k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

private theorem powLeLog_13 {p : ℕ} (hp : corollariesInProof_4 ≤ p) :
    2 ^ 200 ≤ p ∧ (100 : ℝ) ≤ log p := by
  have h0 : 2 ^ 200 ≤ corollariesInProof_4 :=
    corollariesIdentity ▸ powBoundInProof_1742 160 (by norm_num)
  have h1 : 2 ^ 200 ≤ p := le_trans h0 hp
  refine ⟨h1, ?_⟩
  have h2 : (2 : ℝ) ^ 200 ≤ p := by exact_mod_cast h1
  have h3 : Real.exp 100 ≤ 2 ^ 200 := by
    have e : Real.exp 100 = Real.exp 1 ^ 100 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc Real.exp 1 ^ 100 ≤ (3 : ℝ) ^ 100 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 100
      _ ≤ 2 ^ 200 := by norm_num
  calc (100 : ℝ) = log (Real.exp 100) := (Real.log_exp 100).symm
    _ ≤ log p := Real.log_le_log (Real.exp_pos 100) (h3.trans h2)

theorem leTransInProof_7 : ArithmeticCurvesCondition := by
  intro hloc F _ _ W p T x y hΔ hp hpc permInProof_11 hxy h1 h2 h3 h4
  obtain ⟨hPowEqOneLePow_24, hL⟩ := powLeLog_13 hpc
  have hPowBound_90 : 13 ≤ p := le_trans (by norm_num) hPowEqOneLePow_24
  have hP : (100 : ℝ) ≤ p := by
    have : (100 : ℕ) ≤ p := le_trans (by norm_num) hPowEqOneLePow_24
    exact_mod_cast this
  refine goalInProof W p T x y hΔ hp (by omega) permInProof_11.1 hxy hloc _ ?_
  intro L _ _ _ r hr hx hy hlr
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact mul_ne_zero (hr 0) (hr 1) hy.symm
  have key := heightLeFinrank_10 (jInv W) y hy0 ((p : ℤ) - 2) (24 * p) 6 p (by norm_num)
    hp.ne_zero (8 * p * log p ^ 20 + 10 * p + 48 * log p + 2000)
    (fun w => valueNeCoeff W p hPowBound_90 x y L r hr hx hy hlr h1 h2 w)
    (fun v => by
      have := logBound_634 p (jInv W) x y hy0 v.embedding (h3 v.embedding) (h4 v.embedding)
      rw [logIdentity_174 (norm_nonneg _), InfinitePlace.norm_embedding_eq,
        InfinitePlace.norm_embedding_eq] at this
      push_cast
      exact this)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLP : log (p : ℝ) ≤ p := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < p)
    linarith
  have num := logLePow_12 hP hL hLP
  unfold ht
  rw [div_le_iff₀ hd]
  push_cast at key
  have hc : (0 : ℝ) < p - 2 := by linarith
  have : ((p : ℝ) - 2) * Height.logHeight₁ (jInv W) ≤
      ((p : ℝ) - 2) * (log p ^ 21 * finrank ℚ F) := by
    nlinarith
  exact le_of_mul_le_mul_left this hc

end Corollaries
