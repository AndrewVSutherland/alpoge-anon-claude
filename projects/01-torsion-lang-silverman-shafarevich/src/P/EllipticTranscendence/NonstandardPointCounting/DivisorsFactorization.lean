import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg
import P.EllipticTranscendence.NonstandardPointCounting.TowerConstants
import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase
import P.EllipticTranscendence.NonstandardPointCounting.Slice
import P.EllipticTranscendence.NonstandardPointCounting.EmbZeta

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.GL.EqEdivOfMulEqRightHnmTheory

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.GL

def Bc (ε : ℝ) : ℝ := 1 / (ε * Real.log 2) + 1

theorem oneBound_467 (ε : ℝ) (hε : 0 < ε) : 1 ≤ Bc ε := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr (mul_pos hε hL)
  unfold Bc
  linarith

theorem addLePow_252 (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ Bc ε * ((p : ℝ) ^ ε) ^ k := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPowIdentity_32 : 0 < ε * Real.log 2 := mul_pos hε hL
  have h2 : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  have h3 : 1 + ε * Real.log 2 ≤ (2 : ℝ) ^ ε := by
    have e : Real.log 2 * ε = ε * Real.log 2 := mul_comm _ _
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), e]
    linarith [Real.add_one_le_exp (ε * Real.log 2)]
  have h4 : (1 + ε * Real.log 2) ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
    pow_le_pow_left₀ (by linarith) (h3.trans h2) k
  have h5 : 1 + (k : ℝ) * (ε * Real.log 2) ≤ (1 + ε * Real.log 2) ^ k :=
    one_add_mul_le_pow (by linarith) k
  have h6Impl : (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) = k := by
    field_simp
  have hB : 0 ≤ Bc ε := (zero_le_one.trans (oneBound_467 ε hε))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h7 : 0 ≤ (k : ℝ) * (ε * Real.log 2) := mul_nonneg hk hPowIdentity_32.le
  have h8Impl : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr hPowIdentity_32
  calc ((k : ℝ) + 1) ≤ Bc ε * (1 + (k : ℝ) * (ε * Real.log 2)) := by
        have e : Bc ε * (1 + (k : ℝ) * (ε * Real.log 2)) =
            1 / (ε * Real.log 2) + (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) + 1 +
              (k : ℝ) * (ε * Real.log 2) := by
          unfold Bc; ring
        rw [e, h6Impl]
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans h4) hB

theorem addLePow_183 (ε : ℝ) (hε : 0 < ε) (M : ℕ) (hM : ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε)
    (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ (if p < M then Bc ε else 1) * ((p : ℝ) ^ ε) ^ k := by
  split_ifs with h
  · exact addLePow_252 ε hε p hp k
  · rw [one_mul]
    have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (hM p (not_lt.mp h)) k)

theorem powBoundInProof_426 (ε : ℝ) (hε : 0 < ε) :
    ∀ p : ℕ, ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p → 2 ≤ (p : ℝ) ^ ε := by
  intro p hp
  have h1 : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hp)
  have h2 : ((2 : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 hε.le
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
  exact h2

theorem powBoundInlInr : UnlikelyIntersections.GL.PeriodPairLatticeCondition_8 := by
  intro ε hε
  refine ⟨Bc ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊, fun N hN => ?_⟩
  have hM := powBoundInProof_426 ε hε
  have inlInr : N ≠ 0 := by omega
  have hprodImpl : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N := by
    have h := Nat.prod_factorization_pow_eq_self inlInr
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    exact h
  have hLogBound : (N : ℝ) ^ ε = ∏ p ∈ N.primeFactors, (((p : ℝ) ^ ε) ^ (N.factorization p)) := by
    have e : (N : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) := by
      exact_mod_cast hprodImpl.symm
    rw [e, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), ← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [Nat.card_divisors inlInr, hLogBound]
  push_cast
  calc ∏ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ N.primeFactors,
          ((if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then Bc ε else 1) * ((p : ℝ) ^ ε) ^ (N.factorization p)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity)
          (fun p hp => addLePow_183 ε hε _ hM p (Nat.prime_of_mem_primeFactors hp).two_le _)
    _ = (∏ p ∈ N.primeFactors, (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then Bc ε else 1)) *
          ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := Finset.prod_mul_distrib
    _ ≤ Bc ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊ * ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ => by positivity)
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        apply pow_le_pow_right₀ (oneBound_467 ε hε)
        calc (N.primeFactors.filter (fun p => p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊)).card
            ≤ (Finset.range ⌈(2 : ℝ) ^ (1 / ε)⌉₊).card := by
              apply Finset.card_le_card
              intro p hp
              rw [Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2
          _ = ⌈(2 : ℝ) ^ (1 / ε)⌉₊ := Finset.card_range _

open Classical in
def sequenceOfBlowups_3 (D : CardSubMembershipCondition) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 D.n 0) (Ti : Finset (Fin D.n)) : SequenceOfBlowups_2 D.n 0 :=
  fun m => (S m).filter (fun x => ∀ i ∈ powerSeries D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

open Classical in
theorem addGt_6 : UnlikelyIntersections.GL.CardMvPolynomialCondition_5 := by
  intro hP D T N S g hTT divisorsInProof_4 containsSpecialLinearLog
  obtain ⟨Ti, S', hsub, hbig, hF⟩ := hP (X D.n 0) T hTT.1 S (Finset (Fin D.n))
    (fun Ti => sequenceOfBlowups_3 D T S Ti) containsSpecialLinearLog
    (Filter.Eventually.of_forall fun m x hx =>
      ⟨(powerSeries D).filter (fun i => 3 * T m ^ 2 < (x.1 i).im),
        Finset.mem_filter.mpr ⟨hx, fun i hi =>
          ⟨fun h => Finset.mem_filter.mpr ⟨hi, h⟩, fun h => (Finset.mem_filter.mp h).2⟩⟩⟩)
  refine ⟨S', Ti ∩ powerSeries D, hsub, hbig, Finset.inter_subset_right,
    Filter.Eventually.of_forall fun m x hx i hi => ?_⟩
  have h0 : x ∈ sequenceOfBlowups_3 D T S Ti m := hF m hx
  have h := (Finset.mem_filter.mp h0).2 i hi
  rw [h, Finset.mem_inter]
  exact ⟨fun h' => ⟨h', hi⟩, fun h' => h'.1⟩

theorem toRIdentity_24 {n : ℕ} (g : MatrixCarrier_2 n) (i : Fin n) (r s : Fin 2) :
    toR g i r s = ((g i r s : ℤ) : ℝ) := rfl

theorem toREqDet {n : ℕ} (g : MatrixCarrier_2 n) (i : Fin n) : (toR g i).det = (((g i).det : ℤ) : ℝ) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, toRIdentity_24, toRIdentity_24, toRIdentity_24, toRIdentity_24]
  push_cast
  ring

theorem powEqMul_68 {a b c d : ℝ} {z z' : ℂ}
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) :
    z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) = (a * d - b * c) * z'.im := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im] at h1 h2
  linear_combination (c * z'.im) * h1 - (c * z'.re + d) * h2

theorem sqNormNormSqApplyLe {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : 4 / 5 ≤ z.im := by
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hn : 1 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr : z.re * z.re ≤ 1 / 4 := by
    have h0 := abs_nonneg z.re
    have e2 : |z.re| * |z.re| = z.re * z.re := abs_mul_abs_self z.re
    nlinarith
  nlinarith

theorem valuationBound_19 {a b c d T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) (hd : |d| ≤ T) :
    a * d - b * c ≤ 2 * T ^ 2 := by
  have hT : 0 ≤ T := (abs_nonneg a).trans ha
  have h1 : a * d ≤ T * T :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) hT)
  have h2 : -(b * c) ≤ T * T :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul hb hc (abs_nonneg _) hT)
  nlinarith

theorem powIdentity_725 (k : ℤ) : (k : ℝ) = 0 ∨ 1 ≤ (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with h | h
  · left
    simp [h]
  · right
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs h
    have h2 : (1 : ℤ) ≤ k ^ 2 := by nlinarith [sq_abs k, abs_nonneg k]
    exact_mod_cast h2

theorem cEqZero_27 {a b c d T : ℝ} {z z' : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (hz1Impl : |z.re| ≤ 1 / 2)
    (hz2 : 1 ≤ ‖z‖) (hz3 : 0 < z.im) (hz' : 3 * T ^ 2 < z'.im)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : c = 0 := by
  rcases hci with h0 | h1
  · exact h0
  exfalso
  have hk := powEqMul_68 h
  have hy := sqNormNormSqApplyLe hz1Impl hz2 hz3
  have hΔ := valuationBound_19 ha hb hc hd
  have hT2Impl : 1 ≤ T ^ 2 := by nlinarith
  have hValuationDistinct : 0 < z'.im := by linarith
  have hvImpl : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
  have h3 : z.im * z'.im ^ 2 ≤ 2 * T ^ 2 * z'.im := by
    have h4 : z.im * z'.im ^ 2 ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
    rw [hk] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right hΔ hValuationDistinct.le)
  have h4 : z.im * z'.im ≤ 2 * T ^ 2 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hy hValuationDistinct.le]

theorem powBoundInProof_1569 {a b c d T : ℝ} {z : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hc1 : 1 ≤ c ^ 2) (hz3 : 0 < z.im)
    (h : (a : ℂ) * z + (b : ℂ) = z * ((c : ℂ) * z + (d : ℂ))) : z.im ≤ 3 * T ^ 2 := by
  have hk := powEqMul_68 h
  have hΔ := valuationBound_19 ha hb hc hd
  rw [mul_comm (a * d - b * c)] at hk
  have h1 : (c * z.re + d) ^ 2 + (c * z.im) ^ 2 = a * d - b * c := mul_left_cancel₀ hz3.ne' hk
  have h2 : z.im ^ 2 ≤ (c * z.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z.im]
  have h3 : z.im ^ 2 ≤ 2 * T ^ 2 := by nlinarith [sq_nonneg (c * z.re + d)]
  have hT2Impl : 1 ≤ T ^ 2 := by nlinarith
  nlinarith

theorem normLePow_41 {a b c d T : ℝ} {z z' : ℂ} (hT : 3 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (hdi : d = 0 ∨ 1 ≤ d ^ 2)
    (hdetImpl : 0 < a * d - b * c) (hz1Impl : |z.re| ≤ 1 / 2) (hz3 : 0 < z.im) (hLe_140 : 4 / 5 ≤ z'.im)
    (hz' : z'.im ≤ 3 * T ^ 2)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : ‖z‖ ≤ T ^ 6 := by
  have hk := powEqMul_68 h
  have hΔ := valuationBound_19 ha hb hc hd
  have hT2Impl : 1 ≤ T ^ 2 := by nlinarith
  have hy : z.im ≤ 6 * T ^ 4 := by
    rcases hci with h0 | h1
    · subst h0
      have hd1Impl : 1 ≤ d ^ 2 := by
        rcases hdi with h' | h'
        · subst h'
          simp at hdetImpl
        · exact h'
      have e : z.im * d ^ 2 = (a * d - b * 0) * z'.im := by rw [← hk]; ring
      have ha' : z.im ≤ z.im * d ^ 2 := by nlinarith
      have hb' : (a * d - b * 0) * z'.im ≤ 2 * T ^ 2 * z'.im :=
        mul_le_mul_of_nonneg_right hΔ (by linarith)
      have hc' : 2 * T ^ 2 * z'.im ≤ 2 * T ^ 2 * (3 * T ^ 2) :=
        mul_le_mul_of_nonneg_left hz' (by positivity)
      nlinarith
    · have hValuationDistinct : 0 < z'.im := by linarith
      have hvImpl : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
      have h3 : z.im * z'.im ^ 2 ≤    2 * T ^ 2 * z'.im := by
        have h4 : z.im * z'.im ^ 2    ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
          mul_le_mul_of_nonneg_left   (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
        rw [hk] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right hΔ hValuationDistinct.le)
      have h4 : z.im * z'.im ≤ 2 *    T ^ 2 := by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith
      have h5 : z.im * (4 / 5) ≤ z.im * z'.im := mul_le_mul_of_nonneg_left hLe_140 hz3.le
      nlinarith
  have hcoordEach_2 : 1 ≤ T ^ 4 := by nlinarith
  have h6Impl : 9 * T ^ 4 ≤ T ^ 6 := by
    have e : T ^ 6 = T ^ 2 * T ^ 4 := by ring
    rw [e]
    have hPowLeT_3 : 9 ≤ T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hPowLeT_3 (by positivity : (0 : ℝ) ≤ T ^ 4)]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 1 / 2 + 6 * T ^ 4 := by rw [abs_of_pos hz3]; linarith
    _ ≤ T ^ 6 := by linarith

theorem filterUpwardsEventuallyGeAtTop_2 : UnlikelyIntersections.GL.PeriodPairIsAlgebraicCondition := by
  intro D T N S g Ti hTT squarefreeCondition_2 hTi hdiscInProof_2
  filter_upwards [squarefreeCondition_2, hdiscInProof_2, hTT.1.eventually_ge_atTop 3] with m hR hO h3 x hx i
  obtain ⟨⟨hb, hdetImpl, hZImpl⟩, -⟩ := hR x hx
  have coefficientNormInProof : (1 : ℝ) ≤ T m := by linarith
  obtain ⟨hreImpl, hnm, himImpl, hdpImpl, heq, -⟩ := hZImpl.2 i
  obtain ⟨hByIdentity_7, hnm', hOneBound_46, -, heq', hMultisetIdentity⟩ := hZImpl.2 (D.a i)
  have logHeightBound : ∀ j r s, |toR (g m x) j r s| ≤ T m := by
    intro j r s
    rw [toRIdentity_24]
    exact hb j r s
  have ci : ∀ j r s, toR (g m x) j r s = 0 ∨ 1 ≤ (toR (g m x) j r s) ^ 2 :=
    fun j r s => powIdentity_725 _
  rw [Matrix.det_fin_two] at hdpImpl
  constructor
  · intro hj
    have hj0 := hTi hj
    have hbig : 3 * T m ^ 2 < (x.1 (D.a i)).im := (hO x hx (D.a i) hj0).mpr hj
    have hc0 : toR (g m x) i 1 0 = 0 :=
      cEqZero_27 coefficientNormInProof (logHeightBound i 0 0) (logHeightBound i 0 1) (logHeightBound i 1 0) (logHeightBound i 1 1) (ci i 1 0) hreImpl hnm himImpl hbig heq
    have hCoeffEqPosOfNeZero : g m x i 1 0 = 0 := by
      rw [toRIdentity_24] at hc0
      exact_mod_cast hc0
    refine ⟨hCoeffEqPosOfNeZero, ?_⟩
    have hd := hdetImpl i
    rw [Matrix.det_fin_two, hCoeffEqPosOfNeZero, mul_zero, sub_zero] at hd
    exact hd
  · intro hj
    have hle : (x.1 (D.a i)).im ≤ 3 * T m ^ 2 := by
      by_cases hj0 : D.a i ∈ powerSeries D
      · exact not_lt.mp (fun h => hj ((hO x hx (D.a i) hj0).mp h))
      · have hCm : D.a i ∈ D.subgroupEquiv_3 := by
          by_contra hn
          exact hj0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.haaImpl i, hn⟩)
        obtain ⟨haaImpl, hc⟩ := hMultisetIdentity hCm
        rw [haaImpl] at heq'
        have hc1 : 1 ≤ (toR (g m x) (D.a i) 1 0) ^ 2 := (ci _ 1 0).resolve_left hc
        exact powBoundInProof_1569 coefficientNormInProof (logHeightBound _ 0 0) (logHeightBound _ 0 1) (logHeightBound _ 1 0) (logHeightBound _ 1 1) hc1 hOneBound_46 heq'
    exact normLePow_41 h3 (logHeightBound i 0 0) (logHeightBound i 0 1) (logHeightBound i 1 0) (logHeightBound i 1 1) (ci i 1 0) (ci i 1 1)
      hdpImpl hreImpl himImpl (sqNormNormSqApplyLe hByIdentity_7 hnm' hOneBound_46) hle heq

def divisorsImage (N : ℕ) : Finset ℤ :=
  N.divisors.image (fun d : ℕ => (d : ℤ)) ∪ N.divisors.image (fun d : ℕ => -(d : ℤ))

theorem divisorsImageLeDivisors (N : ℕ) : (divisorsImage N).card ≤ 2 * N.divisors.card := by
  unfold divisorsImage
  calc _ ≤ (N.divisors.image (fun d : ℕ => (d : ℤ))).card +
        (N.divisors.image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
    _ ≤ N.divisors.card + N.divisors.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * N.divisors.card := by ring

theorem aMemDivisorsImage {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : a ∈ divisorsImage N := by
  have hd : a.natAbs ∈ N.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hN⟩
    have h1 : a ∣ (N : ℤ) := ⟨b, h.symm⟩
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    simpa using h2
  unfold divisorsImage
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases Int.natAbs_eq a with e | e
  · exact Or.inl ⟨a.natAbs, hd, e.symm⟩
  · exact Or.inr ⟨a.natAbs, hd, e.symm⟩

def divisorsImageImage (N : ℕ) : Finset (ℤ × ℤ) := (divisorsImage N).image (fun a => (a, (N : ℤ) / a))

theorem cardLeDivisors (N : ℕ) : (divisorsImageImage N).card ≤ 2 * N.divisors.card :=
  Finset.card_image_le.trans (divisorsImageLeDivisors N)

theorem zeroMulMemImageMem {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : (a, b) ∈ divisorsImageImage N := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact hN (by exact_mod_cast h.symm)
  refine Finset.mem_image.mpr ⟨a, aMemDivisorsImage hN h, ?_⟩
  rw [Int.eq_ediv_of_mul_eq_right ha h]

theorem sumEqNcard {n : ℕ} (matrixInProof_24 η ε C' : ℝ) (hT : 2 ≤ matrixInProof_24) (isNilpotentInProof_21 : ε * n ≤ η / 8) (hε : 0 ≤ ε)
    (hC' : 1 ≤ C') (h8Impl : (2 * C') ^ n ≤ matrixInProof_24 ^ (η / 8)) (ValuationSubringRelativeInequality : Fin n → ℕ)
    (hNle : ∀ i, (ValuationSubringRelativeInequality i : ℝ) ≤ 2 * matrixInProof_24 ^ 2)
    (hτ : ∀ i, ((ValuationSubringRelativeInequality i).divisors.card : ℝ) ≤ C' * (ValuationSubringRelativeInequality i : ℝ) ^ ε) (I : Finset (Fin n)) :
    ((Fintype.piFinset (fun i => if i ∈ I then divisorsImageImage (ValuationSubringRelativeInequality i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ)
      ≤ matrixInProof_24 ^ (η / 2) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have hT0Impl : (0 : ℝ) ≤ matrixInProof_24 := by linarith
  have hTe : 1 ≤ matrixInProof_24 ^ (3 * ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hfac : ∀ i, (((if i ∈ I then divisorsImageImage (ValuationSubringRelativeInequality i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ 2 * C' * matrixInProof_24 ^ (3 * ε) := by
    intro i
    split_ifs with hi
    · have h1 : (ValuationSubringRelativeInequality i : ℝ) ≤ matrixInProof_24 ^ 3 := by
        nlinarith [hNle i, sq_nonneg matrixInProof_24, mul_nonneg (sq_nonneg matrixInProof_24) (sub_nonneg.2 hT)]
      have h2 : (ValuationSubringRelativeInequality i : ℝ) ^ ε ≤ (matrixInProof_24 ^ 3) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hε
      have h3 : (matrixInProof_24 ^ 3 : ℝ) ^ ε = matrixInProof_24 ^ (3 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]
        norm_num
      have h4 : C' * (ValuationSubringRelativeInequality i : ℝ) ^ ε ≤ C' * matrixInProof_24 ^ (3 * ε) :=
        mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by linarith)
      have h5 : ((divisorsImageImage (ValuationSubringRelativeInequality i)).card : ℝ) ≤ 2 * ((ValuationSubringRelativeInequality i).divisors.card : ℝ) := by
        exact_mod_cast cardLeDivisors (ValuationSubringRelativeInequality i)
      linarith [hτ i]
    · rw [Finset.card_singleton, Nat.cast_one]
      nlinarith
  calc ∏ i, (((if i ∈ I then divisorsImageImage (ValuationSubringRelativeInequality i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ ∏ _i : Fin n, (2 * C' * matrixInProof_24 ^ (3 * ε)) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hfac i)
    _ = (2 * C' * matrixInProof_24 ^ (3 * ε)) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 * C') ^ n * matrixInProof_24 ^ (3 * ε * n) := by rw [mul_pow, ← Real.rpow_mul_natCast hT0Impl]
    _ ≤ matrixInProof_24 ^ (η / 8) * matrixInProof_24 ^ (3 * η / 8) := by
        apply mul_le_mul h8Impl (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          (Real.rpow_nonneg hT0Impl _) (Real.rpow_nonneg hT0Impl _)
    _ = matrixInProof_24 ^ (η / 2) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        ring

open Classical in
theorem hcardInProof_4 : UnlikelyIntersections.GL.SequenceOfBlowupsSubmoduleCondition_4 := by
  intro divisorsInProof_2 hPc wInProof_3 D T N S g I hTT squarefreeCondition_2 containsSpecialLinearLog hI
  obtain ⟨η, hη, hcard⟩ := containsSpecialLinearLog
  have hε : 0 < η / (8 * ((D.n : ℝ) + 1)) := by positivity
  obtain ⟨C, hC⟩ := wInProof_3 _ hε
  have isNilpotentInProof_21 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / 8 := by
    have e : η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) = η / 8 := by
      rw [← div_div, div_mul_cancel₀ _ (by positivity : ((D.n : ℝ) + 1) ≠ 0)]
    have h1 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  have hcomapImpl : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  let φ : ℕ → X D.n 0 → Fin D.n → ℤ × ℤ :=
    fun m x i => if i ∈ I then (g m x i 0 0, g m x i 1 1) else (0, 0)
  let evalEqFderiv : ℕ → Finset (Finset (X D.n 0)) :=
    fun m => ((S m).image (φ m)).image (fun v => (S m).filter (fun x => φ m x = v))
  have hcov : ∀ᶠ m in filterInProof_5, ((evalEqFderiv m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ evalEqFderiv m, x ∈ B := by
    have hT2Impl := hTT.1.eventually_ge_atTop 2
    have hTendstoRpowAtTopIdentity := ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < η / 8)).comp hTT.1).eventually_ge_atTop
      ((2 * max C 1) ^ D.n)
    filter_upwards [squarefreeCondition_2, hI, hT2Impl, hTendstoRpowAtTopIdentity] with m hR hIm h2 hAlgebraMapEqMapPow_2
    refine ⟨?_, fun x hx => ⟨(S m).filter (fun y => φ m y = φ m x),
      Finset.mem_image.mpr ⟨φ m x, Finset.mem_image_of_mem _ hx, rfl⟩,
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
    by_cases hNeInProof : (S m).Nonempty
    · obtain ⟨x0, hx0⟩ := hNeInProof
      obtain ⟨⟨hb0Impl, hdet0, hZ0⟩, -⟩ := hR x0 hx0
      have hNpos : ∀ i, N m i ≠ 0 := by
        intro i h0
        have hp := (hZ0.2 i).2.2.2.1
        rw [toREqDet, hdet0 i, h0] at hp
        simp at hp
      have hNle : ∀ i, (N m i : ℝ) ≤ 2 * T m ^ 2 := by
        intro i
        have e : (N m i : ℝ) = (g m x0 i 0 0 : ℝ) * (g m x0 i 1 1 : ℝ) -
            (g m x0 i 0 1 : ℝ) * (g m x0 i 1 0 : ℝ) := by
          have hd := hdet0 i
          rw [Matrix.det_fin_two] at hd
          exact_mod_cast hd.symm
        rw [e]
        exact valuationBound_19 (hb0Impl i 0 0) (hb0Impl i 0 1) (hb0Impl i 1 0) (hb0Impl i 1 1)
      have hτ : ∀ i, ((N m i).divisors.card : ℝ) ≤ max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) := by
        intro i
        have h1 := hC (N m i) (Nat.one_le_iff_ne_zero.mpr (hNpos i))
        have h3 : C * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) ≤
            max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith
      have hsub : (S m).image (φ m) ⊆
          Fintype.piFinset (fun i => if i ∈ I then divisorsImageImage (N m i) else {((0 : ℤ), (0 : ℤ))}) := by
        intro v hvImpl
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hvImpl
        rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i ∈ I
        · simp only [φ, if_pos hi]
          exact zeroMulMemImageMem (hNpos i) (hIm x hx i hi).2
        · simp only [φ, if_neg hi]
          exact Finset.mem_singleton_self _
      have hcnt := sumEqNcard (T m) η _ (max C 1) h2 isNilpotentInProof_21 hε.le hcomapImpl hAlgebraMapEqMapPow_2 (N m) hNle hτ I
      have hc1 : (evalEqFderiv m).card ≤ ((S m).image (φ m)).card := Finset.card_image_le
      have hc2Impl := Finset.card_le_card hsub
      have hc3 : ((evalEqFderiv m).card : ℝ) ≤
          ((Fintype.piFinset (fun i => if i ∈ I then divisorsImageImage (N m i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ) := by
        exact_mod_cast hc1.trans hc2Impl
      exact hc3.trans hcnt
    · have hS0 : S m = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNeInProof
      have hcvImpl : evalEqFderiv m = ∅ := by simp [evalEqFderiv, hS0]
      rw [hcvImpl, Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg (by linarith) _
  obtain ⟨S', hsub, hbig, logHeightLeFinrank⟩ := hPc (X D.n 0) T hTT.1 S η hη hcard evalEqFderiv hcov
  let morGt : ℕ → Fin D.n → ℤ × ℤ := fun m =>
    if h : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) then h.choose else fun _ => (0, 0)
  refine ⟨S', fun m i => (morGt m i).1, fun m i => (morGt m i).2, hsub, hbig, ?_⟩
  filter_upwards [logHeightLeFinrank] with m hm x hx i hi
  obtain ⟨B, hB, hSB⟩ := hm
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hB
  have hex : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) := ⟨v, hSB⟩
  have hvv : morGt m = hex.choose := by
    simp only [morGt]
    rw [dif_pos hex]
  have hx' := (Finset.mem_filter.mp (hex.choose_spec hx)).2
  rw [← hvv] at hx'
  have hxi := congrFun hx' i
  simp only [φ, if_pos hi] at hxi
  show g m x i 0 0 = (morGt m i).1 ∧ g m x i 1 1 = (morGt m i).2
  rw [← hxi]
  exact ⟨rfl, rfl⟩

end

end UnlikelyIntersections.GL.EqEdivOfMulEqRightHnmTheory
