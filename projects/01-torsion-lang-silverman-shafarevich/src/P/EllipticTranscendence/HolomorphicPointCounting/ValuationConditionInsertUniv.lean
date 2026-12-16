import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.DifferentiableOnBallCondition
import P.EllipticTranscendence.HolomorphicPointCounting.CardSigmaCardFin
import P.EllipticTranscendence.HolomorphicPointCounting.Roots

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A.MemBallMaxSynthPendingDepthTheory

open Polynomial Metric JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthSubsingletonTheory

noncomputable section

section

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)] {N δ : ℕ}

def rootsInProof_2 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι)
    (l : Fin (K + 1)) : ℝ :=
  ∑ α, ∑ i, ‖iteratedDerivEqIteratedFDeriv_2 K g (w a α) l i‖

def submoduleBinaryPolynomial (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι) (α : J a)
    (l : Fin (K + 1)) : ℂ[X] :=
  rootsInProof_4 (fun i => iteratedDerivEqIteratedFDeriv_2 K g (w a α) l i)

def insertUniv (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) : Finset ℂ := by
  classical
  exact insert 0 (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
    (submoduleBinaryPolynomial K g w x.1 x.2.1 x.2.2).roots.toFinset)

def rootsInProof (K : ℕ) : Fin (K + 1) → ℤ := fun l => ((l : ℕ) : ℤ)

def valuationConditionInsertUniv (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (L Y : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ u.im ≤ Y ∧ L * ‖eeImpl u‖ ≤ 1 ∧
    (∀ a, ValuationCondition (rootsInProof_2 K g w a) (rootsInProof K) L (-2 * Real.pi * u.im)) ∧ ∀ z ∈ insertUniv K g w, 1 ≤ ‖u - z‖}

theorem valuationConditionFinsupp {K : ℕ} (b : Fin (K + 1) → ℝ) (L : ℝ) (u : ℂ) (k : Fin (K + 1))
    (h : ∀ l, l ≠ k → L * b l * Real.exp ((rootsInProof K l : ℝ) * (-2 * Real.pi * u.im)) ≤
      b k * Real.exp ((rootsInProof K k : ℝ) * (-2 * Real.pi * u.im))) :
    ∀ l, l ≠ k → L * b l * ‖eeImpl u‖ ^ (l : ℕ) ≤ b k * ‖eeImpl u‖ ^ (k : ℕ) := by
  intro l hl
  rw [normEqExp, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  simpa [rootsInProof] using h l hl

theorem sumIdentity_823 {K : ℕ} (g : Fin N → ℂ → ℂ) (v : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    liftIdentity_5 K g v u = ∑ l : Fin (K + 1), eeImpl u ^ (l : ℕ) * ∑ i, iteratedDerivEqIteratedFDeriv_2 K g v l i * u ^ (i : ℕ) := by
  unfold liftIdentity_5 iteratedDerivEqIteratedFDeriv_3
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulEqPow_40]
  ring

theorem insertUnivCard (hMap_10 : BallDifferentiableOnCondition) {K : ℕ} (g : Fin N → ℂ → ℂ) (c : ∀ a, ℂ → J a → ℂ)
    (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η L TorsionValuationSubringCondition Y : ℝ) (m : ℕ)
    (hr0 : 0 < r) (hValueNonneg_21 : 0 ≤ η) (frameInProof_5 : 4 ≤ L) (evalEvalInProof_14 : 0 ≤ TorsionValuationSubringCondition) (hY : 1 ≤ Y)
    (hJImpl : ∀ a, Fintype.card (J a) ≤ m)
    (rootsInProof_5 : (TorsionValuationSubringCondition + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L)
    (hT : ∀ a α, ∀ u, ‖eeImpl u‖ ≤ 1 / 4 → ‖ballInProof_5 g (w a α) u - liftIdentity_5 K g (w a α) u‖ ≤
      TorsionValuationSubringCondition * ‖iteratedDerivEqIteratedFDeriv_2 K g (w a α)‖ * ‖eeImpl u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ)
    (hNeInProof : ∀ a, ∃ α, iteratedDerivEqIteratedFDeriv_2 K g (w a α) ≠ 0)
    (hc : ∀ a α, ∀ u ∈ HsInProof, c a u α = ballInProof_5 g (w a α) u) :
    MvPolynomialSubmoduleSubgroupData c r η (valuationConditionInsertUniv K g w L Y) ((insertUniv K g w).card * (Real.log (Y + 1) / Real.log 2 + 2) *
      (K + 1) ^ Fintype.card ι * (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2) := by
  classical
  have algebraMapInProof_146 : 0 < 1 / (2 * (δ : ℝ) + 2) := by positivity
  have finiteIndexInProof_38 : (0 : ℂ) ∈ insertUniv K g w := by unfold insertUniv; exact Finset.mem_insert_self _ _
  have hRootsEqBy_2 : ∀ a α l, ∀ z ∈ (submoduleBinaryPolynomial K g w a α l).roots, z ∈ insertUniv K g w := by
    intro a α l z hz
    unfold insertUniv
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨⟨a, (α, l)⟩, Finset.mem_univ _, Multiset.mem_toFinset.2 hz⟩)
  have hminImpl : ∀ u : ℂ, ∃ z ∈ insertUniv K g w, ∀ z' ∈ insertUniv K g w, ‖u - z‖ ≤ ‖u - z'‖ := fun u =>
    (insertUniv K g w).exists_min_image (fun z => ‖u - z‖) ⟨0, finiteIndexInProof_38⟩
  choose idealEqTop hzmImpl hzm' using hminImpl
  let kf : ℂ → ι → Fin (K + 1) := fun u a =>
    if h : ValuationCondition (rootsInProof_2 K g w a) (rootsInProof K) L (-2 * Real.pi * u.im) then h.choose else 0
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨integerInProof_34, hLogHeightEqSumNonneg, hSMembershipLog⟩ := sMembership_7 (Real.log 2) 0 (Real.log (Y + 1)) hLogIdentity_3
  have hb0Impl : ∀ a l, 0 ≤ rootsInProof_2 K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hNormEqBy_13 : ∀ u ∈ valuationConditionInsertUniv K g w L Y, ‖u‖ ≤ Y + 1 := by
    rintro u ⟨⟨h1, h2, h3⟩, h4, -⟩
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    linarith
  have differentiableOnBall_4 : ∀ u ∈ valuationConditionInsertUniv K g w L Y, 1 ≤ ‖u - idealEqTop u‖ ∧ ‖u - idealEqTop u‖ ≤ Y + 1 := fun u hu =>
    ⟨hu.2.2.2.2 _ (hzmImpl u), (hzm' u 0 finiteIndexInProof_38).trans (by simpa using hNormEqBy_13 u hu)⟩
  have hq : ∀ u ∈ valuationConditionInsertUniv K g w L Y, 0 < ‖eeImpl u‖ ∧ ‖eeImpl u‖ ≤ 1 / 4 := by
    intro u hu
    have h3 := hu.2.2.1
    have hp : 0 < ‖eeImpl u‖ := by rw [normEqExp]; exact Real.exp_pos _
    refine ⟨hp, ?_⟩
    nlinarith
  have hkf : ∀ u ∈ valuationConditionInsertUniv K g w L Y, ∀ a, ∀ l, l ≠ kf u a →
      L * rootsInProof_2 K g w a l * ‖eeImpl u‖ ^ (l : ℕ) ≤ rootsInProof_2 K g w a (kf u a) * ‖eeImpl u‖ ^ (kf u a : ℕ) := by
    intro u hu a
    have h := hu.2.2.2.1 a
    have : kf u a = h.choose := by simp only [kf, dif_pos h]
    rw [this]
    exact valuationConditionFinsupp _ L u _ h.choose_spec
  have hNormEqLtOfLeOfLt_2 : ∀ u ∈ valuationConditionInsertUniv K g w L Y, ∀ a, 0 < rootsInProof_2 K g w a (kf u a) := by
    intro u hu a
    obtain ⟨α0, hα0⟩ := hNeInProof a
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hα0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
    have hbl : 0 < rootsInProof_2 K g w a l := by
      refine lt_of_lt_of_le (norm_pos_iff.2 hi) ?_
      exact (Finset.single_le_sum (f := fun i => ‖iteratedDerivEqIteratedFDeriv_2 K g (w a α0) l i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun α => ∑ i, ‖iteratedDerivEqIteratedFDeriv_2 K g (w a α) l i‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α0))
    by_cases hlk : l = kf u a
    · rw [← hlk]; exact hbl
    · have h1 := hkf u hu a l hlk
      have hqp := (hq u hu).1
      have h2 : 0 < L * rootsInProof_2 K g w a l * ‖eeImpl u‖ ^ (l : ℕ) := by positivity
      have h3 : 0 < rootsInProof_2 K g w a (kf u a) * ‖eeImpl u‖ ^ (kf u a : ℕ) := lt_of_lt_of_le h2 h1
      exact pos_of_mul_pos_left h3 (by positivity)

  have hFn : ∀ a (k : Fin (K + 1)) (u0 : ℂ), (∀ z ∈ insertUniv K g w, 1 ≤ ‖u0 - z‖) →
      rootsInProof_2 K g w a k ≤ (Fintype.card (J a) : ℝ) * (((δ : ℝ) + 1) *
        (2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (submoduleBinaryPolynomial K g w a α k).eval u0)‖)) := by
    intro a k u0 hfarImpl
    have htermImpl : ∀ α i, ‖iteratedDerivEqIteratedFDeriv_2 K g (w a α) k i‖ ≤
        2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (submoduleBinaryPolynomial K g w a α k).eval u0)‖ := by
      intro α i
      have hc' : (submoduleBinaryPolynomial K g w a α k).coeff i = iteratedDerivEqIteratedFDeriv_2 K g (w a α) k i := coeffIdentity_149 _ i
      rw [← hc']
      refine (coeffLeNatDegree_6 _ u0 (fun z hz => hfarImpl z (hRootsEqBy_2 a α k z hz)) _).trans ?_
      have hd : (submoduleBinaryPolynomial K g w a α k).natDegree ≤ δ := natDegreeBound_12 _
      have hu1 : (1 : ℝ) ≤ 1 + ‖u0‖ := by linarith [norm_nonneg u0]
      have e1 : (2 : ℝ) ^ (submoduleBinaryPolynomial K g w a α k).natDegree ≤ 2 ^ δ := pow_le_pow_right₀ (by norm_num) hd
      have e2 : (1 + ‖u0‖) ^ (submoduleBinaryPolynomial K g w a α k).natDegree ≤ (1 + ‖u0‖) ^ δ := pow_le_pow_right₀ hu1 hd
      have e3Impl : ‖(submoduleBinaryPolynomial K g w a α k).eval u0‖ ≤ ‖(fun α => (submoduleBinaryPolynomial K g w a α k).eval u0)‖ :=
        norm_le_pi_norm (fun α => (submoduleBinaryPolynomial K g w a α k).eval u0) α
      have : (0 : ℝ) ≤ (1 + ‖u0‖) ^ (submoduleBinaryPolynomial K g w a α k).natDegree := by positivity
      calc _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ (submoduleBinaryPolynomial K g w a α k).natDegree * ‖(submoduleBinaryPolynomial K g w a α k).eval u0‖ := by
            gcongr
        _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(submoduleBinaryPolynomial K g w a α k).eval u0‖ := by gcongr
        _ ≤ _ := by gcongr
    unfold rootsInProof_2
    refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => htermImpl α i).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine cardSigmaCardFin c r η _ (fun u => (idealEqTop u, ⌊Real.log ‖u - idealEqTop u‖ / Real.log 2⌋, kf u))
    (insertUniv K g w ×ˢ integerInProof_34 ×ˢ Finset.univ) _ _ ?_ ?_ (by positivity) ?_
  · intro u hu
    obtain ⟨hd1Impl, hd2Impl⟩ := differentiableOnBall_4 u hu
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨hzmImpl u, hSMembershipLog _ (Real.log_nonneg hd1Impl) (Real.log_le_log (by linarith) hd2Impl)⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    have h1 : max (Real.log (Y + 1) - 0) 0 = Real.log (Y + 1) := by
      rw [sub_zero]
      exact max_eq_left (Real.log_nonneg (by linarith))
    rw [h1] at hLogHeightEqSumNonneg
    push_cast
    have : (0 : ℝ) ≤ (insertUniv K g w).card := by positivity
    have : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ Fintype.card ι := by positivity
    calc ((insertUniv K g w).card : ℝ) * ((integerInProof_34.card : ℝ) * ((K : ℝ) + 1) ^ Fintype.card ι)
        ≤ (insertUniv K g w).card * ((Real.log (Y + 1) / Real.log 2 + 2) * ((K : ℝ) + 1) ^ Fintype.card ι) := by
          gcongr
      _ = _ := by ring
  · rintro ⟨ζ, n, submatrixEqMul⟩ -
    set h := Real.exp (n * Real.log 2) with hh
    have hSLeUniv : ∀ u ∈ {u | u ∈ valuationConditionInsertUniv K g w L Y ∧
        (idealEqTop u, ⌊Real.log ‖u - idealEqTop u‖ / Real.log 2⌋, kf u) = (ζ, n, submatrixEqMul)},
        u ∈ valuationConditionInsertUniv K g w L Y ∧ idealEqTop u = ζ ∧ kf u = submatrixEqMul ∧ h ≤ ‖u - ζ‖ ∧ ‖u - ζ‖ < 2 * h := by
      rintro u ⟨hu, hf⟩
      simp only [Prod.mk.injEq] at hf
      obtain ⟨hz, hn, hk⟩ := hf
      refine ⟨hu, hz, hk, ?_⟩
      have hd1Impl := (differentiableOnBall_4 u hu).1
      have hdpImpl : 0 < ‖u - idealEqTop u‖ := by linarith
      have hfl := Int.floor_le (Real.log ‖u - idealEqTop u‖ / Real.log 2)
      have hlt := Int.lt_floor_add_one (Real.log ‖u - idealEqTop u‖ / Real.log 2)
      rw [hn] at hfl hlt
      rw [le_div_iff₀ hLogIdentity_3] at hfl
      rw [div_lt_iff₀ hLogIdentity_3] at hlt
      rw [← hz]
      constructor
      · rw [hh, ← Real.exp_log hdpImpl]
        exact Real.exp_le_exp.2 hfl
      · rw [hh, ← Real.exp_log hdpImpl]
        have : Real.exp ((n + 1) * Real.log 2) = 2 * Real.exp (n * Real.log 2) := by
          rw [add_mul, one_mul, Real.exp_add, Real.exp_log two_pos]
          ring
        rw [← this]
        exact Real.exp_lt_exp.2 hlt
    have hfarImpl : ∀ u ∈ {u | u ∈ valuationConditionInsertUniv K g w L Y ∧
        (idealEqTop u, ⌊Real.log ‖u - idealEqTop u‖ / Real.log 2⌋, kf u) = (ζ, n, submatrixEqMul)},
        ∀ a α, ∀ z ∈ (submoduleBinaryPolynomial K g w a α (submatrixEqMul a)).roots, h ≤ ‖u - z‖ := by
      intro u hu a α z hz
      obtain ⟨-, hz', -, hh1Impl, -⟩ := hSLeUniv u hu
      rw [← hz'] at hh1Impl
      exact hh1Impl.trans (hzm' u z (hRootsEqBy_2 a α _ z hz))
    apply hMap_10 ι J c (fun a z α => (submoduleBinaryPolynomial K g w a α (submatrixEqMul a)).eval z) _ ζ h (1 / (2 * (δ : ℝ) + 2)) r η
      (Real.exp_pos _) algebraMapInProof_146 hr0 hValueNonneg_21
    · intro u hu
      rw [mem_ball, dist_eq_norm]
      exact (hSLeUniv u hu).2.2.2.2
    · intro u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := hSLeUniv u0 hu0
      have hlowImpl := hFn a (submatrixEqMul a) u0 hH.2.2.2.2
      refine ⟨differentiableOn_pi.2 fun α => (Polynomial.differentiable _).differentiableOn, ?_, ?_⟩
      · intro h0
        have hbpImpl := hNormEqLtOfLeOfLt_2 u0 hH a
        rw [hk] at hbpImpl
        have h0Impl : (fun α => (submoduleBinaryPolynomial K g w a α (submatrixEqMul a)).eval u0) = 0 := h0
        rw [h0Impl, norm_zero] at hlowImpl
        simp at hlowImpl
        linarith
      · intro z hz
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
        refine (evalBoundInProof_12 (submoduleBinaryPolynomial K g w a α (submatrixEqMul a)) (natDegreeBound_12 _) u0 z h
          (fun ρ' hLamBound_4 => hfarImpl u0 hu0 a α ρ' hLamBound_4) hz).trans ?_
        exact mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (fun α => (submoduleBinaryPolynomial K g w a α (submatrixEqMul a)).eval u0) α) (by norm_num)
    · intro u hu u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := hSLeUniv u hu
      obtain ⟨hH0, -, -, -⟩ := hSLeUniv u0 hu0
      have hlowImpl := hFn a (submatrixEqMul a) u0 hH0.2.2.2.2
      obtain ⟨hqp, hq4⟩ := hq u hH
      refine ⟨(eeImpl u ^ (submatrixEqMul a : ℕ))⁻¹, ?_⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hc a α u (rInclusion hH.1), submoduleBinaryPolynomial, evalEqSum_10]
      have hgood := hkf u hH a
      rw [hk] at hgood
      have hest := evalMemMul (iteratedDerivEqIteratedFDeriv_2 K g (w a α)) (rootsInProof_2 K g w a) (submatrixEqMul a) L TorsionValuationSubringCondition (eeImpl u) u (ballInProof_5 g (w a α) u)
        (fun l => Finset.single_le_sum (f := fun α => ∑ i, ‖iteratedDerivEqIteratedFDeriv_2 K g (w a α) l i‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α))
        (by linarith) evalEvalInProof_14 (norm_pos_iff.1 hqp) (by linarith) hH.2.2.1 hgood
        (by rw [← sumIdentity_823]; exact hT a α u hq4)
      refine hest.trans ?_
      set X := ‖(fun α => (submoduleBinaryPolynomial K g w a α (submatrixEqMul a)).eval u0)‖ with hX
      have hClosedBallMembership : 0 ≤ X := norm_nonneg _
      have hOneIdentity_12 : ∀ v ∈ valuationConditionInsertUniv K g w L Y, (1 + ‖v‖) ^ δ ≤ (Y + 2) ^ δ := fun v hvImpl =>
        pow_le_pow_left₀ (by positivity) (by linarith [hNormEqBy_13 v hvImpl]) δ
      have hL0Impl : 0 < L := by linarith
      rw [div_le_iff₀ hL0Impl]
      have topInProof_63 := hb0Impl a (submatrixEqMul a)
      have hLowIdentity_3 : rootsInProof_2 K g w a (submatrixEqMul a) ≤ (m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X)) := by
        refine hlowImpl.trans ?_
        have : (Fintype.card (J a) : ℝ) ≤ m := by exact_mod_cast hJImpl a
        have := hOneIdentity_12 u0 hH0
        gcongr
      have hpowImpl : (Y + 2) ^ (2 * δ) = (Y + 2) ^ δ * (Y + 2) ^ δ := by rw [two_mul, pow_add]
      rw [hpowImpl] at rootsInProof_5
      have hK0 : (0 : ℝ) ≤ TorsionValuationSubringCondition + K := by positivity
      calc (1 + ‖u‖) ^ δ * rootsInProof_2 K g w a (submatrixEqMul a) * (TorsionValuationSubringCondition + K)
          ≤ (Y + 2) ^ δ * ((m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X))) * (TorsionValuationSubringCondition + K) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hOneIdentity_12 u hH) hLowIdentity_3 topInProof_63 (by positivity)) hK0
        _ = ((TorsionValuationSubringCondition + K) * m * (δ + 1) * 2 ^ δ * ((Y + 2) ^ δ * (Y + 2) ^ δ)) * X := by ring
        _ ≤ (η * L) * X := mul_le_mul_of_nonneg_right rootsInProof_5 hClosedBallMembership
        _ = η * X * L := by ring

end

end

end JInvariantUnlikelyIntersections.A.MemBallMaxSynthPendingDepthTheory
