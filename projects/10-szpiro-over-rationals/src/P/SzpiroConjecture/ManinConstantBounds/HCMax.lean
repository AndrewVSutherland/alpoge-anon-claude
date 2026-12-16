module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition
public import P.SzpiroConjecture.ManinConstantBounds.PowerSeriesFormalMultilinearSeries
public import P.SzpiroConjecture.ManinConstantBounds.PowBound
public import P.SzpiroConjecture.ManinConstantBounds.EvalDistinct
public import P.SzpiroConjecture.ManinConstantBounds.AddLeEval
public import P.SzpiroConjecture.ManinConstantBounds.PowerSeriesLePow
public import P.SzpiroConjecture.ManinConstantBounds.AnalyticOnNhdEqPow
public import P.SzpiroConjecture.ManinConstantBounds.NormNeCountable
public import P.SzpiroConjecture.ManinConstantBounds.PowLeLog

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

namespace CorollariesCondition_42

theorem periodicMemCountable {s : Set ℂ} (hs : s.Countable) :
    {τ : ℍ | Function.Periodic.qParam 1 τ ∈ s}.Countable := by
  have hinj : Set.InjOn (fun τ : ℍ ↦ (Function.Periodic.qParam 1 τ, ⌊τ.re⌋)) Set.univ := by
    intro τ _ τ' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h.1
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hτ : (τ : ℂ) = τ' + n := by
      refine mul_left_cancel₀ h2 ?_
      simp only [Complex.ofReal_one, div_one] at hn
      rw [hn]
      ring
    have hreImpl : τ.re = τ'.re + n := by simpa using congrArg Complex.re hτ
    have hn0Impl : n = 0 := by
      have h3 := h.2
      rw [hreImpl, Int.floor_add_intCast] at h3
      omega
    ext
    simp [hτ, hn0Impl]
  refine ((hs.prod (Set.countable_univ : (Set.univ : Set ℤ).Countable)).preimage_of_injOn
    (hinj.mono (Set.subset_univ _))).mono fun τ hτ ↦ ?_
  exact ⟨hτ, trivial⟩

theorem powerSeriesCastRingHom {β : ℕ → ℤ} {f : ℂ → ℂ}
    (h : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (β n : ℂ) * q ^ n) (f q)) :
    SummablePowerSeriesCondition_2 ((PowerSeries.mk β).map (Int.castRingHom ℂ)) f :=
  hasFPowerSeriesAtFormalMultilinear (by filter_upwards [h] with q hq; simpa using hq)

theorem powerSeriesNeZero_3 (qParamInProof_5 : InjectiveCountableCondition) (U : Fin 2 → ℂ → ℂ) (b' : Fin 2 → ℕ → ℤ)
    (extInProof : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q))
    (hU2Impl : ∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), U i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * U i (Function.Periodic.qParam 1 τ))
    (naturalInProof_47 : ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * U 0 q ^ (k : ℕ) * U 1 q ^ (D - k) = 0}.Countable)
    (w : ℍ → ℂ) (u : ℂ → ℂ) (b : ℕ → ℤ) (hu : MeromorphicOn u (Metric.ball 0 1))
    (hw : ∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ))
    (hb : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b n : ℂ) * q ^ n) (u q))
    (m D : ℕ) (γ : Fin m → SL(2, ℤ))
    (hinj : ¬ {τ : ℍ | Function.Injective fun i ↦ w (γ i • τ)}.Countable)
    (c : Fin m × Fin (D + 1) → ℤ) (hc : c ≠ 0) :
    ∑ x, c x • (PowerSeries.mk b ^ (x.1 : ℕ) * PowerSeries.mk (b' 0) ^ (x.2 : ℕ) *
      PowerSeries.mk (b' 1) ^ (D - x.2)) ≠ 0 := by
  intro hzeroImpl
  have hHasSumIdentity : ∀ i, ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q) :=
    fun i ↦ eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun q hq ↦
      extInProof i q (mem_ball_zero_iff.mp hq)
  set Φ : ℂ → ℂ := fun q ↦ ∑ x : Fin m × Fin (D + 1),
    (c x : ℂ) * (u q ^ (x.1 : ℕ) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2)) with hΦ
  have hByIdentity_654 : SummablePowerSeriesCondition_2 0 Φ := by
    have h := SummablePowerSeriesCondition_2.mprInProof Finset.univ
      (fun x ↦ c x • ((PowerSeries.mk b).map (Int.castRingHom ℂ) ^ (x.1 : ℕ) *
        (PowerSeries.mk (b' 0)).map (Int.castRingHom ℂ) ^ (x.2 : ℕ) *
          (PowerSeries.mk (b' 1)).map (Int.castRingHom ℂ) ^ (D - x.2)))
      (fun x q ↦ (c x : ℂ) * (u q ^ (x.1 : ℕ) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2)))
      fun x _ ↦
      ((((powerSeriesCastRingHom hb).pow (x.1 : ℕ)).mul
        ((powerSeriesCastRingHom (hHasSumIdentity 0)).pow (x.2 : ℕ))).mul
          ((powerSeriesCastRingHom (hHasSumIdentity 1)).pow (D - x.2))).natAbsInProof_5 (c x)
    have h0 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hzeroImpl
    simp only [map_sum, map_zsmul, map_mul, map_pow, map_zero] at h0
    rw [h0] at h
    exact h
  have hMeromorphicOnEqBy : MeromorphicOn Φ (Metric.ball 0 1) := by
    have measurableSetInProof_34 : ∀ i, MeromorphicOn (U i) (Metric.ball 0 1) := fun i ↦
      (analyticOnNhdMetric_2 1 _ _ (extInProof i)).meromorphicOn
    intro q hq
    exact MeromorphicAt.fun_sum fun x _ ↦ (MeromorphicAt.const _ q).mul
      ((((hu q hq).pow _).mul ((measurableSetInProof_34 0 q hq).pow _)).mul ((measurableSetInProof_34 1 q hq).pow _))
  have hZImpl := normNeCountable Φ hMeromorphicOnEqBy
    (hByIdentity_654.vEqZero_4.filter_mono nhdsWithin_le_nhds)
  set P : Fin m → ℍ → ℂ := fun i τ ↦ ∑ k : Fin (D + 1), (c (i, k) : ℂ) *
    U 0 (Function.Periodic.qParam 1 τ) ^ (k : ℕ) * U 1 (Function.Periodic.qParam 1 τ) ^ (D - k)
    with hP
  have hQParam_8 : ∀ i, ∀ (σ : SL(2, ℤ)) (τ : ℍ), P i (σ • τ) =
      ((σ 1 0 : ℤ) * (τ : ℂ) + (σ 1 1 : ℤ)) ^ (12 * D) * P i τ := by
    intro i σ τ
    simp only [hP, hU2Impl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) + (D - k) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.is_lt)
    have hj : ∀ j : ℂ, j ^ (12 * D) = j ^ (12 * (k : ℕ)) * j ^ (12 * (D - k)) := fun j ↦ by
      rw [← pow_add, ← mul_add, hk]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hj]
    ring
  have hsub : {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0} ⊆
      {τ : ℍ | Function.Periodic.qParam 1 τ ∈ {q : ℂ | ‖q‖ < 1 ∧ Φ q ≠ 0}} := by
    intro τ hτ
    refine ⟨Function.Periodic.norm_qParam_lt_one zero_lt_one (by simpa using τ.im_pos), ?_⟩
    have heq : ∑ i, P i τ * w τ ^ (i : ℕ) = Φ (Function.Periodic.qParam 1 τ) := by
      simp only [hP, hΦ, hw, Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    exact heq ▸ hτ
  have hDepPos_3 := qParamInProof_5 w m (12 * D) γ P hQParam_8 hinj ((periodicMemCountable hZImpl).mono hsub)
  obtain ⟨⟨i₀, k₀⟩, hx⟩ := Function.ne_iff.mp hc
  have hc' : (fun k : Fin (D + 1) ↦ (c (i₀, k) : ℂ)) ≠ 0 := fun h ↦
    hx (by simpa using congrFun h k₀)
  refine hDepPos_3 ((periodicMemCountable (naturalInProof_47 D _ hc')).mono fun τ hτ ↦ ?_)
  exact ⟨Function.Periodic.norm_qParam_lt_one zero_lt_one (by simpa using τ.im_pos), hτ i₀⟩


theorem addIdentity_930 (M : ℕ) (τ : ℍ) :
    (((matrixDetFinTwo M) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((matrixDetFinTwo M) 1 1 : ℤ) : ℂ) =
      (M : ℂ) * τ + 1 := by
  simp [matrixDetFinTwo]

theorem powLeLog_32 (hSLeSubmoduleCompletion : AnalyticOnNhdMetricCondition_3) (hEqInProof_38 : PowerSeriesCardCondition_2)
    (qParamInProof_5 : InjectiveCountableCondition) (C : ℝ) (U : Fin 2 → ℂ → ℂ) (b' : Fin 2 → ℕ → ℤ)
    (extInProof : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q))
    (hU2Impl : ∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), U i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * U i (Function.Periodic.qParam 1 τ))
    (hNormLeExp : ∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖U i q‖ ≤ C / Y ^ 12)
    (naturalInProof_47 : ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * U 0 q ^ (k : ℕ) * U 1 q ^ (D - k) = 0}.Countable)
    (M : ℕ) (hM : 1 ≤ M) (w : ℍ → ℂ) (u : ℂ → ℂ) (b : ℕ → ℤ)
    (hu : MeromorphicOn u (Metric.ball 0 1))
    (hw : ∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ))
    (hb : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b n : ℂ) * q ^ n) (u q))
    (hinv : ∀ τ : ℍ, w (matrixDetFinTwo M • τ) = w τ) (m : ℕ) (hm : 1 ≤ m) (γ : Fin m → SL(2, ℤ))
    (hinj : ¬ {τ : ℍ | Function.Injective fun i ↦ w (γ i • τ)}.Countable)
    (B : Polynomial ℂ) (A : ℂ → ℂ) (hB0 : B.eval 0 = 1)
    (hA : AnalyticOnNhd ℂ A (Metric.closedBall 0 (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))))))
    (hAB : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → B.eval q ≠ 0 →
      A q = B.eval q * u q)
    (Y : ℝ) (hY0Impl : 1 / (8 * (M : ℝ) ^ 2) ≤ Y) (hHahnSeriesIdentity : Y ≤ 1 / (4 * (M : ℝ) ^ 2))
    (K₀ : ℝ) (hK₀ : 1 ≤ K₀) (hK : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖B.eval (Function.Periodic.qParam 1 τ)‖ ≤
        K₀ * ‖B.eval (Function.Periodic.qParam 1 (matrixDetFinTwo M • τ : ℍ))‖)
    (aevalIdentityEqArithmeticAction MatrixEncardCondition : ℝ) (hSA : 1 ≤ aevalIdentityEqArithmeticAction) (hSB : 1 ≤ MatrixEncardCondition)
    (hASImpl : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → ‖A q‖ ≤ aevalIdentityEqArithmeticAction)
    (hBS : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → ‖B.eval q‖ ≤ MatrixEncardCondition)
    (D : ℕ) (hD : 1 ≤ D) :
    2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      (log 3 + 2 * log m + 2 * log (aevalIdentityEqArithmeticAction ^ m * MatrixEncardCondition ^ m) + 2 * Y * (m * log K₀)) +
        D * (2 * log (max C 1 / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + 2 * log (D + 1) := by
  set C₁ := max C 1 with hC₁
  have hLeMaxRightIdentity_8 : 1 ≤ C₁ := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1
  have hPowEqPowPos : 0 < Y := lt_of_lt_of_le (by positivity) hY0Impl
  have hPowEqBy_709 : 4 * (M : ℝ) ^ 2 * Y ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hHahnSeriesIdentity
    linarith
  have hPowStrictBound_3 : Y ≤ 1 / 4 := by nlinarith
  have hQParam_6 : Y ≤ 1 := by linarith
  have hMulIdentity_244 : 0 < (M : ℝ) * Y := by positivity
  have hMulIdentity_476 : (M : ℝ) * Y ≤ 1 := by nlinarith
  set r₀ := exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) with hr₀
  set r := exp (-2 * π * Y) with hr
  have hCompletionIdentityEqUnfold : 0 < r := exp_pos _
  have hExpLeExpIdentity : r ≤ r₀ := exp_le_exp.mpr (by nlinarith [pi_pos])
  have hTanhEqTanhLtOne : r₀ < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc r₀ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  have hr1 : r ≤ 1 := hExpLeExpIdentity.trans hTanhEqTanhLtOne.le
  have hOneBound_35 : 1 ≤ m * (D + 1) / 2 := (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
  have hAddEqMulDivLe : 2 * (m * (D + 1) / 2) ≤ m * (D + 1) := Nat.mul_div_le _ 2
  have hcard : Fintype.card (Fin m × Fin (D + 1)) = m * (D + 1) := by simp
  obtain ⟨a, ha⟩ : ∃ a : Fin m × Fin (D + 1) → PowerSeries ℤ,
      a = fun x ↦ PowerSeries.mk b ^ (x.1 : ℕ) *
      PowerSeries.mk (b' 0) ^ (x.2 : ℕ) * PowerSeries.mk (b' 1) ^ (D - x.2) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin m × Fin (D + 1) → ℂ → ℂ, f = fun x q ↦ A q ^ (x.1 : ℕ) *
      B.eval q ^ (m - x.1) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin m × Fin (D + 1) → ℂ → ℂ, g = fun x q ↦ u q ^ (x.1 : ℕ) *
      U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2) := ⟨_, rfl⟩
  have hfg : ∀ x q, ‖q‖ ≤ r₀ → f x q = B.eval q ^ m * g x q := by
    intro x q hq
    have hi : (x.1 : ℕ) < m := x.1.is_lt
    simp only [hf, hg]
    by_cases hQExpansionIdentity : B.eval q = 0
    · rw [hQExpansionIdentity, zero_pow (by omega), zero_pow (by omega)]
      simp
    · rw [hAB q hq hQExpansionIdentity, mul_pow]
      have hpowImpl : B.eval q ^ m = B.eval q ^ (x.1 : ℕ) * B.eval q ^ (m - x.1) := by
        rw [← pow_add, Nat.add_sub_cancel' hi.le]
      rw [hpowImpl]
      ring
  have hHasSumIdentity : ∀ i, ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q) :=
    fun i ↦ eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun q hq ↦
      extInProof i q (mem_ball_zero_iff.mp hq)
  have hCastRingHomIdentity_9 : ∀ x, SummablePowerSeriesCondition_2 ((a x).map (Int.castRingHom ℂ)) (g x) := fun x ↦ by
    have h := (((powerSeriesCastRingHom hb).pow (x.1 : ℕ)).mul
      ((powerSeriesCastRingHom (hHasSumIdentity 0)).pow (x.2 : ℕ))).mul
        ((powerSeriesCastRingHom (hHasSumIdentity 1)).pow (D - x.2))
    simpa only [ha, hg, map_mul, map_pow] using h
  obtain ⟨matrixInProof_20, hMatrixBound_2⟩ : ∃ matrixInProof_20 : PowerSeries ℂ, matrixInProof_20 = (B : PowerSeries ℂ) ^ m := ⟨_, rfl⟩
  have hOneLeMatrix : PowerSeries.constantCoeff matrixInProof_20 = 1 := by
    rw [hMatrixBound_2, map_pow, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, hB0,
      one_pow]
  have hMetricIdentity_10 : Metric.closedBall (0 : ℂ) r₀ ∈ 𝓝 0 := Metric.closedBall_mem_nhds 0 (exp_pos _)
  have hMatrixIdentity_222 : ∀ x, SummablePowerSeriesCondition_2 (matrixInProof_20 * (a x).map (Int.castRingHom ℂ)) (f x) := fun x ↦ by
    rw [hMatrixBound_2]
    exact (((powerSeriesEval B).pow m).mul (hCastRingHomIdentity_9 x)).congr
      (eventually_of_mem hMetricIdentity_10 fun q hq ↦ (hfg x q (mem_closedBall_zero_iff.mp hq)).symm)
  have hAnalyticOnNhdIdentity_5 : ∀ i, AnalyticOnNhd ℂ (U i) (Metric.ball 0 1) := fun i ↦
    analyticOnNhdMetric_2 1 _ _ (extInProof i)
  have hAnalyticOnNhdEqHdiff : ∀ x, AnalyticOnNhd ℂ (f x) (Metric.closedBall 0 r) := fun x q hq ↦ by
    have hq' : ‖q‖ ≤ r := mem_closedBall_zero_iff.mp hq
    have h1 : q ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    have h2 : q ∈ Metric.closedBall (0 : ℂ) r₀ := mem_closedBall_zero_iff.mpr (hq'.trans hExpLeExpIdentity)
    rw [hf]
    exact ((((hA q h2).pow _).mul ((B.differentiable.analyticAt q).pow _)).mul
      ((hAnalyticOnNhdIdentity_5 0 q h1).pow _)).mul ((hAnalyticOnNhdIdentity_5 1 q h1).pow _)
  set qParamInProof_9 := aevalIdentityEqArithmeticAction ^ m * MatrixEncardCondition ^ m * (C₁ / Y ^ 12) ^ D with qParamInProof_8
  have hAddEqAbsNonneg : 1 ≤ C₁ / Y ^ 12 :=
    (one_le_div (pow_pos hPowEqPowPos 12)).mpr ((pow_le_one₀ hPowEqPowPos.le hQParam_6).trans hLeMaxRightIdentity_8)
  have hQParam_7 : 1 ≤ qParamInProof_9 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hSA)
      (one_le_pow₀ hSB)) (one_le_pow₀ hAddEqAbsNonneg)
  have hfSImpl : ∀ x q, ‖q‖ ≤ r → ‖f x q‖ ≤ qParamInProof_9 := by
    intro x q hq
    have hq0Impl : ‖q‖ ≤ r₀ := hq.trans hExpLeExpIdentity
    have hU : ∀ i, ‖U i q‖ ≤ C₁ / Y ^ 12 := fun i ↦
      (hNormLeExp i Y hPowEqPowPos hQParam_6 q hq).trans (by gcongr; exact le_max_left _ _)
    have hk : (x.2 : ℕ) + (D - x.2) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.2.is_lt)
    have h1 : ‖A q‖ ^ (x.1 : ℕ) ≤ aevalIdentityEqArithmeticAction ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (hASImpl q hq0Impl) _).trans
        (pow_le_pow_right₀ hSA x.1.is_lt.le)
    have h2 : ‖B.eval q‖ ^ (m - x.1) ≤ MatrixEncardCondition ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (hBS q hq0Impl) _).trans
        (pow_le_pow_right₀ hSB (Nat.sub_le _ _))
    have h3 : ‖U 0 q‖ ^ (x.2 : ℕ) ≤ (C₁ / Y ^ 12) ^ (x.2 : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) (hU 0) _
    have h4 : ‖U 1 q‖ ^ (D - x.2) ≤ (C₁ / Y ^ 12) ^ (D - x.2) :=
      pow_le_pow_left₀ (norm_nonneg _) (hU 1) _
    calc ‖f x q‖ = ‖A q‖ ^ (x.1 : ℕ) * ‖B.eval q‖ ^ (m - x.1) * ‖U 0 q‖ ^ (x.2 : ℕ) *
          ‖U 1 q‖ ^ (D - x.2) := by simp [hf, norm_pow]
      _ ≤ aevalIdentityEqArithmeticAction ^ m * MatrixEncardCondition ^ m * (C₁ / Y ^ 12) ^ (x.2 : ℕ) * (C₁ / Y ^ 12) ^ (D - x.2) := by
          gcongr
      _ = qParamInProof_9 := by rw [qParamInProof_8, mul_assoc (aevalIdentityEqArithmeticAction ^ m * MatrixEncardCondition ^ m), ← pow_add, hk]
  set e₀ := m * (D + 1) / 2 with he₀
  set S := qParamInProof_9 / r ^ e₀ with hS
  have hPowEqPowLeOne_4 : r ^ e₀ ≤ 1 := pow_le_one₀ hCompletionIdentityEqUnfold.le hr1
  have hS1 : 1 ≤ S := by
    rw [hS, le_div_iff₀ (pow_pos hCompletionIdentityEqUnfold _)]
    nlinarith
  have hcoefImpl : ∀ x, ∀ j < e₀,
      ‖PowerSeries.coeff j (matrixInProof_20 * (a x).map (Int.castRingHom ℂ))‖ ≤ S := by
    intro x j hj
    refine (powerSeriesLePow_3 r qParamInProof_9 hCompletionIdentityEqUnfold (f x) _ (hAnalyticOnNhdEqHdiff x) (hfSImpl x)
      (hMatrixIdentity_222 x).hasSumQExpansion j).trans ?_
    exact div_le_div_of_nonneg_left (by linarith) (pow_pos hCompletionIdentityEqUnfold _)
      (pow_le_pow_of_le_one hCompletionIdentityEqUnfold.le hr1 hj.le)
  obtain ⟨c, hc0, hcb, hcvImpl⟩ := hEqInProof_38 (Fin m × Fin (D + 1)) e₀ S a matrixInProof_20 hOneBound_35
    (by rw [hcard]; exact hAddEqMulDivLe) hS1 hOneLeMatrix hcoefImpl
  have hane : (∑ x, c x • a x) ≠ 0 := by
    rw [ha]
    exact powerSeriesNeZero_3 qParamInProof_5 U b' extInProof hU2Impl naturalInProof_47 w u b hu hw hb m D γ hinj c hc0
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun q ↦ ∑ x, (c x : ℂ) * f x q := ⟨_, rfl⟩
  have hMatrixEqBy_51 : SummablePowerSeriesCondition_2 (matrixInProof_20 * (∑ x, c x • a x).map (Int.castRingHom ℂ)) F := by
    have h := SummablePowerSeriesCondition_2.mprInProof Finset.univ (fun x ↦ c x • (matrixInProof_20 * (a x).map (Int.castRingHom ℂ)))
      (fun x q ↦ (c x : ℂ) * f x q) fun x _ ↦ (hMatrixIdentity_222 x).natAbsInProof_5 (c x)
    have heq : matrixInProof_20 * (∑ x, c x • a x).map (Int.castRingHom ℂ) =
        ∑ x, c x • (matrixInProof_20 * (a x).map (Int.castRingHom ℂ)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_zsmul, mul_smul_comm]
    rw [heq, hF]
    exact h
  have hAnalyticOnNhdIdentity : AnalyticOnNhd ℂ F (Metric.closedBall 0 r) := fun q hq ↦ by
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun x _ ↦ analyticAt_const.mul (hAnalyticOnNhdEqHdiff x q hq)
  obtain ⟨e, G, he, hAnalyticAtEqAnalyticOnNhd, hG0Impl, hFG⟩ := analyticOnNhdEqPow r hCompletionIdentityEqUnfold F matrixInProof_20 _ e₀ hAnalyticOnNhdIdentity hOneLeMatrix
    hane hcvImpl hMatrixEqBy_51.hasSumQExpansion
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ, Φ = fun q ↦ ∑ x, (c x : ℂ) * g x q := ⟨_, rfl⟩
  have hEvalIdentity_27 : ∀ q, ‖q‖ ≤ r₀ → F q = B.eval q ^ m * Φ q := by
    intro q hq
    simp only [hF, hΦ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hfg x q hq]; ring
  have hPeriodicIdentity_6 : ∀ τ : ℍ, Φ (Function.Periodic.qParam 1 (matrixDetFinTwo M • τ : ℍ)) =
      ((M : ℂ) * τ + 1) ^ (12 * D) * Φ (Function.Periodic.qParam 1 τ) := by
    intro τ
    have hu' : u (Function.Periodic.qParam 1 (matrixDetFinTwo M • τ : ℍ)) =
        u (Function.Periodic.qParam 1 τ) := by
      rw [← hw, ← hw]
      exact hinv τ
    have hU' : ∀ i, U i (Function.Periodic.qParam 1 (matrixDetFinTwo M • τ : ℍ)) =
        ((M : ℂ) * τ + 1) ^ 12 * U i (Function.Periodic.qParam 1 τ) := fun i ↦ by
      rw [hU2Impl i (matrixDetFinTwo M) τ, addIdentity_930]
    simp only [hΦ, hg, hu', hU', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hk : (x.2 : ℕ) + (D - x.2) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.2.is_lt)
    have hj : ∀ j : ℂ, j ^ (12 * D) = j ^ (12 * (x.2 : ℕ)) * j ^ (12 * (D - x.2)) := fun j ↦ by
      rw [← pow_add, ← mul_add, hk]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hj]
    ring
  have hAevalEqMapSub : ∀ τ : ℍ, τ.im = Y → ‖Function.Periodic.qParam 1 τ‖ ≤ r₀ := fun τ hτ ↦ by
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, hτ, div_one]
    exact hExpLeExpIdentity
  have hAddLeMul_4 : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 (matrixDetFinTwo M • τ : ℍ)‖ ≤ r₀ := fun τ hτ hx ↦ by
    have himImpl := powBoundInProof_892 M hM τ (hτ ▸ hx)
    rw [hτ] at himImpl
    have hle : 1 / (8 * (M : ℝ) ^ 2) ≤ (matrixDetFinTwo M • τ : ℍ).im :=
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans himImpl
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, div_one, hr₀]
    exact exp_le_exp.mpr (by nlinarith [pi_pos])
  set K := K₀ ^ m / ((M : ℝ) * Y) ^ (12 * D) with hLogIdentity_4
  have hK1 : 1 ≤ K := by
    rw [hLogIdentity_4, le_div_iff₀ (pow_pos hMulIdentity_244 _), one_mul]
    exact (pow_le_one₀ hMulIdentity_244.le hMulIdentity_476).trans (one_le_pow₀ hK₀)
  have lmulCharpoly_4 : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 τ ^ e * G (Function.Periodic.qParam 1 τ)‖ ≤
        K * ‖Function.Periodic.qParam 1 (matrixDetFinTwo M • τ : ℍ) ^ e *
          G (Function.Periodic.qParam 1 (matrixDetFinTwo M • τ : ℍ))‖ := by
    intro τ hτ hx
    rw [← hFG, ← hFG, hEvalIdentity_27 _ (hAevalEqMapSub τ hτ), hEvalIdentity_27 _ (hAddLeMul_4 τ hτ hx), hPeriodicIdentity_6 τ, norm_mul, norm_mul,
      norm_mul, norm_pow, norm_pow, norm_pow]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hK τ hτ hx) m
    have h2 : ((M : ℝ) * Y) ^ (12 * D) ≤ ‖(M : ℂ) * τ + 1‖ ^ (12 * D) :=
      pow_le_pow_left₀ hMulIdentity_244.le (hτ ▸ mulLeNorm M τ) _
    have hX : 0 < ((M : ℝ) * Y) ^ (12 * D) := pow_pos hMulIdentity_244 _
    calc ‖B.eval (Function.Periodic.qParam 1 τ)‖ ^ m * ‖Φ (Function.Periodic.qParam 1 τ)‖
        ≤ (K₀ * ‖B.eval (Function.Periodic.qParam 1 (matrixDetFinTwo M • τ : ℍ))‖) ^ m *
            ‖Φ (Function.Periodic.qParam 1 τ)‖ := by gcongr
      _ = K * (‖B.eval (Function.Periodic.qParam 1 (matrixDetFinTwo M • τ : ℍ))‖ ^ m *
            (((M : ℝ) * Y) ^ (12 * D) * ‖Φ (Function.Periodic.qParam 1 τ)‖)) := by
          rw [hLogIdentity_4, mul_pow, div_mul_eq_mul_div, eq_div_iff hX.ne']
          ring
      _ ≤ K * (‖B.eval (Function.Periodic.qParam 1 (matrixDetFinTwo M • τ : ℍ))‖ ^ m *
            (‖(M : ℂ) * τ + 1‖ ^ (12 * D) * ‖Φ (Function.Periodic.qParam 1 τ)‖)) := by
          gcongr
  have hSPos : 0 < S := lt_of_lt_of_le one_pos hS1
  have hn0Impl : (0 : ℝ) < m * (D + 1) := by positivity
  set SmoothHypersurfacesImpl := ((m : ℝ) * (D + 1)) * (3 * ((m : ℝ) * (D + 1)) * S) * qParamInProof_9 with modMonomialInProof
  have hbound : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖q ^ e * G q‖ ≤ SmoothHypersurfacesImpl := by
    intro q hq
    rw [← hFG, hF]
    calc ‖∑ x, (c x : ℂ) * f x q‖ ≤ ∑ x, ‖(c x : ℂ) * f x q‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Fin m × Fin (D + 1), 3 * ((m : ℝ) * (D + 1)) * S * qParamInProof_9 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [norm_mul]
        have hcx : ‖(c x : ℂ)‖ ≤ 3 * ((m : ℝ) * (D + 1)) * S := by
          have h := hcb x
          rw [hcard] at h
          simpa [Complex.norm_intCast] using h
        exact mul_le_mul hcx (hfSImpl x q hq) (norm_nonneg _) (by positivity)
      _ = SmoothHypersurfacesImpl := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, modMonomialInProof]
        push_cast
        ring
  have hSmoothHypersurfacesIdentity := hSLeSubmoduleCompletion M e Y SmoothHypersurfacesImpl K G hM hPowEqPowPos hHahnSeriesIdentity hK1 hAnalyticAtEqAnalyticOnNhd hG0Impl hbound lmulCharpoly_4
  have hbrImpl : 0 ≤ 1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y := by
    have h4 : 4 * Y ≤ 1 / (M : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h5 : 2 * Y ^ 2 ≤ 2 * Y * (1 / 4) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPowStrictBound_3 hPowEqPowPos.le) (by norm_num)
    linarith
  have heImpl : (e₀ : ℝ) ≤ e := by exact_mod_cast he
  have hLHS : 2 * π * (e₀ : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) ≤
      2 * π * (e : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) := by
    gcongr
  have hLtOfLtOfLeIdentity_37 : 0 < qParamInProof_9 := lt_of_lt_of_le one_pos hQParam_7
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) < D + 1 := by positivity
  have hLogLeAdd_2 : log ((m : ℝ) * (D + 1)) = log m + log (D + 1) := Real.log_mul hm0.ne' hD0.ne'
  have hLogIdentity_271 : log qParamInProof_9 = log (aevalIdentityEqArithmeticAction ^ m * MatrixEncardCondition ^ m) + D * log (C₁ / Y ^ 12) := by
    rw [qParamInProof_8, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hLogBound_40 : log S = log qParamInProof_9 + e₀ * (2 * π * Y) := by
    rw [hS, Real.log_div hLtOfLtOfLeIdentity_37.ne' (pow_pos hCompletionIdentityEqUnfold _).ne', Real.log_pow, hr, Real.log_exp]
    ring
  have hLogIdentity_293 : log SmoothHypersurfacesImpl = log 3 + 2 * (log m + log (D + 1)) + 2 * log (aevalIdentityEqArithmeticAction ^ m * MatrixEncardCondition ^ m) +
      2 * (D * log (C₁ / Y ^ 12)) + e₀ * (2 * π * Y) := by
    rw [modMonomialInProof, Real.log_mul (by positivity) hLtOfLtOfLeIdentity_37.ne', Real.log_mul hn0Impl.ne' (by positivity),
      Real.log_mul (by positivity) hSPos.ne', Real.log_mul (by norm_num) hn0Impl.ne', hLogLeAdd_2, hLogBound_40,
      hLogIdentity_271]
    ring
  have realInProof_80 : log K = m * log K₀ + 12 * D * log (1 / (M * Y)) := by
    rw [hLogIdentity_4, Real.log_div (by positivity) (pow_pos hMulIdentity_244 _).ne', Real.log_pow, Real.log_pow,
      one_div, Real.log_inv]
    push_cast
    ring
  rw [hLogIdentity_293, realInProof_80] at hSmoothHypersurfacesIdentity
  linarith

end CorollariesCondition_42

theorem hCMax : CorollariesCondition_42 := by
  intro hSLeSubmoduleCompletion hEqInProof_38 hLP scaleInProof_5 qParamInProof_5
  obtain ⟨C, U, b', extInProof, hU2Impl, hNormLeExp, naturalInProof_47⟩ := hLP
  obtain ⟨C', hC'⟩ := powLeLog_26 (max C 1)
  refine ⟨C', fun M w hM hw hinv m γ hinj ↦ ?_⟩
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hY : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
    have hHahnSeriesIdentity : 1 / (4 * (M : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have hMLeY : (M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h1 : 0 ≤ log (max C 1 / (1 / (4 * (M : ℝ) ^ 2)) ^ 12) :=
      Real.log_nonneg ((one_le_div (pow_pos hY 12)).mpr
        ((pow_le_one₀ hY.le hHahnSeriesIdentity).trans (le_max_right _ _)))
    have h2 : 0 ≤ log (1 / (M * (1 / (4 * (M : ℝ) ^ 2)))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr hMLeY)
    refine hC' M 0 (1 / (4 * (M : ℝ) ^ 2)) 0 0 hM
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl fun D _ ↦ ?_
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg (by positivity) h2))
  have hu0 : AnalyticAt ℂ u 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
    exact CorollariesCondition_42.analyticOnNhdMetric_2 ε _ u (fun q hq ↦ hball (by simpa using hq)) 0
      (Metric.mem_ball_self hε)
  have hTanhEqTanhLtOne : exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc _ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  obtain ⟨B, A, hB0, hA, hAB⟩ := scaleInProof_5 u (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))) hu hu0 hTanhEqTanhLtOne
  obtain ⟨Y, hY0Impl, hHahnSeriesIdentity, hSubmoduleDepMembership⟩ := evalDistinct_11 M hM B hB0
  have hPowEqPowPos : 0 < Y := lt_of_lt_of_le (by positivity) hY0Impl
  obtain ⟨K₀, hK₀, hK⟩ := addLeEval M hM Y hPowEqPowPos B
    fun τ hτ ↦ (hSubmoduleDepMembership τ hτ).2
  obtain ⟨aevalIdentityEqArithmeticAction, hSA⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨MatrixEncardCondition, hSB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))))
    B.differentiable.continuous.continuousOn
  refine hC' M m Y (log 3 + 2 * log m + 2 * log (max aevalIdentityEqArithmeticAction 1 ^ m * max MatrixEncardCondition 1 ^ m) +
    2 * Y * (m * log K₀)) 2 hM hY0Impl hHahnSeriesIdentity fun D hD ↦ ?_
  exact CorollariesCondition_42.powLeLog_32 hSLeSubmoduleCompletion hEqInProof_38 qParamInProof_5 C U b' extInProof hU2Impl hNormLeExp naturalInProof_47 M hM w u b hu hwu hb
    hinv m hm γ hinj B A hB0 hA hAB Y hY0Impl hHahnSeriesIdentity K₀ hK₀ hK (max aevalIdentityEqArithmeticAction 1) (max MatrixEncardCondition 1)
    (le_max_right _ _) (le_max_right _ _)
    (fun q hq ↦ (hSA q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _))
    (fun q hq ↦ (hSB q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _)) D hD

end Corollaries
