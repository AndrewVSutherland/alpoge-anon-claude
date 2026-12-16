module

public import P.EntropyEstimates.ShiftedEntropyInequality.IcoIndicator
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RLeIndicatorTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

private theorem iEqJ_23 (g : TendstoFinsetSumCondition) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) (hj : μ ∈ g.tendstoGtElimDistinct j) :
    i = j := by
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) := by
    intro a b hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.hValuePos_2.le))
      g.hValuePos.le
  by_contra hNeInProof
  rcases Nat.lt_or_gt_of_ne hNeInProof with h | h
  · exact absurd (hi.2.trans (key i j h)) (not_le.mpr hj.1)
  · exact absurd (hj.2.trans (key j i h)) (not_le.mpr hi.1)

private theorem measurableConditionLeOne_9 (g : TendstoFinsetSumCondition) (n m i₀ kl hMap : ℕ) (hmn : m ≤ n) (hK : i₀ + hMap ≤ g.K) :
    MeasurableCondition n (Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1)) ∧
      g.LamCondition (Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1)) ∧
      ∀ d μ, Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1) d μ ≤ 1 := by
  classical
  have hle : ∀ μ, (iocExp g i₀ kl hMap).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun μ =>
    Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
  have hle' : ∀ d μ, Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1) d μ ≤ 1 := fun d μ => by
    simp only [Cone.coneInProof_2]
    split_ifs
    · exact hle μ
    · exact zero_le_one
  have hmeas : MeasurableSet (iocExp g i₀ kl hMap) := by
    unfold iocExp
    exact Finset.measurableSet_biUnion _ (fun i _ => by unfold TendstoFinsetSumCondition.tendstoGtElimDistinct; exact measurableSet_Ioc)
  have key : ∀ i ν, ν ∈ g.tendstoGtElimDistinct i →
      (ν ∈ iocExp g i₀ kl hMap ↔ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap)) := by
    intro i ν hν
    simp only [iocExp, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, coneInProof_57⟩
      obtain rfl := iEqJ_23 g hν coneInProof_57
      exact hj
    · intro h
      exact ⟨i, h, hν⟩
  refine ⟨⟨fun d => ?_, ⟨1, hle'⟩, fun d μ => ?_, fun d hd => ?_⟩, ⟨fun d i _ μ hμ μ' hμ' => ?_, fun d μ hμ => ?_⟩,
    hle'⟩
  · simp only [Cone.coneInProof_2]
    split_ifs
    · exact measurable_one.indicator hmeas
    · exact measurable_zero
  · simp only [Cone.coneInProof_2]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · simp
    · exact le_rfl
  · simp only [Cone.coneInProof_2]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  · simp only [Cone.coneInProof_2]
    split_ifs
    · simp only [Set.indicator_apply, key i μ hμ, key i μ' hμ', Pi.one_apply]
    · rfl
  · simp only [Cone.coneInProof_2]
    split_ifs
    · have hnot : μ ∉ iocExp g i₀ kl hMap := by
        intro hb
        simp only [iocExp, Set.mem_iUnion, exists_prop, Finset.mem_Ico] at hb
        obtain ⟨j, ⟨_, hj⟩, hFinsuppIdentity⟩ := hb
        exact hμ j (by omega) hFinsuppIdentity
      simp [hnot]
    · rfl

private theorem artinLSeriesGtPow {m : ℕ} {K : ℝ} (hK : 0 ≤ K) (B M : ℕ) (hM1 : 1 ≤ M)
    (hM : ((m : ℝ) + 1) * 6 ^ m * K ≤ M) :
    ArtinLSeries.Filter.UnivFilterCondition_2 K (fun i : Fin (m + 1) => B * M ^ (m - (i : ℕ))) := by
  intro i
  dsimp only
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have realInProof_76 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  by_cases hi : (i : ℕ) < m
  · obtain ⟨d, hd⟩ : ∃ d, m - (i : ℕ) = d + 1 := ⟨m - (i : ℕ) - 1, by omega⟩
    have htermImpl : ∀ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
        ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (((B * M ^ (m - (l : ℕ)) : ℕ) : ℝ)) * K ≤
          6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hilImpl : (i : ℕ) < l := hl
      have hlm : (l : ℕ) ≤ m := Nat.lt_succ_iff.mp l.2
      have h1 : ((l : ℕ).choose i : ℝ) ≤ 2 ^ m := by
        calc ((l : ℕ).choose i : ℝ) ≤ (2 : ℝ) ^ (l : ℕ) := by exact_mod_cast Nat.choose_le_two_pow _ _
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hlm
      have h2 : (3 : ℝ) ^ ((l : ℕ) - i) ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (M : ℝ) ^ (m - (l : ℕ)) ≤ (M : ℝ) ^ d := pow_le_pow_right₀ realInProof_76 (by omega)
      have h6Impl : (6 : ℝ) ^ m = 2 ^ m * 3 ^ m := by rw [← mul_pow]; norm_num
      push_cast
      rw [h6Impl]
      gcongr
    have hcard : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) ≤ m + 1 := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin (m + 1))) (fun l => i < l)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have s1 := (Finset.sum_le_sum htermImpl)
    rw [Finset.sum_const, nsmul_eq_mul] at s1
    have s2 : ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤ (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) := by
      have e : (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) = B * (M : ℝ) ^ d * M := by
        push_cast
        rw [hd, pow_succ, ← mul_assoc]
      rw [e]
      have hMBound_8 : 0 ≤ (B : ℝ) * (M : ℝ) ^ d := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hM hMBound_8]
    have s3Impl : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤
        ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    exact s1.trans (s3Impl.trans s2)
  · have hemp : Finset.univ.filter (fun l : Fin (m + 1) => i < l) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro l _ h
      have h' : (i : ℕ) < l := h
      have := l.2
      omega
    rw [hemp, Finset.sum_empty]
    positivity

private theorem aLeMul_10 {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a ≤ a * b * c ∧ b ≤ a * b * c ∧ c ≤ a * b * c := by
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  refine ⟨?_, ?_, ?_⟩
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_left hb (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc b = 1 * b := (one_mul b).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_right ha (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc c = 1 * c := (one_mul c).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_right hab (by linarith)

set_option maxHeartbeats 800000 in
theorem neZeroLeLog_2 (hH : NeZeroMeasurableConditionCondition) : ∀ c₁ : ℕ, ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap → sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
      SubringOrderExponentTestData c sc g sc.e⁻¹ → (g.β * sc.e⁻¹) ^ c ≤ sc.G → sc.τ ≤ (sc.e⁻¹ ^ c)⁻¹ →
    ∀ qInProof : ℝ, Real.log qInProof ≤ Θ ^ 2 →
    ∃ (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (∀ i, max 1 qInProof * (g.β * sc.T) ^ c₁ ≤ Q' i) ∧ (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧ UnivFilterCondition_2 ((g.β * sc.T) ^ c₁) Q' ∧
      Nonempty (∀ i, w.AtTopMeasureCondition sc (Q' i) (Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1))) ∧
      ∃ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  intro c₁
  obtain ⟨cF, hF⟩ := existsNeZeroMeasurableCondition_2 hH
  refine ⟨0, 4000 * (c₁ + cF + 10), ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS logInProof_151 hW hG hτ qInProof matrixInProof_955
  have hc : cF ≤ 4000 * (c₁ + cF + 10) := by omega
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have he0 := sc.valuePos
  have hTe : sc.T ≤ sc.e⁻¹ := (le_inv_comm₀ hT0Impl he0).2 (by simpa [one_div] using sc.addLeLog)
  have he1 : (1 : ℝ) ≤ sc.e⁻¹ := coefficientNormInProof.trans hTe
  have hOverEqArithmetic : SubringOrderExponentTestData cF sc g sc.e⁻¹ := SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hW he1 hc
  obtain ⟨⟨-, hArithmeticActionMemSubmodule⟩, hWT⟩ := hE.logBound
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hWT.2.2.1
  have hMulEqOneLeMulOfOneLeOfOneLe_19 : (1 : ℝ) ≤ g.β * sc.e⁻¹ := one_le_mul_of_one_le_of_one_le hAddBound_15 he1
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have errInProof_15 : (g.β * sc.e⁻¹) ^ cF ≤ sc.G := (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe_19 hc).trans hG
  have hFixingSubgroupEqIntermediateField : sc.τ ≤ (sc.e⁻¹ ^ cF)⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ he1 hc))
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.expLeAdd]; norm_num)
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := (sc.existsComputableEffectiveCase P₀ hP₀).1.trans (sc.existsComputableEffectiveCase P₀ hP₀).2
  have hPowEqPowLePowRight_222 : (g.β * sc.e⁻¹) ^ cF ≤ sc.lo := (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe_19 hc).trans hW.2.2.2.1
  have hHahnSeriesIdentity : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe_19).trans hPowEqPowLePowRight_222).trans hLtOfMulLtMulLeft
  have hY0Impl : (0 : ℝ) < sc.Y := by linarith
  have invNonneg : g.β ≤ sc.Y := by
    have h1 : g.β ≤ g.β ^ (4000 * (c₁ + cF + 10)) := le_self_pow₀ hAddBound_15 (by omega)
    have h2 : g.β ^ (4000 * (c₁ + cF + 10)) ≤ (g.β * sc.T) ^ (4000 * (c₁ + cF + 10)) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) coefficientNormInProof) _
    exact ((h1.trans h2).trans hWT.2.2.2.1).trans hLtOfMulLtMulLeft
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hTuImpl : sc.T = u ^ (4000 : ℕ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hPowEqRpowNonneg_4 : sc.T ^ (1 / 2000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hPowEqPowLePowRight_4 : sc.T ^ (1 / 1000 : ℝ) = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hΘ := hS.leTransLe
  have hPowNonnegIdentity : Θ ^ (c₁ + cF + 10) ≤ u := by
    have h : (Θ ^ (c₁ + cF + 10)) ^ (4000 : ℕ) ≤ u ^ (4000 : ℕ) := by
      rw [← hTuImpl, ← pow_mul, mul_comm]; exact hS.hPowBound_7
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h
  have hMulLeU : Θ ≤ u := (le_self_pow₀ (by linarith) (by omega)).trans hPowNonnegIdentity
  have hc0 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
  have hPowEqBy_317 : 10 ^ 6 * ((c₁ : ℝ) + 1) ≤ u := by
    have hb : (c₁ : ℝ) + 1 ≤ 100 ^ c₁ := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) c₁
      norm_num at this
      linarith
    have hmarkedImpl : (100 : ℝ) ^ (c₁ + cF + 10) ≤ Θ ^ (c₁ + cF + 10) := pow_le_pow_left₀ (by norm_num) hΘ _
    have h2 : (100 : ℝ) ^ c₁ * 100 ^ 10 ≤ 100 ^ (c₁ + cF + 10) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (10 : ℝ) ^ 6 * ((c₁ : ℝ) + 1) ≤ 100 ^ c₁ * 100 ^ 10 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) c₁]
    linarith
  have hu1 : 1 ≤ u := by linarith
  have hmuImpl : (m : ℝ) ≤ u := by
    have h1 : (m : ℝ) ≤ r := by exact_mod_cast hS.hMLeR
    linarith [hS.r_le]
  have hLogBound_41 : Real.log sc.Y ≤ u := hS.hLogBound_13.trans hMulLeU
  have hLogBound_52 : Real.log g.β ≤ u := (Real.log_le_log (by linarith) invNonneg).trans hLogBound_41
  have hLogBound_37 : Real.log sc.T ≤ 4000 * u := by
    rw [hTuImpl, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu0
    push_cast
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (g.β * sc.T) ^ c₁ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ hBaseIdentity_4
  have realInProof_80 : Real.log K ≤ c₁ * (4001 * u) := by
    rw [hK, Real.log_pow, Real.log_mul (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0
  have hR1 : (1 : ℝ) ≤ max 1 qInProof := le_max_left _ _
  have hLogLePow_15 : Real.log (max 1 qInProof) ≤ u ^ 2 := by
    have hTBound_3 : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) hMulLeU 2
    rcases le_or_gt qInProof 1 with h | h
    · rw [max_eq_left h, Real.log_one]; positivity
    · rw [max_eq_right h.le]; linarith
  obtain ⟨FrameCondition_2, frameCondition_2⟩ : ∃ FrameCondition_2 : ℝ, FrameCondition_2 = sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF := ⟨_, rfl⟩
  have hFrameConditionEqBy_2 : 1 ≤ FrameCondition_2 := by
    rw [frameCondition_2]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hHahnSeriesIdentity) (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe_19)
  have hLogEqBy_292 : Real.log FrameCondition_2 ≤ u ^ 4 / 4 + u := by
    rw [frameCondition_2, Real.log_mul (pow_pos hY0Impl _).ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have h1 : Real.log ((g.β * sc.e⁻¹) ^ cF) ≤ Real.log sc.Y :=
      Real.log_le_log (pow_pos (by linarith) _) (hPowEqPowLePowRight_222.trans hLtOfMulLtMulLeft)
    have h2 := logInProof_151
    rw [hPowEqPowLePowRight_4] at h2
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (u ^ 2) * (max 1 qInProof * K) * FrameCondition_2 := ⟨_, rfl⟩
  have hE1 : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (by positivity)
  have hRK : 1 ≤ max 1 qInProof * K := one_le_mul_of_one_le_of_one_le hR1 hK1
  obtain ⟨hXE, hCone_31, hCone_30⟩ := aLeMul_10 hE1 hRK hFrameConditionEqBy_2
  rw [← hX] at hXE hCone_31 hCone_30
  have hX1 : 1 ≤ X := hE1.trans hXE
  have hLogEqLogLeLog : Real.log X ≤ u ^ 2 + (u ^ 2 + c₁ * (4001 * u)) + (u ^ 4 / 4 + u) := by
    have hE0 : 0 < Real.exp (u ^ 2) := Real.exp_pos _
    have hMaxIdentity_55 : 0 < max 1 qInProof * K := by linarith
    rw [hX, Real.log_mul (mul_pos hE0 hMaxIdentity_55).ne' (by linarith : (0 : ℝ) < FrameCondition_2).ne',
      Real.log_mul hE0.ne' hMaxIdentity_55.ne', Real.log_exp,
      Real.log_mul (by linarith : (0 : ℝ) < max 1 qInProof).ne' (by linarith : (0 : ℝ) < K).ne']
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈X⌉₊ := ⟨_, rfl⟩
  have hXB : X ≤ B := by rw [hB]; exact Nat.le_ceil X
  have hB2 : (B : ℝ) ≤ 2 * X := by
    rw [hB]; linarith [Nat.ceil_lt_add_one (show 0 ≤ X by linarith)]
  have hB1 : 1 ≤ B := by exact_mod_cast hX1.trans hXB
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈K⌉₊ * ((m + 1) * 6 ^ m) := ⟨_, rfl⟩
  have hKc : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have hMulEqCeilLtAddOne_3 : (⌈K⌉₊ : ℝ) ≤ 2 * K := by linarith [Nat.ceil_lt_add_one (show 0 ≤ K by linarith)]
  have hAddIdentity_30 : (M : ℝ) = (⌈K⌉₊ : ℝ) * (((m : ℝ) + 1) * 6 ^ m) := by rw [hM]; push_cast; ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hP1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * 6 ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have lieInProof_141 : ((m : ℝ) + 1) * 6 ^ m * K ≤ M := by
    rw [hAddIdentity_30, mul_comm]; exact mul_le_mul_of_nonneg_right hKc (by linarith)
  have hCardIdentity_50 : (1 : ℝ) ≤ M := by rw [hAddIdentity_30]; exact one_le_mul_of_one_le_of_one_le (hK1.trans hKc) hP1
  have hM1 : 1 ≤ M := by exact_mod_cast hCardIdentity_50
  have hLogLeS : Real.log (((m : ℝ) + 1) * 6 ^ m) ≤ 6 * u := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith [mul_le_mul_of_nonneg_left h2 hm0]
  have hMeasureLeAdd : Real.log M ≤ 1 + c₁ * (4001 * u) + 6 * u := by
    have hM0Impl : (0 : ℝ) < M := by linarith
    have h1 : Real.log M ≤ Real.log (2 * K * (((m : ℝ) + 1) * 6 ^ m)) :=
      Real.log_le_log hM0Impl (by rw [hAddIdentity_30]; exact mul_le_mul_of_nonneg_right hMulEqCeilLtAddOne_3 (by linarith))
    rw [Real.log_mul (by linarith : (0 : ℝ) < 2 * K).ne' (by linarith : (0 : ℝ) < ((m : ℝ) + 1) * 6 ^ m).ne',
      Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < K).ne'] at h1
    linarith [Real.log_two_lt_d9]
  have hLogLePow_12 : ∀ i : Fin (m + 1), Real.log ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ u ^ 4 / 2 := by
    intro i
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB1
    push_cast
    rw [Real.log_mul hB0.ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have hLogBound_43 : Real.log B ≤ 1 + Real.log X := by
      have h := Real.log_le_log hB0 hB2
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      linarith [Real.log_two_lt_d9]
    have hLogEqLogNonneg_100 : 0 ≤ Real.log M := Real.log_nonneg hCardIdentity_50
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ) ≤ u := by
      have : ((m - (i : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
      linarith
    have h3 : ((m - (i : ℕ) : ℕ) : ℝ) * Real.log M ≤ u * (1 + c₁ * (4001 * u) + 6 * u) :=
      mul_le_mul hmi hMeasureLeAdd hLogEqLogNonneg_100 hu0.le
    have hu2 : u ≤ u ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hu0.le hu1
    have k2Impl : c₁ * u ≤ c₁ * u ^ 2 := by
      rw [sq, ← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg hc0 hu0.le) hu1
    have k3 : 11 + 8002 * (c₁ : ℝ) ≤ u / 100 := by linarith
    have k4 : u ^ 2 * (11 + 8002 * (c₁ : ℝ)) ≤ u ^ 2 * (u / 100) :=
      mul_le_mul_of_nonneg_left k3 (sq_nonneg u)
    have k5 : u ^ 2 * (u / 100) ≤ u ^ 4 / 4 := by
      have := mul_nonneg (pow_nonneg hu0.le 3) (show (0 : ℝ) ≤ u / 4 - 1 / 100 by linarith)
      linarith
    linarith
  have hPowEqBy_694 : u ^ 4 / 2 ≤ sc.T := by
    rw [← hPowEqPowLePowRight_4]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h2 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    linarith
  have hQPos : ∀ i : Fin (m + 1), (0 : ℝ) < ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact mul_pos (by exact_mod_cast hB1) (pow_pos (by linarith) _)
  have hExpEqLogLeIffLeExp_2 : ∀ i : Fin (m + 1), ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro i
    rw [← Real.exp_log (hQPos i)]
    exact Real.exp_le_exp.mpr ((hLogLePow_12 i).trans hPowEqBy_694)
  have hIsCoprimeEqOfMulLeftRight : ∀ i : Fin (m + 1), (B : ℝ) ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hCardIdentity_50)
  have prodMulDistribHprod : ∀ i : Fin (m + 1),
      sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    rw [← frameCondition_2]
    exact (hCone_30.trans hXB).trans (hIsCoprimeEqOfMulLeftRight i)
  obtain ⟨hst, hon, hle⟩ := measurableConditionLeOne_9 g sc.n m i₀ kl hMap (hS.hMLeR.trans hS.r_le_n) hS.hAddBound_4
  have hNZ : ∀ i : Fin (m + 1), NeZero (B * M ^ (m - (i : ℕ))) := fun i =>
    NeZero.of_pos (Nat.mul_pos hB1 (pow_pos hM1 _))
  have hϖ : (ϖ : ℝ) ≤ sc.G := by
    rw [hS.hExpIdentity]
    have h1 : Real.exp (i₀ * g.η) ≤ sc.T := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hWT.2.1
      have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (show i₀ ≤ g.K by have := hS.hAddBound_4; omega)
      exact mul_le_mul_of_nonneg_right this g.hValuePos_2.le
    have h2 : g.β * sc.T ≤ sc.G := le_trans (le_self_pow₀ hBaseIdentity_4 (by omega)) hE.factorialBound
    have : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  rw [← hK]
  refine ⟨fun i => B * M ^ (m - (i : ℕ)), hNZ, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · exact (hCone_31.trans hXB).trans (hIsCoprimeEqOfMulLeftRight i)
  · rw [hPowEqRpowNonneg_4, ← Real.log_exp (u ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) ((hXE.trans hXB).trans (hIsCoprimeEqOfMulLeftRight i))
  · rw [hPowEqPowLePowRight_4]
    exact hLogLePow_12 i
  · exact artinLSeriesGtPow (by linarith) B M hM1 lieInProof_141
  · exact ⟨fun i => by
      haveI := hNZ i
      exact (hF w sc g sc.e⁻¹ hTe (by rw [inv_inv]) hOverEqArithmetic errInProof_15 hFixingSubgroupEqIntermediateField hArithmeticActionMemSubmodule _ _ hst hon hle (prodMulDistribHprod i) (hExpEqLogLeIffLeExp_2 i)).some⟩
  · refine ⟨⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
    have h0 : 0 ≤ (ϖ : ℝ) * sc.G ^ 2 := by positivity
    have hc' := Nat.ceil_lt_add_one h0
    have hScEqLeTrans : 100 ≤ sc.G := by linarith [sc.maxBound, sc.tEqLeSelfPowLe]
    have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
      linarith [mul_le_mul_of_nonneg_right hϖ (sq_nonneg sc.G)]
    have h4 : sc.G ^ 3 + 1 ≤ sc.G ^ 4 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.G - 1 by linarith)
        (pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 3), one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ sc.G)]
    linarith

end ArtinLSeries.Filter.RLeIndicatorTheory
