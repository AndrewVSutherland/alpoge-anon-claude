module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace IoiSubsetIoiIocSubsetIoiSelfTheory

theorem logIffIoc {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (k : ℤ) :
    ⌈Real.log (μ / h) / η⌉ - 1 = k ↔
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) := by
  have formHeightInProof_9 : 0 < μ / h := div_pos hμ hh
  rw [sub_eq_iff_eq_add, Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h1Impl : (k : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).1 (by linarith)
      have h3 := (Real.lt_log_iff_exp_lt formHeightInProof_9).1 h1Impl
      rw [lt_div_iff₀ hh] at h3
      linarith [mul_comm h (Real.exp (k * η))]
    · have h2' : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := (div_le_iff₀ hη).1 h2
      have h3 := (Real.log_le_iff_le_exp formHeightInProof_9).1 h2'
      rw [div_le_iff₀ hh] at h3
      linarith [mul_comm h (Real.exp (((k : ℝ) + 1) * η))]
  · rintro ⟨h1, h2⟩
    constructor
    · have h3 : Real.exp (k * η) < μ / h := by
        rw [lt_div_iff₀ hh]; linarith [mul_comm h (Real.exp (k * η))]
      have h4 := (lt_div_iff₀ hη).2 ((Real.lt_log_iff_exp_lt formHeightInProof_9).2 h3)
      linarith
    · have h3 : μ / h ≤ Real.exp ((k + 1) * η) := by
        rw [div_le_iff₀ hh]; linarith [mul_comm h (Real.exp (((k : ℝ) + 1) * η))]
      exact (div_le_iff₀ hη).2 ((Real.log_le_iff_le_exp formHeightInProof_9).2 h3)

theorem ioiEqSum_3 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (F : ℤ → ℝ) (S : Finset ℤ)
    (hF : ∀ k, k ∉ S → F k = 0) (G : ℝ → ℝ)
    (hG : ∀ μ, 0 < μ → G μ = F (⌈Real.log (μ / h) / η⌉ - 1) / μ) :
    ∫ μ in Set.Ioi (0 : ℝ), G μ = η * ∑ k ∈ S, F k := by
  have ha : ∀ k : ℤ, 0 < h * Real.exp (k * η) := fun k => mul_pos hh (Real.exp_pos _)
  have hb : ∀ k : ℤ, 0 < h * Real.exp ((k + 1) * η) := fun k => mul_pos hh (Real.exp_pos _)
  have hab : ∀ k : ℤ, h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) := fun k =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le
  have key : Set.EqOn G (fun μ => ∑ k ∈ S,
      (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun μ => F k * μ⁻¹) μ)
      (Set.Ioi 0) := by
    intro μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply]
    rw [hG μ hμ']
    have hc : ∀ k ∈ S, (if μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))
        then F k * μ⁻¹ else 0) = if ⌈Real.log (μ / h) / η⌉ - 1 = k then F k * μ⁻¹ else 0 := by
      intro k _
      simp only [logIffIoc hh hη hμ' k]
    rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq]
    split_ifs with hmem
    · rw [div_eq_mul_inv]
    · rw [hF _ hmem, zero_div]
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) =
        Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) :=
      Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (ha k).le))
    rw [hsub, ← intervalIntegral.integral_of_le (hab k), intervalIntegral.integral_const_mul,
      integral_inv_of_pos (ha k) (hb k)]
    have hq : h * Real.exp ((k + 1) * η) / (h * Real.exp (k * η)) = Real.exp η := by
      rw [mul_div_mul_left _ _ hh.ne', ← Real.exp_sub]
      congr 1
      ring
    rw [hq, Real.log_exp, mul_comm]
  · intro k _
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      ne_of_gt (lt_of_lt_of_le (ha k) hx.1))

theorem rangeIoiEqRange {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (n : ℕ) (P : MatrixInProof) (S : Finset ℤ)
    (hS : ∀ j k, k ∉ S → P j k = 0) :
    rangeIoi n (P.of_applyInProof h η) (P.of_applyInProof h η) = η * ∑ j ∈ Finset.range n, ∑ k ∈ S, (P j k : ℝ) ^ 2 := by
  unfold rangeIoi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine ioiEqSum_3 hh hη (fun k => (P j k : ℝ) ^ 2) S (fun k hk => by simp [hS j k hk]) _ ?_
  intro μ hμ
  simp only [MatrixInProof.of_applyInProof, hμ, ↓reduceIte, sq]

theorem rangeIdentity_125 {m F : ℕ} (hF : F ≤ m) :
    ∑ j ∈ Finset.range m, (((if j < F then 1 else 0 : ℝ≥0)) : ℝ) = F := by
  have h1 : ∀ j, (((if j < F then 1 else 0 : ℝ≥0)) : ℝ) = if j < F then 1 else 0 := fun j => by
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_boole]
  have h2 : (Finset.range m).filter (fun j => j < F) = Finset.range F := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h2, Finset.card_range]

theorem rangeLeM {n F m : ℕ} (hF : F ≤ m) :
    ∑ j ∈ Finset.range n, (if j < F then (1 : ℝ) else 0) ≤ m := by
  rw [Finset.sum_boole]
  have h1 : ((Finset.range n).filter (fun j => j < F)).card ≤ F := by
    calc ((Finset.range n).filter (fun j => j < F)).card ≤ (Finset.range F).card :=
          Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            exact hj.2
      _ = F := Finset.card_range F
  exact_mod_cast h1.trans hF

theorem matrixEqIco {η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} (F : ℤ → ℕ) (hF : ∀ k, F k ≤ m) :
    (MatrixInProof.matrixInProof_42 F).wt η m k₀ k₁ =
      ∑ k ∈ Finset.Ico k₀ k₁, (F k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
  unfold MatrixInProof.wt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← rangeIdentity_125 (hF k)]
  rfl

variable {σ Pl rInProof_4 : Type}

theorem matrixIdentity_628 (e : InjectiveElimCondition Pl rInProof_4 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (π : Pl) (j : ℕ)
    (k : ℤ) : matrixInProof_148 e h η lam A f (e.up π) j k =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        matrixInProof_118 A f (e.up π) j k - InjectiveElimCondition.existsMatrixTrace h η lam k else matrixInProof_118 A f (e.up π) j k := by
  show matrixInProof_148 e h η lam A f (e (Sum.inl (π, 0))) j k = _
  simp only [matrixInProof_148, InjectiveElimCondition.matrixInProof_254, Equiv.symm_apply_apply]
  by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
  · rw [if_pos hc, if_pos hc]
    try rfl
  · rw [if_neg hc, if_neg hc]
    try rfl

theorem matrixIdentity_563 (e : InjectiveElimCondition Pl rInProof_4 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (π : Pl) (j : ℕ)
    (k : ℤ) : matrixInProof_148 e h η lam A f (e.lo π) j k =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        matrixInProof_118 A f (e.lo π) j k + InjectiveElimCondition.existsMatrixTrace h η lam k else matrixInProof_118 A f (e.lo π) j k := by
  show matrixInProof_148 e h η lam A f (e (Sum.inl (π, 1))) j k = _
  simp only [matrixInProof_148, InjectiveElimCondition.matrixInProof_254, Equiv.symm_apply_apply]
  by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
  · rw [if_pos hc, if_pos hc]
    try rfl
  · rw [if_neg hc, if_neg hc]
    try rfl

theorem matrixIdentity_756 (e : InjectiveElimCondition Pl rInProof_4 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (α : σ)
    (hα : ∀ p, e (Sum.inl p) ≠ α) (j : ℕ) (k : ℤ) :
    matrixInProof_148 e h η lam A f α j k = matrixInProof_118 A f α j k := by
  simp only [matrixInProof_148, InjectiveElimCondition.matrixInProof_254]
  rcases hs : e.symm α with p | i
  · exact absurd (show e (Sum.inl p) = α by rw [← hs, Equiv.apply_symm_apply]) (hα p)
  · rfl

theorem lamLeAdd_2 {lam η h A φ subalgebraInProof_4 E1Impl : ℝ} (hη : 0 < η) (hh : 0 < h) (hA0Impl : 0 ≤ A) (hA1 : A ≤ 1)
    (hConstantCoeffEqZero : 0 ≤ φ) (hlφ : lam * φ = h * E1Impl) (hE1 : E1Impl ≤ 19 / 10) (hE0 : 0 < subalgebraInProof_4)
    (hExpIdentity_21 : E1Impl = subalgebraInProof_4 * Real.exp η) (hsp2 : subalgebraInProof_4 = E1Impl * Real.exp (-η)) :
    lam * η * (2 * A * φ - 2 * φ ^ 2) / 2 ≤ A * h * (E1Impl - subalgebraInProof_4) + h * η * (19 / 10 * η) := by
  have hMulPosIdentity_6 : 0 < E1Impl := by rw [hExpIdentity_21]; exact mul_pos hE0 (Real.exp_pos η)
  have hx1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) hE0.le
  have hx2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) hMulPosIdentity_6.le
  rw [← hExpIdentity_21] at hx1
  rw [← hsp2] at hx2
  have hLe_59 : η * E1Impl ≤ (1 + η) * (E1Impl - subalgebraInProof_4) := by nlinarith
  have hModularFormEqBy_2 : E1Impl - subalgebraInProof_4 ≤ η * E1Impl := by nlinarith
  have hValueNonneg_26 : 0 ≤ E1Impl - subalgebraInProof_4 := by nlinarith [mul_pos hE0 hη]
  have coeffInProof_56 : 0 ≤ A * h := mul_nonneg hA0Impl hh.le
  have hMulNonneg_6 : 0 ≤ h * η := (mul_pos hh hη).le
  have coneInProof_50 : A * (E1Impl - subalgebraInProof_4) ≤ 1 * (η * E1Impl) := mul_le_mul hA1 hModularFormEqBy_2 hValueNonneg_26 zero_le_one
  have hstepImpl : η * A * (lam * φ) - η * φ * (lam * φ) ≤ η * A * (h * E1Impl) := by
    rw [hlφ]
    nlinarith [mul_nonneg (mul_nonneg hη.le hConstantCoeffEqZero) (mul_nonneg hh.le hMulPosIdentity_6.le)]
  calc lam * η * (2 * A * φ - 2 * φ ^ 2) / 2
      = η * A * (lam * φ) - η * φ * (lam * φ) := by ring
    _ ≤ η * A * (h * E1Impl) := hstepImpl
    _ = A * h * (η * E1Impl) := by ring
    _ ≤ A * h * ((1 + η) * (E1Impl - subalgebraInProof_4)) := mul_le_mul_of_nonneg_left hLe_59 coeffInProof_56
    _ ≤ A * h * (E1Impl - subalgebraInProof_4) + h * η * (19 / 10 * η) := by
        nlinarith [mul_le_mul_of_nonneg_left coneInProof_50 hMulNonneg_6,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE1 hη.le) hMulNonneg_6]

theorem clogLeExp {A φ : ℝ} (hA : 1 / 2 ≤ A) (hConstantCoeffEqZero : 0 ≤ φ) (hLe_133 : φ ≤ 1 / 8) :
    2 * A * φ - 2 * φ ^ 2 ≤ 7 / 16 * A ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hLe_133) (by linarith : (0 : ℝ) ≤ 3 / 8 - φ),
    mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hLe_133), sq_nonneg (A - 1 / 2)]

theorem logNonneg_7 {A φ : ℝ} (hConstantCoeffEqZero : 0 ≤ φ) (hφA : φ ≤ A) : 0 ≤ 2 * A * φ - 2 * φ ^ 2 := by
  nlinarith [mul_nonneg hConstantCoeffEqZero (sub_nonneg.2 hφA)]

theorem mulBoundInProof_146 {η Q s m c : ℝ} (hη : 0 ≤ η) (hQ : Q ≤ c * (s * m)) (hs : s * η ≤ 9 / 10) (hm : 0 ≤ m)
    (hc : 0 ≤ c) : η * Q ≤ m * c := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hη, mul_le_mul_of_nonneg_right hs (mul_nonneg hm hc),
    mul_nonneg hm hc]

theorem mulBoundInProof_247 {h η s p c : ℝ} (hMulNonneg_6 : 0 ≤ h * η) (hs : s * η ≤ 9 / 10) (hp0 : 0 ≤ p) (hpc : p ≤ c) :
    p * (s * (h * η * (19 / 10 * η))) ≤ 2 * h * η * c := by
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hp0 hMulNonneg_6), mul_le_mul_of_nonneg_left hpc hMulNonneg_6,
    mul_nonneg hMulNonneg_6 (hp0.trans hpc)]

theorem sqrtBound_47 {η Q Q' : ℝ} (hη : 0 ≤ η) (hAddBound_19 : 9 / 16 * Q ≤ Q') :
    3 / 4 * Real.sqrt (η * Q) ≤ Real.sqrt (η * Q') := by
  calc 3 / 4 * Real.sqrt (η * Q) = Real.sqrt (9 / 16 * (η * Q)) := by
        rw [Real.sqrt_mul (show (0 : ℝ) ≤ 9 / 16 by norm_num) (η * Q), show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt (η * Q') := Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hAddBound_19 hη])


end IoiSubsetIoiIocSubsetIoiSelfTheory

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition
