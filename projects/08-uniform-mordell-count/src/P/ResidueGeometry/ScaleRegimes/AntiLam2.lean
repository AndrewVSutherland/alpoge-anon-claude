module
public import P.ResidueGeometry.ScaleRegimes.AdjoinIdentity
public import P.ResidueGeometry.ScaleRegimes.SitesLam2
public import P.ResidueGeometry.ScaleRegimes.AdjoinIdentity3
public import P.ResidueGeometry.ScaleRegimes.AntiLam

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
theorem _root_.Arithmetic.ScaleRegime.mulLePow_17 (C₁ : ℝ)
    [Arithmetic.ScaleRegime.Bd (C₁ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * (Arithmetic.ScaleRegime.sumIffAeval s)⌋₊ := by
  filter_upwards [Arithmetic.ScaleRegime.logLeArithmetic,
    Arithmetic.ScaleRegime.cBound C₁ (Arithmetic.ScaleRegime.xLeSubring_2 C₁),
    Arithmetic.ScaleRegime.cBound 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hLogIdentity_9 hC hJImpl ht
  have hN : 4 * (Arithmetic.ScaleRegime.sumIffAeval s) ≤ ⌊5 * (Arithmetic.ScaleRegime.sumIffAeval s)⌋₊ := by linarith [Nat.lt_floor_add_one (5 * (Arithmetic.ScaleRegime.sumIffAeval s))]
  have mulMemOfReal : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ ≤ Real.exp ((Arithmetic.ScaleRegime.sumIffAeval s) + (Arithmetic.ScaleRegime.sumIffAeval s)) := by
        have e := (Real.log_le_iff_le_exp (by linarith)).1 hLogIdentity_9
        rw [Real.exp_add]
        exact mul_le_mul e e (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (⌊5 * (Arithmetic.ScaleRegime.sumIffAeval s)⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
theorem _root_.Arithmetic.ScaleRegime.powBoundInProof_99 {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, 5 ≤ ⌈(Arithmetic.ScaleRegime.sumIffAeval s) ^ κ⌉₊ ∧ (Arithmetic.ScaleRegime.sumIffAeval s) ^ κ ≤ ⌈(Arithmetic.ScaleRegime.sumIffAeval s) ^ κ⌉₊ ∧
    (⌈(Arithmetic.ScaleRegime.sumIffAeval s) ^ κ⌉₊ : ℝ) ≤ 2 * (Arithmetic.ScaleRegime.sumIffAeval s) ^ κ := by
  filter_upwards [Arithmetic.ScaleRegime.evalEqDep 5 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s ht
  have h : 5 ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ κ by linarith)]⟩
def _root_.Arithmetic.ScaleRegime.oneInProof (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  (Arithmetic.ScaleRegime.erImpl s) (κ + 5) + r * ((Arithmetic.ScaleRegime.erImpl s) (κ + 6) + 2 * (Arithmetic.ScaleRegime.subringMembership s) * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) / k + (Arithmetic.ScaleRegime.erImpl s) (κ + 5))
theorem _root_.Arithmetic.ScaleRegime.addLeMul {n : ℕ} (hn : 0 < n) (κ : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ k r : ℝ, 0 < k → k ≤ 2 * (Arithmetic.ScaleRegime.sumIffAeval s) ^ κ →
    r ≤ 5 * (Arithmetic.ScaleRegime.sumIffAeval s) → k * (Arithmetic.ScaleRegime.oneInProof s κ k r + (Arithmetic.ScaleRegime.erImpl s) (κ + 6)) ≤ √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) / (16 * √n * √(Arithmetic.ScaleRegime.sumIffAeval s)) := by
  filter_upwards [Arithmetic.ScaleRegime.arithmeticSubIff_5,
    Arithmetic.ScaleRegime.evalEqDep ((928 * √n) ^ 2) (Arithmetic.ScaleRegime.powLeSubring n),
    Arithmetic.ScaleRegime.evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk zeroLeCardDistinct hr
  have ht₀ : 0 < (Arithmetic.ScaleRegime.sumIffAeval s) := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * (Arithmetic.ScaleRegime.erImpl s) (κ + 5) ≤ 2 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 5 :=
    calc k * (Arithmetic.ScaleRegime.erImpl s) (κ + 5) ≤ 2 * (Arithmetic.ScaleRegime.sumIffAeval s) ^ κ * (Arithmetic.ScaleRegime.erImpl s) (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * ((Arithmetic.ScaleRegime.sumIffAeval s) * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹) ^ κ * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 5 := by rw [Arithmetic.ScaleRegime.erImpl]; ring
      _ = 2 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow, mul_one]
  have h₆ : k * (Arithmetic.ScaleRegime.erImpl s) (κ + 6) ≤ 2 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * (Arithmetic.ScaleRegime.erImpl s) (κ + 6) + 2 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 2 * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) + k * (Arithmetic.ScaleRegime.erImpl s) (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 4 ≤ (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ * (2 * √(windowMass (Arithmetic.ScaleRegime.subringMembership s))) :=
    calc (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 4 ≤ (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 5 ≤ (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (Arithmetic.ScaleRegime.oneInProof s κ k r + (Arithmetic.ScaleRegime.erImpl s) (κ + 6)) = k * (Arithmetic.ScaleRegime.erImpl s) (κ + 5) + k * (Arithmetic.ScaleRegime.erImpl s) (κ + 6) +
        r * (k * (Arithmetic.ScaleRegime.erImpl s) (κ + 6) + 2 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 2 * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) + k * (Arithmetic.ScaleRegime.erImpl s) (κ + 5)) := by
        rw [Arithmetic.ScaleRegime.oneInProof, show (Arithmetic.ScaleRegime.subringMembership s) = (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 2 from rfl]
        generalize (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 5 + 2 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 5 + 5 * (Arithmetic.ScaleRegime.sumIffAeval s) * (2 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 5 + 2 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 2 * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) + 2 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 5) := by
        gcongr
    _ = 4 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 5 + 20 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 4 + 10 * ((Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ * √(windowMass (Arithmetic.ScaleRegime.subringMembership s))) := by field_simp; ring
    _ ≤ 58 * ((Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ * √(windowMass (Arithmetic.ScaleRegime.subringMembership s))) := by linarith
    _ = √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) / (16 * √n * √(Arithmetic.ScaleRegime.sumIffAeval s)) * (928 * √n / √(Arithmetic.ScaleRegime.sumIffAeval s)) := by
        rw [div_mul_div_comm, mul_assoc _ √(Arithmetic.ScaleRegime.sumIffAeval s), Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
theorem _root_.Arithmetic.ScaleRegime.rLeAdd (a : ℕ) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ k r : ℝ, (Arithmetic.ScaleRegime.sumIffAeval s) ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * (Arithmetic.ScaleRegime.sumIffAeval s) →
    r * (1 / k) ≤ 1 / 2 ∧ Arithmetic.ScaleRegime.oneInProof s (a + 3) k r + r * (1 / k) * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) ≤ (Arithmetic.ScaleRegime.erImpl s) a := by
  filter_upwards [Arithmetic.ScaleRegime.arithmeticSubIff_5,
    Arithmetic.ScaleRegime.evalEqDep 4 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound,
    Arithmetic.ScaleRegime.powBoundInProof_19 26 0 (a + 2) (Arithmetic.ScaleRegime.xLeSubring (by norm_num))]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ memComplSingletonIff_7 k r hk hr₀ hr
  have ht₀ : 0 < (Arithmetic.ScaleRegime.sumIffAeval s) := by linarith
  have hu : (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ (Arithmetic.ScaleRegime.erImpl s) (a + 3) := by rw [Arithmetic.ScaleRegime.erImpl, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have hvImpl := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * (Arithmetic.ScaleRegime.sumIffAeval s) * (Arithmetic.ScaleRegime.erImpl s) 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 := by rw [Arithmetic.ScaleRegime.erImpl]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → (Arithmetic.ScaleRegime.erImpl s) b ≤ (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ * (Arithmetic.ScaleRegime.erImpl s) (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : (Arithmetic.ScaleRegime.subringMembership s) ≤ 1 := pow_le_one₀ (show 0 ≤ (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ by positivity) hu
    have h₁ : 2 * (Arithmetic.ScaleRegime.subringMembership s) * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) / k ≤ 2 * 1 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ * (Arithmetic.ScaleRegime.erImpl s) (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at memComplSingletonIff_7
    calc Arithmetic.ScaleRegime.oneInProof s (a + 3) k r + r * (1 / k) * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) ≤ (Arithmetic.ScaleRegime.erImpl s) (a + 3) + 5 * (Arithmetic.ScaleRegime.sumIffAeval s) * ((Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ * (Arithmetic.ScaleRegime.erImpl s) (a + 3) +
          2 * 1 * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ * (Arithmetic.ScaleRegime.erImpl s) (a + 3) + (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ * (Arithmetic.ScaleRegime.erImpl s) (a + 3)) + 5 * (Arithmetic.ScaleRegime.sumIffAeval s) * (Arithmetic.ScaleRegime.erImpl s) (a + 3) * (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold Arithmetic.ScaleRegime.oneInProof
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * (Arithmetic.ScaleRegime.erImpl s) (a + 3) := by field_simp; ring
      _ ≤ (Arithmetic.ScaleRegime.erImpl s) a := memComplSingletonIff_7.trans (anti (by omega))
theorem _root_.Arithmetic.ScaleRegime.rLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] [Arithmetic.ScaleRegime.Bd (C₁ : ℝ)] (hAddLeArithmetic : c + c' + 6 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ M : ℕ, M = c + c' + 4 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2,
    s.lam ^ c + s.lam ^ c' + (Arithmetic.ScaleRegime.valuationIdentity_5 s) * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * (Arithmetic.ScaleRegime.sumIffAeval s) →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ (Arithmetic.ScaleRegime.valuationIdentity_5 s) * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2) := by
  refine ⟨c + c' + 1 + 2 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.ScaleRegime.lamNonneg,
    Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.aevalIdentity_9 (n * ((n + 4) * C₀ + 22)) 1 (Arithmetic.ScaleRegime.addLeSubring_3 n C₀) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.aevalIdentity_9 6 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound (4 * n * C₁) 1 (Arithmetic.ScaleRegime.mulLeSubring_4 n C₁) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound 1 (c + c' + 1 + 2 + 1 + 1) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound_2,
    Arithmetic.ScaleRegime.cBound 4 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))]
    with s ⟨σ₀, σ⟩ ⟨weierstrassCurve_32, hΔ, _⟩ hn h6Impl hC hM ⟨ht, htlImpl, _⟩ hJImpl
  clear hAddLeArithmetic
  have hl : 2 ≤ s.lam := ht.trans htlImpl
  rw [pow_one] at hn h6Impl hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.logSubIff n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : (Arithmetic.ScaleRegime.valuationIdentity_5 s) * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [powBoundInProof_35 hl c c', powBoundInProof_35 hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : (Arithmetic.ScaleRegime.valuationIdentity_5 s) * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
