module
public import P.ResidueGeometry.UnipotentAveraging.LamBox
public import P.ResidueGeometry.ScaleRegimes.SitesLam2
public import P.ResidueGeometry.ScaleRegimes.SumLeData
public import P.ResidueGeometry.SplittingSteps.LamBound

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
theorem _root_.Arithmetic.ScaleRegime.lamBound_16 : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, windowMass (Arithmetic.ScaleRegime.subringMembership s) ≤ 1 / 100 ∧ (hiN (Arithmetic.ScaleRegime.subringMembership s) s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [Arithmetic.ScaleRegime.evalEqDep 10 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 0 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s ht hl
  have h₀ : 0 ≤ (Arithmetic.ScaleRegime.subringMembership s) := sq_nonneg _
  have h₁ : (Arithmetic.ScaleRegime.subringMembership s) ≤ 1 / 100 :=
    calc (Arithmetic.ScaleRegime.subringMembership s) ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(expBound_2 h₀ (by linarith)).trans h₁, ?_⟩
  rw [hiN, Real.coe_toNNReal _ (by unfold hiEnd; positivity), hiEnd]
  nlinarith
theorem _root_.Arithmetic.ScaleRegime.subIffAlgebraicClosure {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ p : submoduleInProof_12 C₀ s.J,
    UnivFilterCondition (boxSubmoduleZMod_2 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.boxSubmoduleZMod C₀)) s.J⁻¹ := by
  filter_upwards [Arithmetic.ScaleRegime.cBound 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hJImpl p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (powBoundInProof_123 h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.boxSubmoduleZMod C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.boxSubmoduleZMod C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.boxSubmoduleZMod C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.boxSubmoduleZMod C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.boxSubmoduleZMod C₀ + 1 : ℕ) / (2 * s.J) + (s.boxSubmoduleZMod C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast univLeAdd_3 _ _ _ c) card
theorem _root_.Arithmetic.ScaleRegime.logBound_57 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] (hm : k ≤ 2 * n + 51) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ k' ≤ k,
    100 * Real.log (s.logHeightLeFinrank_2 n C₀ k') ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 3 := by
  filter_upwards [Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.evalEqDep (100 * (k * ((n + 4) * C₀ + 21) + 2)) (Arithmetic.ScaleRegime.addLeSubring_11 n C₀ hm),
    Arithmetic.ScaleRegime.evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cBound 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))]
    with s ⟨_, hD, _⟩ ht h1 hJImpl k' hk
  have base : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ := (one_le_pow₀ hJImpl).trans (Nat.le_ceil _)
  have hpowImpl : (1 : ℝ) ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ k := one_le_pow₀ base
  have oneLeLog_6 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.logHeightLeFinrank_2 n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * (Arithmetic.ScaleRegime.sumIffAeval s) :=
    calc Real.log (s.logHeightLeFinrank_2 n C₀ k') ≤ Real.log (3 * (s.algebraMapIdentity n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.logHeightLeFinrank_2]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.logSubIff n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.logSubIff]
      _ ≤ 2 * (Arithmetic.ScaleRegime.sumIffAeval s) + k * (((n + 4) * C₀ + 21) * (Arithmetic.ScaleRegime.sumIffAeval s)) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * (Arithmetic.ScaleRegime.sumIffAeval s) := by linarith
    _ ≤ (Arithmetic.ScaleRegime.sumIffAeval s) * (Arithmetic.ScaleRegime.sumIffAeval s) := by gcongr
    _ ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
theorem _root_.Arithmetic.ScaleRegime.logBound_50 (n C₀ : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ p : submoduleInProof_12 C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [Arithmetic.ScaleRegime.logLeArithmetic,
    Arithmetic.ScaleRegime.aevalIdentity_9 (n * (C₀ + 1)) 1 (Arithmetic.ScaleRegime.addLeSubring_2 n C₀) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound_2] with s hLogIdentity_9 hl ⟨ht, _, hJImpl⟩ p
  have hEqInProof_41 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (Arithmetic.ScaleRegime.sumIffAeval s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ ≤ (C₀ + 1) * (Arithmetic.ScaleRegime.sumIffAeval s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left hLogIdentity_9 (by positivity)
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * (Arithmetic.ScaleRegime.sumIffAeval s)) := by gcongr
    _ ≤ s.J := by linarith
theorem _root_.Arithmetic.ScaleRegime.addLePow_8 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ k,
    ((s.boxSubmoduleZMod C₀ + 1 : ℕ) * (s.logHeightLeFinrank_2 n C₀ k : ℝ)) / s.logHeightLeFinrank_2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.cBound 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s ⟨_, _, hb⟩ hJImpl k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJImpl
  have base : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ := (one_le_pow₀ hJImpl).trans (Nat.le_ceil _)
  have hpowImpl : (1 : ℝ) ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.boxSubmoduleZMod C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.boxSubmoduleZMod C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have factorialBound : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.algebraMapIdentity n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.logHeightLeFinrank_2, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.algebraMapIdentity n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.algebraMapIdentity n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ k * s.algebraMapIdentity n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
theorem _root_.Arithmetic.ScaleRegime.powLeMul_2 : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, (s.polynomialMvPolynomial 16 : ℝ) = s.tiImpl 16 ∧ s.tiImpl 16 * s.lam ^ 4 ≤ 1 ∧ s.tiImpl 16 ≤ 1 ∧ s.tiImpl 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.tiImpl 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.tiImpl 16 ≤ 1 / 2 := by
  filter_upwards [Arithmetic.ScaleRegime.cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound 80 60 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound_4 324 4 11 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound_4 2 0 16 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hl hJImpl h₁ h₂
  have pos : 0 < s.lam := by linarith
  have hLtOfLtOfLeIdentity_17 : 0 < s.J := lt_of_lt_of_le (by positivity) hJImpl
  have hUnfoldIdentity_5 : ∀ c, 0 < s.tiImpl c := fun c => by unfold Sc.tiImpl; positivity
  have ti₁ : ∀ c, s.tiImpl c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.tiImpl 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (hUnfoldIdentity_5 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.tiImpl, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    calc _ ≤ 80 * (s.lam ^ 20) ^ 3 * (80 * s.lam ^ 60)⁻¹ := by gcongr
      _ = 1 := by field_simp
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (hUnfoldIdentity_5 16).le]
theorem _root_.Arithmetic.ScaleRegime.lamBound_23 (a : ℕ)
    (hAddLeArithmetic_2 : 2 * a + 3 ≤ Arithmetic.ScaleRegime.subringInProof.al) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, 3 + 20 * √(2 * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 * s.lam + 1) ≤ (Arithmetic.ScaleRegime.erImpl s) a * s.lam := by
  filter_upwards [Arithmetic.ScaleRegime.aevalIdentity_9 (43 ^ 2) (2 * (a + 1)) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound_2] with s h ⟨ht, hl, _⟩
  clear hAddLeArithmetic_2
  have root : 43 * (Arithmetic.ScaleRegime.sumIffAeval s) ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ (Arithmetic.ScaleRegime.sumIffAeval s) * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : ((Arithmetic.ScaleRegime.sumIffAeval s) * √s.lam) ^ 2 = (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 * s.lam + 1) ≤ 2 * ((Arithmetic.ScaleRegime.sumIffAeval s) * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [Arithmetic.ScaleRegime.erImpl, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ a * (43 * ((Arithmetic.ScaleRegime.sumIffAeval s) * √s.lam)) := by gcongr; linarith
    _ = 43 * (Arithmetic.ScaleRegime.sumIffAeval s) ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
