module
public import P.ResidueGeometry.ScaleRegimes.SubringLamCondition
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.ResidueGeometry.ScaleRegimes.AddNeLog
public import P.ResidueGeometry.ScaleRegimes.SubmoduleZMod

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction ENNRealIsDenseTheory
section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
variable (h : PairFilterLogUpdateCommData s m q q')
include h
end Box
theorem _root_.Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_9 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ p : submoduleInProof_12 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.cBound 7 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s hJImpl p
  exact_mod_cast (hJImpl.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_10 (n C₀ : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ p : submoduleInProof_12 C₀ s.J,
    SubringLamCondition ((p.1 : ℕ) ^ n) s.lam s.subringMembership (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.lamBound_2,
    Arithmetic.AbsoluteValueCastCondition.nLeLam 1 (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.evalEqDep (n * (C₀ + 1)) (Arithmetic.AbsoluteValueCastCondition.addLeSubring_2 n C₀),
    Arithmetic.AbsoluteValueCastCondition.aevalIdentity_9 1 2 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.cLeLam 80 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.cBound 2 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with
    s ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ binEntropyBound hn hl h80 hJImpl p
  have hJ0Impl : 0 < s.J := by linarith
  have hAlgebraMapNeZero : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have hMatrixZModMemAevalIdentity : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have existsNeZeroInjective : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hAlgebraMapNeZero.le, by unfold Sc.subringMembership; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, existsNeZeroInjective⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := binEntropyBound _ _ (by positivity) share (existsNeZeroInjective.trans (by linarith))
    rw [Sc.tiImpl, pow_one, pow_one, ← le_div_iff₀' hAlgebraMapNeZero] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem _root_.Arithmetic.AbsoluteValueCastCondition.kLtPow (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    PairFilterLogUpdateCommData s ((p.1 : ℕ) ^ n) (s.logHeightLeFinrank_2 n C₀ k') (s.logHeightLeFinrank_2 n C₀ k) := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff n (C₀ := C₀) (by omega),
    Arithmetic.AbsoluteValueCastCondition.mulLePow_2 n (C₀ := C₀) (by omega),
    Arithmetic.AbsoluteValueCastCondition.cBound 18 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with
    s mulEqCard ⟨_, _, base⟩ hJImpl p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.algebraMapIdentity n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have powBoundInProof_65 : ∀ i, 1 ≤ i → s.algebraMapIdentity n C₀ ≤ s.logHeightLeFinrank_2 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.leAddLeftLamIdentityLe _ _ _, s.leAddLeftLamIdentityLe _ _ _, fun X hX => (mulEqCard _ X (powBoundInProof_65 k' (by omega)) hX).2 p,
    fun Y hY => (mulEqCard _ Y (powBoundInProof_65 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.logHeightLeFinrank_2 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.logHeightLeFinrank_2, Sc.logHeightLeFinrank_2]
    push_cast
    have pow : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.algebraMapIdentity n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.algebraMapIdentity n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ k * s.algebraMapIdentity n C₀ := by gcongr
      _ ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
