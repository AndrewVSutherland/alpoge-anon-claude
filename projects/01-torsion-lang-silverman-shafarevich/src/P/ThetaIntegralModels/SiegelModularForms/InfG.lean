module
public import P.ThetaIntegralModels.ThetaConstants.GSortEquiv
public import P.ThetaIntegralModels.ThetaConstants.MultisetPiGtThree
public import P.ThetaIntegralModels.ThetaConstants.Preimage

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

def FactorialConditionCondition (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  0 < c ∧ 0 < M ∧ 4 ∣ M ∧ (∀ g' ≤ g, MatrixSiegelCondition_53 g' M c) ∧ FactorialCondition_2 g c M ∧ FactorialCondition_2 g c (M / 2)

theorem FactorialConditionCondition.matrixPosDef_2 {g M : ℕ} {c : ℝ} (h : FactorialConditionCondition g c M) : 0 < c := h.1

theorem FactorialConditionCondition.aIdentity {g M : ℕ} {c : ℝ} (h : FactorialConditionCondition g c M) : 0 < M := h.2.1

theorem FactorialConditionCondition.mDivisibility {g M : ℕ} {c : ℝ} (h : FactorialConditionCondition g c M) : 4 ∣ M := h.2.2.1

theorem FactorialConditionCondition.infInProof_2 {g M : ℕ} {c : ℝ} (h : FactorialConditionCondition g c M) {g' : ℕ} (hg : g' ≤ g) :
    MatrixSiegelCondition_53 g' M c := h.2.2.2.1 g' hg

theorem FactorialConditionCondition.factorialCondition {g M : ℕ} {c : ℝ} (h : FactorialConditionCondition g c M) : FactorialCondition_2 g c M := h.2.2.2.2.1

theorem FactorialConditionCondition.factorialCondition_2 {g M : ℕ} {c : ℝ} (h : FactorialConditionCondition g c M) : FactorialCondition_2 g c (M / 2) :=
  h.2.2.2.2.2

theorem MatrixSiegelCondition_53.normLeSingle {g M : ℕ} {c c' : ℝ} (h : MatrixSiegelCondition_53 g M c) (hc : c' ≤ c) : MatrixSiegelCondition_53 g M c' :=
  fun τ hτ => (h τ hτ).imp fun _ hΓ => SiegelCondition.normLeSingle hc hΓ

theorem FactorialConditionCondition.mono {g g' M : ℕ} {c : ℝ} (h : FactorialConditionCondition g c M) (hg : g' ≤ g) : FactorialConditionCondition g' c M := by
  obtain ⟨hc, hM, h4, hr, ha, ha2Impl⟩ := h
  exact ⟨hc, hM, h4, fun g'' hAlgebraicIndependentEqBy => hr g'' (hAlgebraicIndependentEqBy.trans hg), ha.mono hg le_rfl, ha2Impl.mono hg le_rfl⟩

theorem factorialCondition_8 {g D M : ℕ} (hD : 0 < D) (hM : factorialInProof_51 g D ≤ M) : FactorialCondition_2 g (1 / D) M := by
  intro g' hg'
  have hpowImpl : 3 ^ (g' + 16 * g' * D ^ 2) ≤ 3 ^ (g + 16 * g * D ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  have hle : factorialInProof_51 g' D ≤ M := le_trans (by unfold factorialInProof_51; gcongr; exact factorialBound_29 hg') hM
  have he : 0 < factorialInProof_41 g' := lt_of_lt_of_le (by norm_num) (factorialBound_12 g')
  refine ⟨expInProof_83 (g := g') hD he hle, expInProof_58 (g := g') hD (le_trans ?_ hle)⟩
  unfold factorialInProof_51
  have h1 : 4 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 2 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 := by
    gcongr <;> norm_num
  have h2 : 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 * factorialInProof_41 g' :=
    Nat.le_mul_of_pos_right _ he
  omega

theorem existsFactorialCondition (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → FactorialCondition_2 g c M := by
  have hD : 0 < ⌈1 / c⌉₊ + 1 := Nat.succ_pos _
  have hlt : 1 / c < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have hDrestrict : 1 / ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) ≤ c := ((one_div_lt hc (by positivity)).mp hlt).le
  exact ⟨factorialInProof_51 g (⌈1 / c⌉₊ + 1), fun M hM => (factorialCondition_8 hD hM).mono le_rfl hDrestrict⟩

theorem existsRangeMemRange (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) :
    ∃ (c : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → FactorialConditionCondition g c M := by
  choose c hc hred using h
  have hNeInProof : (Finset.range (g + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos g)⟩
  have hpos : 0 < (Finset.range (g + 1)).inf' hNeInProof c :=
    (Finset.lt_inf'_iff hNeInProof).mpr fun b _ => hc b
  have hle : ∀ g' ≤ g, (Finset.range (g + 1)).inf' hNeInProof c ≤ c g' := fun g' hg' =>
    Finset.inf'_le c (Finset.mem_range.mpr (Nat.lt_succ_of_le hg'))
  obtain ⟨M₀, hOneBound_23⟩ := existsFactorialCondition g hpos
  exact ⟨_, 2 * M₀, fun M hM hM0Impl h4 =>
    ⟨hpos, hM0Impl, h4, fun g' hg' => (hred g' M hM0Impl h4).normLeSingle (hle g' hg'), hOneBound_23 M (by omega),
      hOneBound_23 (M / 2) (by omega)⟩⟩

end Arithmetic.AbelianHeights
