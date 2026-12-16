module
public import P.GaloisPrimeEstimates.TentProfiles.LamNeZeroCondition
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem pairIdentityEqMax (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) :
    pairIdentity_3 γ e 1 = digitsInProof fun μ => (max (max (γ μ) 0 / 2 - e) 0 / 2).toNNReal := by
  have hz : max (-e) 0 = 0 := max_eq_right (neg_nonpos.mpr he)
  funext i μ
  rcases i with _ | i
  · simp [pairIdentity_3, digitsInProof, MaxLeMaxAntitoneTheory.pairIdentity_3, MaxLeMaxAntitoneTheory.aevalIdentity_4, MaxLeMaxAntitoneTheory.toNNRealInProof_2, MaxLeMaxAntitoneTheory.toNNRealInProof_3, MaxLeMaxAntitoneTheory.prevImpl_2, hz]
  · simp [pairIdentity_3, digitsInProof, MaxLeMaxAntitoneTheory.pairIdentity_3, MaxLeMaxAntitoneTheory.aevalIdentity_4, MaxLeMaxAntitoneTheory.toNNRealInProof_2, MaxLeMaxAntitoneTheory.toNNRealInProof_3, MaxLeMaxAntitoneTheory.prevImpl_2, hz]

theorem minLamLeOne_3 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) :
    minLam k lam μ ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : μ * k / lam = μ / lam * k := by ring
  have e2 : 2 * μ / lam = 2 * (μ / lam) := by ring
  unfold minLam
  rw [e1, e2]
  rcases le_or_gt 0 μ with hμ | hμ
  · have := min_le_left 1 (μ / lam * k)
    have : 0 ≤ μ / lam := div_nonneg hμ hlam.le
    linarith
  · have := min_le_right 1 (μ / lam * k)
    have ht : μ / lam < 0 := div_neg_of_neg_of_pos hμ hlam
    nlinarith

theorem minLamBound {k : ℕ} (hk : (16 : ℝ) ≤ k) {l μ : ℝ} (hl : 0 < l)
    (hμ : μ ∈ Set.Icc (l / 2) (2 * l)) : 1 / 2 ≤ minLam k (8 * l) μ := by
  obtain ⟨h1, h2⟩ := hμ
  have hminImpl : min 1 (μ * k / (8 * l)) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ μ)]
  unfold minLam
  rw [hminImpl]
  have : 2 * μ / (8 * l) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem primesGt {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {g : ℝ → ℝ≥0} (hg : Measurable g) {M : ℝ}
    (hM : 0 ≤ M) (hGLeM : ∀ μ, (g μ : ℝ) ≤ M) (submoduleFrame_2 : M ≤ S) (hn : 1 ≤ n) (hS : 1 ≤ S)
    (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    MeasurableConditionCardCondition ω S n (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof g) := by
  unfold MeasurableConditionCardCondition MeasurableCondition
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨⟨M, hM⟩, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun _ m μ => ?_⟩, by simpa using hS, hP⟩
  · simp only [digitsInProof]
    split_ifs
    · exact hg
    · exact measurable_const
  · simp only [digitsInProof]
    split_ifs
    · exact NNReal.coe_le_coe.mp (hGLeM μ)
    · exact zero_le
  · simp [digitsInProof]
  · have : m ≠ 0 := by omega
    simp [digitsInProof, this]
  · simp only [digitsInProof]
    split_ifs
    · exact (hGLeM μ).trans submoduleFrame_2
    · simp only [Pi.zero_apply, NNReal.coe_zero]
      linarith

theorem measurableLeMax {k : ℕ} (hk : (16 : ℝ) ≤ k) {l : ℝ} (hl : 0 < l) :
    Measurable (fun μ => (max (max (minLam k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) ∧
    (∀ μ, ((max (max (minLam k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) ≤ 1 / 4) ∧
    ∀ μ ∈ Set.Icc (l / 2) (2 * l),
      (1 : ℝ) / 16 ≤ ((max (max (minLam k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) := by
  have hk1Impl : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
  have measurableInProof_42 : Measurable (minLam k (8 * l)) := by
    unfold minLam
    fun_prop
  have hgr : ∀ μ, ((max (max (minLam k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) =
      max (max (minLam k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2 := fun μ =>
    Real.coe_toNNReal _ (div_nonneg (le_max_right _ _) (by norm_num))
  refine ⟨by fun_prop, fun μ => ?_, fun μ hμ => ?_⟩
  · rw [hgr]
    have h1 := minLamLeOne_3 hk1Impl (by linarith : (0 : ℝ) < 8 * l) μ
    have h2 : max (minLam k (8 * l) μ) 0 ≤ 1 := max_le h1 zero_le_one
    have h3 : max (max (minLam k (8 * l) μ) 0 / 2 - 1 / 8) 0 ≤ 3 / 8 :=
      max_le (by linarith) (by norm_num)
    linarith
  · rw [hgr]
    have h1 := minLamBound hk hl hμ
    have h2 : 1 / 2 ≤ max (minLam k (8 * l) μ) 0 := le_max_of_le_left h1
    have h3 : 1 / 8 ≤ max (max (minLam k (8 * l) μ) 0 / 2 - 1 / 8) 0 :=
      le_max_of_le_left (by linarith)
    linarith

theorem powBoundInProof_224 {S l : ℝ} (c : ℕ) (hS : 100 ≤ S) (hl : S ^ (c * c + 4 * c + 40) ≤ l) :
    ∃ k : ℕ, (16 : ℝ) ≤ k ∧ S ^ c ≤ k ∧ ((k : ℝ) * S) ^ c ≤ 8 * l / k := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hpowImpl : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ hS1 hm).trans hl
  have toBlocksInProof_2 : S ≤ l := by simpa using hpowImpl 1 (by omega)
  refine ⟨⌈S ^ (c + 1)⌉₊, ?_⟩
  have hPowEqOneLePow_18 : S ≤ S ^ (c + 1) := le_self_pow₀ hS1 (by omega)
  have hkS : S ^ (c + 1) ≤ (⌈S ^ (c + 1)⌉₊ : ℝ) := Nat.le_ceil _
  have hk2Impl : (⌈S ^ (c + 1)⌉₊ : ℝ) ≤ S ^ (c + 2) := by
    have := Nat.ceil_lt_add_one (pow_nonneg hS0 (c + 1))
    have e : S ^ (c + 2) = S ^ (c + 1) * S := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hS (pow_nonneg hS0 (c + 1)), one_le_pow₀ (n := c + 1) hS1]
  have hk0Impl : (0 : ℝ) < ⌈S ^ (c + 1)⌉₊ := by linarith
  refine ⟨by linarith, (pow_le_pow_right₀ hS1 (by omega : c ≤ c + 1)).trans hkS, ?_⟩
  rw [le_div_iff₀ hk0Impl]
  have h1 : (⌈S ^ (c + 1)⌉₊ : ℝ) * S ≤ S ^ (c + 3) := by
    have e : S ^ (c + 3) = S ^ (c + 2) * S := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hk2Impl hS0
  have h2 : ((⌈S ^ (c + 1)⌉₊ : ℝ) * S) ^ c ≤ S ^ ((c + 3) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg hk0Impl.le hS0) h1 c
  have h3 := mul_le_mul h2 hk2Impl hk0Impl.le (pow_nonneg hS0 _)
  have h4 : S ^ ((c + 3) * c) * S ^ (c + 2) ≤ l := by
    rw [← pow_add]
    exact hpowImpl _ (by nlinarith)
  linarith

theorem powBoundInProof_233 {S G L l : ℝ} (c : ℕ) (hS : 40000 ≤ S) (hL2 : 2 ≤ L) (hBallMembership : 100 * L ≤ S)
    (hl : S ^ (c * c + 4 * c + 40) ≤ l) (hltInProof : l ^ 4 ≤ G) :
    12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ G ∧
      12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ l * L ^ (c * c + 4 * c + 40) := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hL0Impl : 0 ≤ L := by linarith
  have hpowImpl : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ hS1 hm).trans hl
  have toBlocksInProof_2 : S ≤ l := by simpa using hpowImpl 1 (by omega)
  have hAlgebraMapNeZero : 0 < l := by linarith
  have hL1Impl : 1 ≤ L ^ (c + 1) := one_le_pow₀ (by linarith)
  have hKLeL : l ≤ l * L ^ (c + 1) := le_mul_of_one_le_right hAlgebraMapNeZero.le hL1Impl
  have hPowEqPowLePowRight_7 : L ^ (c + 1) ≤ S ^ (c + 1) := pow_le_pow_left₀ hL0Impl (by linarith) _
  have hS2 : (12800 : ℝ) ≤ S ^ 2 := by nlinarith
  have extraInProof : 12800 * L ^ (c + 1) ≤ l := by
    calc 12800 * L ^ (c + 1) ≤ S ^ 2 * S ^ (c + 1) := mul_le_mul hS2 hPowEqPowLePowRight_7 (pow_nonneg hL0Impl _) (by positivity)
      _ = S ^ (c + 3) := by ring
      _ ≤ l := hpowImpl _ (by nlinarith)
  have hPowBound_74 : 4 * S ^ 30 ≤ l := by
    calc 4 * S ^ 30 ≤ S * S ^ 30 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hS0 30)
      _ = S ^ 31 := by ring
      _ ≤ l := hpowImpl _ (by nlinarith)
  constructor
  · have h1 : 12800 * (l * L ^ (c + 1)) ≤ l * l := by
      have := mul_le_mul_of_nonneg_left extraInProof hAlgebraMapNeZero.le
      linarith
    have h2 : l * l + l ≤ l ^ 4 := by
      have e : l ^ 4 = (l * l) * (l * l) := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ l * l by nlinarith) (by positivity : (0 : ℝ) ≤ l * l)]
    linarith
  · have hLe : L ^ (c + 1) * 16384 ≤ L ^ (c * c + 4 * c + 40) := by
      have e : L ^ (c * c + 4 * c + 40) = L ^ (c + 1) * L ^ (c * c + 3 * c + 39) := by
        rw [← pow_add]
        congr 1
        ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL0Impl _)
      calc (16384 : ℝ) = 2 ^ 14 := by norm_num
        _ ≤ L ^ 14 := pow_le_pow_left₀ (by norm_num) hL2 14
        _ ≤ L ^ (c * c + 3 * c + 39) := pow_le_pow_right₀ (by linarith) (by nlinarith)
    have h1 : (l * L ^ (c + 1)) * 16384 ≤ l * L ^ (c * c + 4 * c + 40) := by
      calc (l * L ^ (c + 1)) * 16384 = l * (L ^ (c + 1) * 16384) := by ring
        _ ≤ l * L ^ (c * c + 4 * c + 40) := mul_le_mul_of_nonneg_left hLe hAlgebraMapNeZero.le
    linarith

theorem qNeLog {ω : TotalDegreeRegularCondition} {S L : ℝ} {Y q : ℕ} [NeZero q] (hS : 40000 ≤ S) (hL2 : 2 ≤ L)
    (hSLImpl : Real.log S ≤ L) (hBallMembership : 100 * L ≤ S) (hHahnSeriesIdentity : (1 : ℝ) ≤ Y) (hLogBound_41 : Real.log Y ≤ L)
    (naturalInProof_66 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y) (hqL : Real.log q ≤ L) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (∀ m ≤ 13, MatrixPosCardBitsData ω S m (fun _ : Unit => Q)) ∧
      (∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q) ∧ (q : ℝ) * S ^ 20 ≤ Q ∧ Real.log Q ≤ 100 * L := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hSqrtBound_2 : Y ≠ 0 := by rintro rfl; norm_num at hHahnSeriesIdentity
  have hs0 : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hsS : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
  have hs2Impl : (⌈S⌉₊ : ℝ) ≤ 2 * S := by linarith [Nat.ceil_lt_add_one hS0]
  have hs1 : (1 : ℝ) ≤ ⌈S⌉₊ := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = q * (8 * (2 * Y) ^ 13 * ⌈S⌉₊ ^ 40) := ⟨_, rfl⟩
  have negYInProof : (Q : ℝ) = q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40) := by rw [hQ]; push_cast; ring
  refine ⟨Q, by rw [hQ]; exact Nat.mul_ne_zero (NeZero.ne q) (Nat.mul_ne_zero
    (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ (by omega))) (pow_ne_zero _ (by omega))), ?_⟩
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hExpEqLogLeIffLeExp : (1 : ℝ) ≤ 2 * Y := by linarith
  have hA : (0 : ℝ) < (2 * Y) ^ 13 := pow_pos (by linarith) 13
  have hB : (0 : ℝ) < (⌈S⌉₊ : ℝ) ^ 40 := pow_pos (by linarith) 40
  have hPowEqLeTrans_61 := one_le_pow₀ (n := 13) hExpEqLogLeIffLeExp
  have hOneLePowIdentity_3 := one_le_pow₀ (n := 40) hs1
  have hM1 : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40 := by nlinarith
  have hMStrictBound := mul_le_mul_of_nonneg_right hq1Impl (by linarith : (0 : ℝ) ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)
  have hAB := mul_pos hA hB
  have hValueNonneg_28 : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 40 :=
    (pow_le_pow_left₀ hS0 hsS 20).trans (pow_le_pow_right₀ hs1 (by norm_num))
  have hLamEqPowLePowRight : S ^ 40 ≤ (⌈S⌉₊ : ℝ) ^ 40 := pow_le_pow_left₀ hS0 hsS 40
  have hLogLePow_12 : Real.log (q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)) ≤ 100 * L := by
    have h8Impl : Real.log 8 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have logInProof_161 : Real.log (2 * Y) ≤ 1 + L := by
      rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < Y).ne']
      linarith
    have hslImpl : Real.log (⌈S⌉₊ : ℝ) ≤ 1 + L := by
      have := Real.log_le_log (by linarith) hs2Impl
      rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < S).ne'] at this
      linarith
    rw [Real.log_mul (by linarith : (0 : ℝ) < q).ne' (by linarith : (0 : ℝ) < 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40).ne',
      Real.log_mul (mul_pos (by norm_num) hA).ne' hB.ne', Real.log_mul (by norm_num) hA.ne', Real.log_pow,
      Real.log_pow]
    push_cast
    linarith
  refine ⟨fun m hm => ?_, fun P hP => ?_, ?_, by rw [negYInProof]; exact hLogLePow_12⟩
  · unfold MatrixPosCardBitsData
    intro α
    dsimp only
    rw [negYInProof]
    refine ⟨by linarith, fun P hP => ?_⟩
    have h1 : ((P : ℕ) : ℝ) ^ m ≤ (2 * Y) ^ 13 :=
      (pow_le_pow_left₀ (by positivity) (naturalInProof_66 P hP) m).trans (pow_le_pow_right₀ hExpEqLogLeIffLeExp hm)
    have h2 := mul_le_mul h1 hValueNonneg_28 (pow_nonneg hS0 20) hA.le
    linarith
  · have h1 : ((P : ℕ) : ℝ) ≤ (2 * Y) ^ 13 := (naturalInProof_66 P hP).trans (le_self_pow₀ hExpEqLogLeIffLeExp (by norm_num))
    have h2 := mul_le_mul h1 hLamEqPowLePowRight (pow_nonneg hS0 40) hA.le
    rw [negYInProof, pow_one]
    linarith
  · rw [negYInProof]
    have h8Impl : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 := by linarith
    have hX : S ^ 20 ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40 := by
      nlinarith [mul_le_mul_of_nonneg_right h8Impl hB.le]
    exact mul_le_mul_of_nonneg_left hX (by linarith)

end ZeroFreeHalfPlane

