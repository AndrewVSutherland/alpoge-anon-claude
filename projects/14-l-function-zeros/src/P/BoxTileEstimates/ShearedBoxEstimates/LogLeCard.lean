module
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.PowLeLog
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.CardPiLeLogIffExpLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem coefficientNormLeTrans_2 {c c' : ℕ} (hcc : c ≤ c') {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hT : (100 : ℝ) ≤ sc.T)
    (logInProof_149 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl rInProof_4 σ : Type} [Fintype σ] {e : InjectiveElimCondition Pl rInProof_4 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : PrimePrimeLogPosTilesData c' sc g e st m l L q₀ N Q H) :
    PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have isPreconnectedInProof_12 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ coefficientNormInProof hcc
  have hCStrictBound : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ logInProof_149 hcc
  refine { h with posCardLe := fun α => ?_, hLe_4 := fun α => ?_, hPowBound_17 := fun α => ?_, tilesInProof := fun π => ?_ }
  · have h1 := h.posCardLe α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.hLe_4 α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.hPowBound_17 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.tilesInProof π
    have hH : 0 ≤ H := le_trans zero_le_one h.oneBound_4
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

theorem lamBound_14 {c : ℕ} (hc : 1 ≤ c) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hR : ParWidthFactorialBoundTestData c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (logInProof_149 : Real.log (g.β * sc.T) ≤ Θ) (logInProof_151 : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBound_2
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
    linarith
  have hBaseIdentity_4 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨hTBound_2, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.logLe_2
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.oneLeLog_8
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have hG1Impl : (1 : ℝ) ≤ sc.G := le_trans coefficientNormInProof sc.maxBound
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hG1Impl) coefficientNormInProof
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

theorem powBoundInProof_383 {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

theorem matrixLePow_26 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (f C : w.A.M.F) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * conePairing f C - a ^ 2 * radius C ^ 2 ≤ radius f ^ 2 := by
  have h1 : conePairing f C ≤ radius f * radius C := le_trans (le_abs_self _) (matrixLeMul f C)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * a)
  nlinarith [sq_nonneg (radius f - a * radius C)]

theorem distBound_74 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (x y : w.A.M.F) : radius x ≤ radius y + dist x y := by
  have h1 := integrableOnEqIoi x y
  have h2 := (abs_le.1 (matrixLeMul x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := valueNonneg x
  have h5 := valueNonneg y
  nlinarith [sq_nonneg (radius x - radius y - dist x y), sq_nonneg (radius x - radius y + dist x y)]

theorem logLeCard_2 {σ : Type} [Fintype σ] [DecidableEq σ] (N : σ → ℕ) [∀ α, NeZero (N α)] {Θ : ℝ}
    (hN : ∀ α, Real.log (N α) ≤ Θ) : Real.log (Fintype.card (BoxShearEstimates.Box N)) ≤ Fintype.card σ * Θ := by
  have hc : (Fintype.card (BoxShearEstimates.Box N) : ℝ) = ∏ α, (N α : ℝ) := by
    simp [BoxShearEstimates.Box, Fintype.card_pi, ZMod.card]
  rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  calc ∑ α, Real.log (N α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hN α
    _ = Fintype.card σ * Θ := by simp

end ArtinLSeries.BoxTileEstimates.CardPiLeLogIffExpLeTheory
