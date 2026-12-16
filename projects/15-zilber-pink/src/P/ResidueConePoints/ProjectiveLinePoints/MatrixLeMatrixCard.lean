module

public import P.ResidueConePoints.ProjectiveLinePoints.Matrix
public import P.ResidueConePoints.ProjectiveLinePoints.OnePointInfty
public import P.ResidueConePoints.CoordinateUpdates.InrOnePoint
public import P.ResidueConePoints.ProjectiveLinePoints.InrZMOD
public import P.ResidueConePoints.ProjectiveLinePoints.RangeEqRangeIoi
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes
public import P.RationalPointApproximation.RationalPointSteps.DistBound2
public import P.ResidueConePoints.ProjectiveLinePoints.OnePoint2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms
variable (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 lo hi isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ) (c : Fin k → ℤ) (D : BinaryForms.Data w.A.M k)

private theorem matrixBound_177 {T matrixInProof_20 lo : ℝ} (hT : 100 ≤ T) (hMatrixBound_4 : 100 ≤ matrixInProof_20) (hlo : 1 ≤ lo)
    (hLoLeMatrix : lo ≤ matrixInProof_20) {Γ : Type} {Y : MixedSampleSpace → Γ} (hY : Loc Y) (hH : ArithmeticProofFramework.ResidueGeometry.H Y ≤ 2 * T) :
    ∃ x' : w.A.M.F, w.A.IsFiniteStepGenerated x' ∧ IsIntegerStepWithin x' (matrixInProof_105 matrixInProof_20 T) ∧
      dist x' (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry Y) ≤ 3 ∧ w.d.D x' ≤ 2000 * matrixInProof_20 * (2 * T + 1) ∧
      radius x' ≤ matrixInProof_20 * √(2 * T) + 3 ∧ ∀ P, dist (w.A.reduceFiltration P x') (lo.toNNReal • entropyFiltration (w.A.res P) Y) ≤ 3 := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hs2Impl : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith
  have hHImpl : ArithmeticProofFramework.ResidueGeometry.H Y ≤ √(2 * T) ^ 2 := by rw [hs2Impl]; exact hH
  have hMain : 0 < √(2 * T) * lo := by positivity
  have differentiableOnEqExp : Real.log (√(2 * T) * lo) ≤ √(2 * T) * lo - 1 := Real.log_le_sub_one_of_pos hMain
  have hceil : matrixInProof_20 ^ 2 * T ^ 2 ≤ (matrixInProof_105 matrixInProof_20 T : ℝ) := Nat.le_ceil _
  have hR₀ : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) + 3 ≤ (matrixInProof_105 matrixInProof_20 T : ℝ) := by
    have h1 : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) ≤ lo * 20 * √(2 * T) * (√(2 * T) * lo) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      positivity
    have h2 : lo * 20 * √(2 * T) * (√(2 * T) * lo) = 40 * lo ^ 2 * T := by nlinarith
    have h3 : lo ^ 2 ≤ matrixInProof_20 ^ 2 := by nlinarith
    have h4 : 40 * matrixInProof_20 ^ 2 * T + 3 ≤ matrixInProof_20 ^ 2 * T ^ 2 := by
      have hTT : 40 * T + 1 ≤ T ^ 2 := by nlinarith
      have hB2 : 3 ≤ matrixInProof_20 ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hTT (sq_nonneg matrixInProof_20)
      nlinarith
    nlinarith
  obtain ⟨y, hyf, hyI, hyDImpl, distInProof_13, hyP⟩ :=
    distBound_46 (A := w.A) (d := w.d) w.bGt hY hσ hHImpl hlo hR₀
  have hLoNonneg_2 : (lo.toNNReal : ℝ) = lo := Real.coe_toNNReal _ (by linarith)
  refine ⟨y, hyf, hyI, distInProof_13, ?_, ?_, hyP⟩
  · have hsTImpl : √(2 * T) + 1 ≤ 2 * T := by nlinarith
    have : lo * √(2 * T) + lo + 1 ≤ matrixInProof_20 * (2 * T + 1) := by nlinarith
    nlinarith
  · have hn : radius (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry Y) ≤ matrixInProof_20 * √(2 * T) := by
      rw [RadialMetricAction.valuationIdentity_3, hLoNonneg_2]
      have hF : radius (entropyFiltration w.A.toGaussianGeometry Y) ^ 2 = ArithmeticProofFramework.ResidueGeometry.H Y := radius_sq_entropyFiltration_eq_entropy hY
      have hF0 : 0 ≤ radius (entropyFiltration w.A.toGaussianGeometry Y) := RadialMetricAction.valueNonneg _
      have hFs : radius (entropyFiltration w.A.toGaussianGeometry Y) ≤ √(2 * T) := by
        rw [← Real.sqrt_sq hF0]
        exact Real.sqrt_le_sqrt (by rw [hF]; exact hH)
      exact mul_le_mul hLoLeMatrix hFs hF0 (by linarith)
    have htriImpl := dist_triangle y (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry Y) 0
    simp only [radius] at htriImpl hn ⊢
    linarith

private theorem logIdentity_27 {m : ℕ} (TrdegOverCondition : BinaryForms.Data w.A.M m) (cs : Fin m → ℤ) (hg : ∀ v, TrdegOverCondition.g v = zMod_9 (cs v))
    (hfin : ∀ v, w.A.IsFiniteStepGenerated (TrdegOverCondition.z v)) {T : ℝ} (differentiableOnEqExp : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData w.A m, E.toData = TrdegOverCondition ∧ (∀ v, E.existsIsUnitFactorial v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let existsIsUnitFactorial : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let CoeffWeightedHomogeneousComponent : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData.mk TrdegOverCondition existsIsUnitFactorial ?_ ?_ hfin CoeffWeightedHomogeneousComponent ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [existsIsUnitFactorial, zMod_9, intMatrixCast]
  · intro v
    simp [existsIsUnitFactorial, Matrix.det_fin_two]
  · intro v
    unfold maxEntryNatAbs
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have hvImpl : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [existsIsUnitFactorial] <;> omega
  · simp [CoeffWeightedHomogeneousComponent]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | hNeInProof
    · rw [h0, Finset.sup_empty]
      simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
      positivity
    · obtain ⟨v, -, hvImpl⟩ := Finset.exists_mem_eq_sup _ hNeInProof (fun v => (cs v).natAbs)
      rw [hvImpl]
      have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs]
        ring
      rw [h1]
      exact differentiableOnEqExp v

private theorem logBound_320 {m k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData w.A m) (hm : m ≤ k + 1) {R B T : ℝ} {ω : TotalDegreeRegularCondition}
    (hT : 100 ≤ T) (hR1 : 1 ≤ R) (hValueEqZero_16 : ∀ v, (E.R v : ℝ) ≤ R) (hDv : ∀ v, w.d.D (E.z v) ≤ B + 2000 * R * (2 * T + 1))
    (hB : 0 ≤ B) (hH : 1 ≤ E.H) (logInProof_157 : Real.log E.H ≤ T ^ 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) : 2 * logInProof_19 w.d E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = R + B + T + 100 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * Y := ⟨_, rfl⟩
  rw [← hY, ← hX] at hΛ
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hDivDivEqMulDiv : 100 ≤ Y := by linarith
  have hYX : Y ≤ X := by rw [hX]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hHcs_2 : 100 ≤ X := by linarith
  have hXPos : 0 < X := by linarith
  have hm' : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hm
  have realInProof_48 : (k : ℝ) + 1 ≤ X := by
    calc (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      _ ≤ ((k : ℝ) + 2) * Y := le_mul_of_one_le_right (by linarith) (by linarith)
      _ = X := hX.symm
  have dirInProof_9 : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have hSumIdentity_19 : (E.sumR : ℝ) = ∑ v, (E.R v : ℝ) := by
    simp [BinaryForms.Data.sumR]
  have hCardLeR : (E.sumR : ℝ) ≤ X := by
    calc (E.sumR : ℝ) = ∑ v, (E.R v : ℝ) := hSumIdentity_19
      _ ≤ ∑ _v : Fin m, R := Finset.sum_le_sum fun v _ => hValueEqZero_16 v
      _ = m * R := by simp
      _ ≤ ((k : ℝ) + 1) * Y := mul_le_mul hm' (by linarith) (by linarith) (by linarith)
      _ ≤ ((k : ℝ) + 2) * Y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = X := hX.symm
  have hc0 : 0 ≤ B + 2000 * R * (2 * T + 1) := by positivity
  have hcY : B + 2000 * R * (2 * T + 1) ≤ Y ^ 4 := by
    have hTY : 2 * T + 1 ≤ 3 * Y := by linarith
    have h1 : 2000 * R * (2 * T + 1) ≤ 2000 * Y * (3 * Y) :=
      mul_le_mul (by linarith) hTY (by linarith) (by positivity)
    have h3 : (10000 : ℝ) ≤ Y ^ 2 := by
      calc (10000 : ℝ) = 100 ^ 2 := by norm_num
        _ ≤ Y ^ 2 := pow_le_pow_left₀ (by norm_num) hDivDivEqMulDiv 2
    have ecInProof_3 : Y ≤ Y ^ 2 := by rw [_root_.sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
    have h5 : 10000 * Y ^ 2 ≤ Y ^ 4 := by
      have h2 : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
      rw [h2]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have h6Impl : 2000 * Y * (3 * Y) = 6000 * Y ^ 2 := by ring
    linarith
  have hDEqRange : ∑ v, w.d.D (E.z v) ≤ X ^ 5 := by
    calc ∑ v, w.d.D (E.z v) ≤ ∑ _v : Fin m, (B + 2000 * R * (2 * T + 1)) :=
          Finset.sum_le_sum fun v _ => hDv v
      _ = m * (B + 2000 * R * (2 * T + 1)) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ X * Y ^ 4 := mul_le_mul (hm'.trans realInProof_48) hcY hc0 (by linarith)
      _ ≤ X * X ^ 4 := by gcongr
      _ = X ^ 5 := by ring
  have ecInProof_2 : 100 * X ≤ X ^ 2 := by rw [_root_.sq]; exact mul_le_mul_of_nonneg_right hHcs_2 hXPos.le
  have hLogBound_53 : 2000 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ 2000 * (E.sumR : ℝ) ^ 2 * (2 * X ^ 2) := by
    rcases Nat.eq_zero_or_pos E.sumR with h0 | hpos
    · simp [h0]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : (1 : ℝ) ≤ E.sumR := by exact_mod_cast hpos
      have hHImpl : (1 : ℝ) ≤ E.H := by exact_mod_cast hH
      rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by linarith)),
        Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
      have l2Impl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have lR := Real.log_le_sub_one_of_pos (show (0 : ℝ) < E.sumR by linarith)
      have hT2Impl : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have hinner : ∑ v, w.d.D (E.z v) + 2000 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ X ^ 6 := by
    have hDistEqBy_2 : (E.sumR : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ dirInProof_9 hCardLeR 2
    have h4 : 2000 * (E.sumR : ℝ) ^ 2 * (2 * X ^ 2) ≤ 4000 * X ^ 4 := by
      calc 2000 * (E.sumR : ℝ) ^ 2 * (2 * X ^ 2) = 4000 * ((E.sumR : ℝ) ^ 2 * X ^ 2) := by ring
        _ ≤ 4000 * (X ^ 2 * X ^ 2) := by gcongr
        _ = 4000 * X ^ 4 := by ring
    have h6Impl : X ^ 5 + 4000 * X ^ 4 ≤ X ^ 6 := by
      have h7 : X + 4000 ≤ X ^ 2 := by linarith
      calc X ^ 5 + 4000 * X ^ 4 = X ^ 4 * (X + 4000) := by ring
        _ ≤ X ^ 4 * X ^ 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = X ^ 6 := by ring
    linarith
  have hexc : logInProof_19 w.d E ≤ 2 * X ^ 7 := by
    unfold logInProof_19
    calc 2 * (E.sumR : ℝ) * (∑ v, w.d.D (E.z v) + 2000 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR))
        ≤ 2 * (E.sumR : ℝ) * X ^ 6 := by gcongr
      _ ≤ 2 * X * X ^ 6 := by gcongr
      _ = 2 * X ^ 7 := by ring
  have hPowIdentity_255 : 0 < X ^ 80 := by positivity
  have hLtOfLtOfLeIdentity_4 : 0 < ω.Λ := lt_of_lt_of_le hPowIdentity_255 hΛ
  rw [div_le_iff₀ hLtOfLtOfLeIdentity_4]
  have hLamIdentity_6 : 16 ≤ X ^ 73 := by
    calc (16 : ℝ) ≤ X := by linarith
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 73 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowEqPowLtOne_2 : 0 ≤ X ^ 7 := by positivity
  have expInProof_148 : X ^ 7 * 16 ≤ X ^ 80 := by
    calc X ^ 7 * 16 ≤ X ^ 7 * X ^ 73 := mul_le_mul_of_nonneg_left hLamIdentity_6 hPowEqPowLtOne_2
      _ = X ^ 80 := by ring
  linarith

attribute [-instance] ArithmeticProofFramework.Ultralimits.instFactPrimeValNat_p ArithmeticProofFramework.Ultralimits.instNeZeroNatHPowValPrime_p

theorem matrixLeMatrixCard (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, MeasurableCondition n (b α))
    (hMatrixBound_4 : 100 ≤ matrixInProof_20) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20) (he₁ : e₁ ≤ matrixInProof_20)
    (hMatrixLeR : matrixInProof_20 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < isLocalHomInProof_8)
    (realInProof_4 : ∀ P ∈ ω.S, isLocalHomInProof_8 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20) (hV : ∀ α, Loc (V α))
    (submoduleZMod_7 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V)
    (hτ : 0 ≤ τ) (hLe_10 : τ ≤ matrixInProof_981) (hCardBound_5 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * matrixInProof_981 ≤ 1 / 2)
    (hc : Function.Injective c) (differentiableOnEqExp : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hInjectiveGt : ω.EvalGtNcardCondition ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = zMod_9 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hlab : ∀ v, ω.EvalGtNcardCondition ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V →
      dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [Fintype carrierInProof_14] (X : MixedSampleSpace → ZMod N) (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14)
    (hNormLeT : IsUniformLocal fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (cardInProof_129 : (Fintype.card carrierInProof_13 : ℝ) ≤ Real.exp T) (cardInProof_131 : (Fintype.card carrierInProof_14 : ℝ) ≤ Real.exp T) (hEqInProof_39 : V none = lieLeNorm X)
    (locInl : ∀ a, IsDeterminedBy (V (some (.inl a))) T₀) (hV₁ : ∀ b', IsDeterminedBy (V (some (.inr b'))) T₁) (v' : ℤ) (logInProof_174 : Real.log (1 + |(v' : ℝ)|) ≤ T ^ 2)
    (hv' : ω.EvalGtNcardCondition ε fun P => ∀ v, (c v : ZMod P) ≠ (v' : ZMod P))
    (hInrGt_2 : eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ lieLeNorm X ω + v' * V (some (.inr j)) ω) ≤ matrixInProof_981) :
    ∃ x' : w.A.M.F, w.A.IsFiniteStepGenerated x' ∧ IsIntegerStepWithin x' (matrixInProof_105 matrixInProof_20 T) ∧
      dist x' (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry
        (fun ω => (mvPolynomialPolynomial_2 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) ≤ 3 ∧
      radius x' ^ 2 ≤ matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ Dv : BinaryForms.Data w.A.M (k + 1), (∀ v : Fin k, Dv.g v.castSucc = D.g v) →
        (∀ v : Fin k, Dv.z v.castSucc = D.z v) → (∀ v : Fin k, Dv.R v.castSucc = D.R v) →
        Dv.g (Fin.last k) = zMod_9 v' → Dv.z (Fin.last k) = x' → Dv.R (Fin.last k) = matrixInProof_105 matrixInProof_20 T →
        2 * k * lo * (rangeIoi_2 n (b none) + rangeIoi_3 n (fun a : σ₀ => b (some (.inl a)))) -
            matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          radius (Dv.saturatedFiltration.fiber (0, 1)) ^ 2 - radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 := by
  classical
  generalize hBoundedDegreeIdentity : ((k : ℝ) + 2) * (R + B + T + 100) = submoduleExpIdentity_31 at hΛ
  set Y : MixedSampleSpace → ZMod N × carrierInProof_13 := fun ω => (mvPolynomialPolynomial_2 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω) with hAlgebraMapEqAeval
  obtain ⟨locInProof_69, hAevalEqZero_4⟩ := ExistsFinSuccHNcardTheory.locLeMul (by linarith only [hT]) X T₀ T₁ hNormLeT
    (fun ω => v' * V (some (.inr j)) ω) ((hV _).comp fun t => v' * t) hN cardInProof_129
  obtain ⟨x', hHcs_7, hHcs_8, hHcs_4, hHcs_6, hHcs_10, hHcs_5⟩ :=
    matrixBound_177 w hT hMatrixBound_4 hlo (hlh.trans hhi) locInProof_69 hAevalEqZero_4
  have hMulEqMulLeMul : (5 : ℝ) ≤ (k : ℝ) + 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have hSubMemPow : ε < 1 := by
    by_contra h
    rw [not_lt] at h
    have := mul_le_mul hMulEqMulLeMul h (by norm_num) (by linarith only [hMulEqMulLeMul])
    linarith only [this, hε]
  have he₀ : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (hlab ⟨0, by omega⟩) hSubMemPow
    obtain ⟨E, hE⟩ := submoduleZMod_7 P hP
    exact dist_nonneg.trans (hQ E hE)
  have sqrtLog_7 : radius x' ^ 2 ≤ matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have hsTImpl : √(2 * T) ≤ T := by
      rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
    have hA1 : 1 ≤ matrixInProof_20 * T := by nlinarith only [hT, hMatrixBound_4]
    have h1 : radius x' ≤ matrixInProof_20 * T + 3 := by
      have := mul_le_mul_of_nonneg_left hsTImpl (by linarith only [hMatrixBound_4] : (0 : ℝ) ≤ matrixInProof_20)
      linarith only [hHcs_10, this]
    have h2 : radius x' ^ 2 ≤ (matrixInProof_20 * T + 3) ^ 2 := pow_le_pow_left₀ (valueNonneg x') h1 2
    have hf : 0 ≤ binEntropyBound (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * matrixInProof_981) (3 * T ^ 2) := Real.sqrt_nonneg _
    have hKBound_5 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [this]
    have e1 : (matrixInProof_20 * T) ^ 2 ≤ matrixCard_3 matrixInProof_20 T matrixInProof_981 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
      unfold matrixCard_3
      have hT2Impl : (1 : ℝ) ≤ 10 ^ 4 * T ^ 2 := by nlinarith only [hT]
      have hkf : (1 : ℝ) ≤ 1 + (k : ℝ) ^ 2 * binEntropyBound (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * matrixInProof_981) (3 * T ^ 2) := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2) hf
        linarith only [this]
      have h3 := one_le_mul_of_one_le_of_one_le hT2Impl hkf
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ matrixInProof_20 ^ 2 * T ^ 2)
      have e : (matrixInProof_20 * T) ^ 2 = matrixInProof_20 ^ 2 * T ^ 2 * 1 := by ring
      rw [e]
      refine h4.trans (le_of_eq ?_)
      ring
    have e2 : 6 * (matrixInProof_20 * T) + 9 ≤ 100 * k ^ 2 * (e₁ + 3) * matrixInProof_20 * T := by
      have h5 := mul_le_mul hKBound_5 (by linarith only [he₀] : (3 : ℝ) ≤ e₁ + 3) (by norm_num) (by positivity)
      have h6Impl := mul_le_mul_of_nonneg_right h5 (by linarith only [hA1] : (0 : ℝ) ≤ matrixInProof_20 * T)
      have e : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * matrixInProof_20 * T = 100 * ((k : ℝ) ^ 2 * (e₁ + 3) * (matrixInProof_20 * T)) := by ring
      rw [e]
      linarith only [h6Impl, hA1]
    have h7 : 0 ≤ 10 * matrixInProof_20 ^ 2 * T := by positivity
    have e3Impl : (matrixInProof_20 * T + 3) ^ 2 = (matrixInProof_20 * T) ^ 2 + 6 * (matrixInProof_20 * T) + 9 := by ring
    unfold matrixCard_2
    linarith only [h2, e1, e2, e3Impl, h7]
  refine ⟨x', hHcs_7, hHcs_8, hHcs_4, sqrtLog_7, ?_⟩
  intro Dv hgvImpl hzvImpl hValueEqZero_16 hgl hzlImpl lastInProof_6
  set starLeSum : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) c v' with hcs'
  have hPowIdentity_65 : ∀ v, Dv.g v = zMod_9 (starLeSum v) := fun v =>
    Fin.lastCases (by simp [hcs', hgl]) (fun v => by simp [hcs', hgvImpl, hg]) v
  have hFinitePlace_2 : ∀ v, w.A.IsFiniteStepGenerated (Dv.z v) := fun v =>
    Fin.lastCases (by simpa [hzlImpl] using hHcs_7) (fun v => by simpa [hzvImpl] using hfin v) v
  have hLogEqLogNatCastNonneg : ∀ v, Real.log (1 + |(starLeSum v : ℝ)|) ≤ T ^ 2 := fun v =>
    Fin.lastCases (by simpa [hcs'] using logInProof_174) (fun v => by simpa [hcs'] using differentiableOnEqExp v) v
  have hB0 : 0 ≤ B := (ArakelovDegree.valueNonneg_4 w.d (hfin ⟨0, by omega⟩)).trans (hD _)
  have hMulLeT_2 : matrixInProof_20 ^ 2 ≤ matrixInProof_20 ^ 2 * T ^ 2 :=
    le_mul_of_one_le_right (by positivity) (by nlinarith)
  have hToNNReal_4 : matrixInProof_20 ≤ R := by nlinarith
  have hR1 : 1 ≤ R := by have : 0 ≤ matrixInProof_20 ^ 2 * T ^ 2 := by positivity
                         linarith
  have hPowIdentity_62 : ∀ v, (Dv.R v : ℝ) ≤ R := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [lastInProof_6]
      have := Nat.ceil_lt_add_one (show 0 ≤ matrixInProof_20 ^ 2 * T ^ 2 by positivity)
      unfold matrixInProof_105; linarith
    | cast v => rw [hValueEqZero_16]; exact hR v
  have hWittVectorEqUnitSpec : ∀ v, w.d.D (Dv.z v) ≤ B + 2000 * R * (2 * T + 1) := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [hzlImpl]
      have : 2000 * matrixInProof_20 * (2 * T + 1) ≤ 2000 * R * (2 * T + 1) := by gcongr
      linarith
    | cast v =>
      rw [hzvImpl]
      have : 0 ≤ 2000 * R * (2 * T + 1) := by positivity
      linarith [hD v]
  obtain ⟨subringInProof_10, hVolumeBound, hSubringLogIdentity_3, hSubringLogIdentity, hSubringLogIdentity_2⟩ := logIdentity_27 w Dv starLeSum hPowIdentity_65 hFinitePlace_2 hLogEqLogNatCastNonneg
  obtain ⟨subalgebraInProof_4, hE0, hSubalgebraLogIdentity, -, -⟩ := logIdentity_27 w D c hg hfin differentiableOnEqExp
  have hexc := logBound_320 w subringInProof_10 le_rfl hT hR1 (fun v => by rw [← hVolumeBound] at hPowIdentity_62; exact hPowIdentity_62 v)
    (fun v => by rw [← hVolumeBound] at hWittVectorEqUnitSpec; exact hWittVectorEqUnitSpec v) hB0 hSubringLogIdentity hSubringLogIdentity_2 (hBoundedDegreeIdentity ▸ hΛ)
  have hct := primesOnePoint w.bGt ω subringInProof_10
  have hBGtIdentity_7 := (primesOnePoint w.bGt ω subalgebraInProof_4).1
  have M2 := TotalDegreeRegularCondition.inductionOnEmptyMem ω Finset.univ (fun _ => ε) (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V →
      dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => hlab v)
  have hDepGtIdentity_2 := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hInjectiveGt M2) hv') hct.2
  obtain ⟨P, hP, ⟨⟨hPc, hRes_6⟩, hMulIdentity_36⟩, hHcs_9⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω hDepGtIdentity_2 (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : ε + (k : ℝ) * ε + ε = ((k : ℝ) + 2) * ε := by ring
    linarith only [hexc, hε, hs])
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hOnePointEqZMod : ∀ u : ℤ, ((u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) ((u : ZMod P) : OnePoint (ZMod P)) :=
    fun u => (WiExistsFinSuccTheory.zModOnePoint P u).symm
  have hInjectiveIdentity_7 : Function.Injective (WiExistsFinSuccTheory.onePoint_8 P c) := fun a a' h => by
    simp only [WiExistsFinSuccTheory.onePoint_8, hOnePointEqZMod] at h
    exact hPc (OnePoint.coe_injective ((ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)).injective h))
  have hOnePointDistinct_3 : ∀ u, WiExistsFinSuccTheory.onePoint_8 P c u ≠ ((v' : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := fun u h => by
    simp only [WiExistsFinSuccTheory.onePoint_8, hOnePointEqZMod] at h
    exact hMulIdentity_36 u (OnePoint.coe_injective ((ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)).injective h))
  have hInjectiveEqBy_6 : Function.Injective (ExistsFinSuccHNcardTheory.onePoint_21 P c v') := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' =>
        simp only [ExistsFinSuccHNcardTheory.onePoint_21, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (hOnePointDistinct_3 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last =>
        simp only [ExistsFinSuccHNcardTheory.onePoint_21, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (hOnePointDistinct_3 u)
      | cast u' => simp only [ExistsFinSuccHNcardTheory.onePoint_21, Fin.lastCases_castSucc] at h; rw [hInjectiveIdentity_7 h]
  have hOnePointIdentity_5 : ∀ v, ExistsFinSuccHNcardTheory.onePoint_21 P c v' v = ((starLeSum v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [ExistsFinSuccHNcardTheory.onePoint_21, hcs']
    | cast u => simp [ExistsFinSuccHNcardTheory.onePoint_21, hcs', WiExistsFinSuccTheory.onePoint_8]
  have hMvPolynomialIdentity_74 : ∀ v, mvPolynomialInProof_32 (subringInProof_10.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (ExistsFinSuccHNcardTheory.onePoint_21 P c v' v)) = 0 := by
    intro v
    rw [hOnePointIdentity_5, hSubringLogIdentity_3]
    simp [mvPolynomialInProof_32, BinaryForms.homogeneousCoords]
  have hPhaseIdentity_2 : ∀ v, mvPolynomialInProof_32 (subalgebraInProof_4.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (WiExistsFinSuccTheory.onePoint_8 P c v)) = 0 := by
    intro v
    rw [hSubalgebraLogIdentity]
    simp [mvPolynomialInProof_32, BinaryForms.homogeneousCoords, WiExistsFinSuccTheory.onePoint_8]
  obtain ⟨E, hE⟩ := submoduleZMod_7 P hP
  refine ExistsFinSuccHNcardTheory.hNcardInProof w j b V c D P hP v' hT (hn P hP) hcard hb hMatrixBound_4 hMatrixBound_2 he₁ hsupp realInProof_4 hint hk
    hMatrixBound hlo hlh hhi hV ⟨E, hE⟩ hτ hLe_10 hCardBound_5 he₀ hPc hMulIdentity_36 (fun v => hRes_6 v (Finset.mem_univ v)) X T₀ T₁ hNormLeT hN
    cardInProof_129 cardInProof_131 hEqInProof_39 locInl hV₁ hInrGt_2 x' (hHcs_5 P) Dv hzvImpl hzlImpl ?_ ?_
  · intro z hz
    have h := hHcs_9 (ExistsFinSuccHNcardTheory.onePoint_21 P c v') hInjectiveEqBy_6 hMvPolynomialIdentity_74 z (fun v => by rw [hz v, ← hVolumeBound]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [BinaryForms.Data.h, hVolumeBound] using h
  · intro z hz
    have h := hBGtIdentity_7 P (WiExistsFinSuccTheory.onePoint_8 P c) hInjectiveIdentity_7 hPhaseIdentity_2 z (fun v => by rw [hz v, ← hE0]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [BinaryForms.Data.h, hE0] using h

end ZeroFreeHalfPlane
