module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleZMod
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisReductionEstimates.UniformModularVariables.ResIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleZModSubmodule
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleEqLog
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.LogLeMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem PiCommSMulCommClassTheory.cardLeMatrix_17 {Y : Type} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] {κ : Type} (s : Finset κ) (a v' M : Y)
    (u : κ → Y) {γ e : ℝ} (hu : ∀ k ∈ s, γ - e ≤ conePairing a (u k)) (hM : boxSum s u ⊞₂ v' = M) :
    s.card * (γ - e) ≤ (radius a ^ 2 + radius M ^ 2) / 2 - conePairing a v' := by
  have h1 : ∑ k ∈ s, (γ - e) ≤ ∑ k ∈ s, conePairing a (u k) := Finset.sum_le_sum hu
  have h2 := matrixBound_2 a s u
  have h3 := matrixBound a (boxSum s u) v'
  rw [hM] at h3
  have h4 : conePairing a M ≤ (radius a ^ 2 + radius M ^ 2) / 2 := by
    have := integrableOnEqIoi a M
    nlinarith [sq_nonneg (dist a M)]
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

theorem PiCommSMulCommClassTheory.submoduleMatrix_149 {Y : Type} [MulAction ↥mixedRenamingGroup Y] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] [IsIsometricSMul ↥mixedRenamingGroup Y]
    [SMulCommClass ↥mixedRenamingGroup ℝ≥0 Y] {Γ : Type} {Z : MixedSampleSpace → Γ} {x y : Y} (hx : ResidueGeometry.IsFixedByStabilizer Z x)
    (hy : ResidueGeometry.IsFixedByStabilizer Z y) : ResidueGeometry.IsFixedByStabilizer Z (x ⊞₂ y) := fun g hg => by rw [isometrySmulLipschitzWithEq, hx g hg, hy g hg]

theorem PiCommSMulCommClassTheory.submoduleMatrix_136 {Y : Type} [MulAction ↥mixedRenamingGroup Y] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] [IsIsometricSMul ↥mixedRenamingGroup Y]
    [SMulCommClass ↥mixedRenamingGroup ℝ≥0 Y] {Γ : Type} {Z : MixedSampleSpace → Γ} {x : Y} (c : ℝ≥0) (hx : ResidueGeometry.IsFixedByStabilizer Z x) :
    ResidueGeometry.IsFixedByStabilizer Z (c • x) := fun g hg => by rw [smul_comm, hx g hg]

theorem PiCommSMulCommClassTheory.submoduleMatrixSpan_5 {Y : Type} [MulAction ↥mixedRenamingGroup Y] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] [IsIsometricSMul ↥mixedRenamingGroup Y]
    [SMulCommClass ↥mixedRenamingGroup ℝ≥0 Y] {Γ : Type} {Z : MixedSampleSpace → Γ} {ι : Type} (s : Finset ι) (u : ι → Y)
    (hu : ∀ i, ResidueGeometry.IsFixedByStabilizer Z (u i)) : ResidueGeometry.IsFixedByStabilizer Z (boxSum s u) := fun g hg => by
  rw [spanIdentity_2]; congr 1; funext i; exact hu i g hg

theorem PiCommSMulCommClassTheory.spanEqZero_5 {K : Type} [Field K] (W : GaussianGeometry K) {ι : Type} (s : Finset ι) (u : ι → W.M.F)
    (hu : ∀ i, (u i).firstMoment = 0) : (boxSum s u).firstMoment = 0 := by
  unfold boxSum
  induction s.toList with
  | nil => simp [L2Filtration.valueEqZero_6]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, L2Filtration.addIdentity, ih, hu, add_zero]

theorem PiCommSMulCommClassTheory.decInProof {Γ Δ : Type} {Y : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) : IsDeterminedBy Y Z :=
  fun ω ω' e => by rw [h, h, e]

theorem PiCommSMulCommClassTheory.cardBound_211 {σ : Type} [Fintype σ] (n : ℕ) (hn : 1 ≤ n) {T SubMembershipMemPtsCondition σ₀ toOverBaseChange κ₁ κ₂ A B G F g0Impl : ℝ}
    (Lv S2Impl evalTaylor_4 : σ → ℝ) (s : σ → ℝ) (hT : 1 / 4 ≤ T) (hValueNonneg_101 : 0 ≤ SubMembershipMemPtsCondition) (hLP : SubMembershipMemPtsCondition ≤ T) 
    (basisInProof_18 : ∀ α, Lv α ≤ T) (hs0 : ∀ α, 0 ≤ s α) (hκ₁ : 0 ≤ κ₁) (hValuationGt : 0 ≤ σ₀)
    (hConstantCoeffEqZero : 0 ≤ toOverBaseChange) (hS2 : ∀ α, S2Impl α ≤ 4 * T) (submoduleZMod_126 : ∀ α, evalTaylor_4 α ≤ κ₂) (hSqrtBound_5 : ∀ α, |evalTaylor_4 α| ≤ 2 * T)
    (hA : A ^ 2 = ∑ α, (S2Impl α + (n : ℝ) ^ 2 * Lv α + 2 * n * evalTaylor_4 α + n * SubMembershipMemPtsCondition))
    (hB : B ≤ √((Fintype.card σ : ℝ) * T))
    (realInProof_78 : (n : ℝ) * (G - (√(Fintype.card σ : ℝ) * (σ₀ + n * toOverBaseChange) * B + A * (√(Fintype.card σ : ℝ) * toOverBaseChange))) ≤
      (A ^ 2 + ∑ α, ((n : ℝ) * SubMembershipMemPtsCondition + (n : ℝ) ^ 2 * Lv α)) / 2 - F)
    (hF : ∑ α, (1 - s α) * (((n : ℝ) - 2) * SubMembershipMemPtsCondition + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤ F) (hg : g0Impl ≤ G) :
    g0Impl ≤ ∑ α, s α * (SubMembershipMemPtsCondition + n * Lv α) +
      (Fintype.card σ : ℝ) * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + toOverBaseChange)) := by
  set C : ℝ := (Fintype.card σ : ℝ) with hCdef
  have hC0Impl : 0 ≤ C := by positivity
  have hT0Impl : 0 ≤ T := by linarith
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : (A ^ 2 + ∑ α, ((n : ℝ) * SubMembershipMemPtsCondition + (n : ℝ) ^ 2 * Lv α)) / 2 -
      ∑ α, (1 - s α) * (((n : ℝ) - 2) * SubMembershipMemPtsCondition + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤
      n * ∑ α, s α * (SubMembershipMemPtsCondition + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
    rw [hA, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    have hCK : n * ∑ α, s α * (SubMembershipMemPtsCondition + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) =
        ∑ α, ((n : ℝ) * (s α * (SubMembershipMemPtsCondition + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hCK]
    refine Finset.sum_le_sum fun α _ => ?_
    have hidImpl : ((n : ℝ) * (s α * (SubMembershipMemPtsCondition + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) -
        ((S2Impl α + (n : ℝ) ^ 2 * Lv α + 2 * n * evalTaylor_4 α + n * SubMembershipMemPtsCondition + (n * SubMembershipMemPtsCondition + (n : ℝ) ^ 2 * Lv α)) / 2 -
          (1 - s α) * (((n : ℝ) - 2) * SubMembershipMemPtsCondition + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁)) =
        2 * (T - SubMembershipMemPtsCondition) + 2 * (s α * SubMembershipMemPtsCondition) + n * (κ₂ - evalTaylor_4 α) + 2 * (n * s α * κ₁) + (2 * T - S2Impl α / 2) := by ring
    have p1 : 0 ≤ s α * SubMembershipMemPtsCondition := mul_nonneg (hs0 α) hValueNonneg_101
    have p2 : 0 ≤ (n : ℝ) * (κ₂ - evalTaylor_4 α) := mul_nonneg hn0Impl.le (sub_nonneg.mpr (submoduleZMod_126 α))
    have p3Impl : 0 ≤ (n : ℝ) * s α * κ₁ := mul_nonneg (mul_nonneg hn0Impl.le (hs0 α)) hκ₁
    linarith [hS2 α]
  have key : G - (√C * (σ₀ + n * toOverBaseChange) * B + A * (√C * toOverBaseChange)) ≤ ∑ α, s α * (SubMembershipMemPtsCondition + n * Lv α) +
      C * (κ₂ + 2 * κ₁ + 4 * T / n) := by
    rw [← mul_le_mul_iff_of_pos_left hn0Impl]
    have h : (n : ℝ) * (∑ α, s α * (SubMembershipMemPtsCondition + n * Lv α) + C * (κ₂ + 2 * κ₁ + 4 * T / n)) =
        n * ∑ α, s α * (SubMembershipMemPtsCondition + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
      field_simp
    rw [h]; linarith
  have hAle : A ≤ (n + 3) * (√C * √T) := by
    have hA2 : A ^ 2 ≤ ((n + 3) * (√C * √T)) ^ 2 := by
      rw [hA, mul_pow, mul_pow, Real.sq_sqrt hC0Impl, Real.sq_sqrt hT0Impl]
      have hCK : ((n : ℝ) + 3) ^ 2 * (C * T) = ∑ _α : σ, ((n : ℝ) + 3) ^ 2 * T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [hCK]
      refine Finset.sum_le_sum fun α _ => ?_
      have hidImpl : ((n : ℝ) + 3) ^ 2 * T - (S2Impl α + (n : ℝ) ^ 2 * Lv α + 2 * n * evalTaylor_4 α + n * SubMembershipMemPtsCondition) =
          (4 * T - S2Impl α) + (n : ℝ) ^ 2 * (T - Lv α) + 2 * n * (2 * T - evalTaylor_4 α) + n * (T - SubMembershipMemPtsCondition) + n * T + 5 * T := by
        ring
      have p1 : 0 ≤ (n : ℝ) ^ 2 * (T - Lv α) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (basisInProof_18 α))
      have p2 : 0 ≤ 2 * (n : ℝ) * (2 * T - evalTaylor_4 α) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (abs_le.mp (hSqrtBound_5 α)).2)
      have p3Impl : 0 ≤ (n : ℝ) * (T - SubMembershipMemPtsCondition) := mul_nonneg hn0Impl.le (sub_nonneg.mpr hLP)
      have primrecGtPair : 0 ≤ (n : ℝ) * T := mul_nonneg hn0Impl.le hT0Impl
      linarith [hS2 α]
    have hb : 0 ≤ (n + 3) * (√C * √T) := by positivity
    nlinarith
  have hr : √T ≤ 2 * T := by
    have h12 : 1 / 2 ≤ √T := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sq_sqrt hT0Impl]
  have hValueNonneg : 0 ≤ √C * (σ₀ + n * toOverBaseChange) := by positivity
  have he : √C * (σ₀ + n * toOverBaseChange) * B + A * (√C * toOverBaseChange) ≤ C * (10 * n * T * (σ₀ + toOverBaseChange)) := by
    have h1 : √C * (σ₀ + n * toOverBaseChange) * B ≤ √C * (σ₀ + n * toOverBaseChange) * (√C * √T) := by
      rw [← Real.sqrt_mul hC0Impl]; exact mul_le_mul_of_nonneg_left hB hValueNonneg
    have h2 : A * (√C * toOverBaseChange) ≤ (n + 3) * (√C * √T) * (√C * toOverBaseChange) :=
      mul_le_mul_of_nonneg_right hAle (by positivity)
    calc √C * (σ₀ + n * toOverBaseChange) * B + A * (√C * toOverBaseChange)
        ≤ √C * (σ₀ + n * toOverBaseChange) * (√C * √T) + (n + 3) * (√C * √T) * (√C * toOverBaseChange) := add_le_add h1 h2
      _ = (√C * √C) * √T * (σ₀ + (2 * n + 3) * toOverBaseChange) := by ring
      _ = C * √T * (σ₀ + (2 * n + 3) * toOverBaseChange) := by rw [Real.mul_self_sqrt hC0Impl]
      _ ≤ C * (2 * T) * (σ₀ + (2 * n + 3) * toOverBaseChange) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC0Impl) (by positivity)
      _ ≤ C * (10 * n * T * (σ₀ + toOverBaseChange)) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC0Impl
        have q1Impl : 0 ≤ T * σ₀ * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg hT0Impl hValuationGt) (sub_nonneg.mpr hn1)
        have q2Impl : 0 ≤ T * toOverBaseChange * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg hT0Impl hConstantCoeffEqZero) (sub_nonneg.mpr hn1)
        have q3Impl : 0 ≤ T * σ₀ := mul_nonneg hT0Impl hValuationGt
        nlinarith
  have hsplit : C * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + toOverBaseChange)) =
      C * (κ₂ + 2 * κ₁ + 4 * T / n) + C * (10 * n * T * (σ₀ + toOverBaseChange)) := by ring
  rw [hsplit]
  linarith

variable (w : PairMemDomUpperData)

theorem matrixLeLog_3 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]
    (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (MixedSampleSpace → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, IsUniformLocal X → (S α X).firstMoment = 0) {X : ∀ α, MixedSampleSpace → ZMod (q α)} (hX : IsUniformLocal fun ω α => X α ω)
    (P : Nat.Primes) (siImpl : σ → ℝ≥0) (hsi : ∀ α, siImpl α ≤ 1) (n : ℕ) (hn : 1 ≤ n) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (hLe_55 : τ ≤ 1 / 4)
    (hnorm : ∀ α, radius (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : MixedSampleSpace → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (mvPolynomialPolynomial_2 (X α) (κ ∘ Z)) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) (S α (X α) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : MixedSampleSpace → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ conePairing (S α (X α)) (entropyFiltration w.A.toGaussianGeometry Z))
    (submoduleZMod_126 : ∀ α, conePairing (S α (X α)) (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) ≤ κ₂) :
    conePairing (w.A.reduceFiltration P (boxSum Finset.univ (fun α => S α (X α)) ⊞₂
          (n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)))
             (boxSum Finset.univ fun α => siImpl α • entropyFiltration (w.A.res P)
               (pairVariables (submoduleInProof_2 (P : ℕ) (lieLeNorm (X α))) (submoduleZMod_21 (Ω α) (v α) (X α)))) ≤
      ∑ α, (siImpl α : ℝ) * (Real.log P + n * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + 2 * binEntropyBound (2 * τ) T)) := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp [boxSum, Finset.univ_eq_empty]
  have hPz : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  obtain ⟨hXLeExp, hXI⟩ := iffCardSubmoduleIndep.mp hX
  obtain ⟨submoduleInProof_3, hIsUnitEqBy, indepInProof_42⟩ := isRatLeSqrt (Fin n → σ → ZMod (P : ℕ)) hX.1
  have indepInProof_38 : Indep (fun ω α => X α ω) submoduleInProof_3 := indepInProof_42.symm
  have hSubmoduleEqIndepIff : IsUniformLocal (pairVariables (fun ω α => X α ω) submoduleInProof_3) := indepIff.mpr ⟨hX, hIsUnitEqBy, indepInProof_38⟩
  have hK : ∃ a : AlgebraicClosureZMod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosureZMod P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have hq1Impl : ∀ α, (1 : ℝ) ≤ (q α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have hv1 : ∀ α, (1 : ℝ) ≤ (v α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (v α))
  have polynomialAeval_26 : ∀ α, (v α : ℝ) ≤ q α := by
    intro α
    have mvPowerSeriesPderiv : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ mvPowerSeriesPderiv
    exact_mod_cast this
  have hLP : Real.log P ≤ T :=
    le_trans (Real.log_le_log (by linarith) (by nlinarith [hq1Impl α₀])) (hT α₀)
  have basisInProof_18 : ∀ α, Real.log (v α) ≤ T := fun α =>
    le_trans (Real.log_le_log (by linarith [hv1 α]) (by nlinarith [polynomialAeval_26 α, hv1 α])) (hT α)
  have hValueNonneg_101 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_61 : ∀ α, 0 ≤ Real.log (v α) := fun α => Real.log_nonneg (hv1 α)
  have hScEqLeTrans_3 : 1 / 4 ≤ T := by
    have h2 : Real.log 2 ≤ Real.log ((P : ℕ) * q α₀) :=
      Real.log_le_log (by norm_num) (by nlinarith [hq1Impl α₀])
    linarith [Real.log_two_gt_d9, hT α₀]
  have hT0Impl : 0 ≤ T := by linarith
  have hLc : Loc (fun _ : MixedSampleSpace => ()) := (hXLeExp α₀).1.comp (fun _ => ())
  have hκ₁ : 0 ≤ κ₁ := by
    have h := hpos α₀ Unit (fun _ => ()) hLc (by
      have := logBound_3 (Γ := Unit) hLc
      simp at this; linarith)
    rw [valueEqZero_20, matrixEqZero] at h; linarith
  have hIndepEqMono_18 : ∀ α, Indep (X α) submoduleInProof_3 := fun α => indepInProof_38.mono (fun _ _ h => congrFun h α) (fun _ _ h => h)
  have hValuationGt : 0 ≤ σ₀ := by
    have h := hshift α₀ Unit (fun _ => ()) (fun _ => 0) ((hIndepEqMono_18 α₀).mono (fun _ _ h => h) (fun _ _ _ => rfl))
      hLc (by
        have := logBound_3 (Γ := Unit) hLc
        simp at this; nlinarith [hValueNonneg_101])
      (fun _ => ⟨le_refl _, by exact_mod_cast P.2.pos⟩)
    exact le_trans dist_nonneg h
  set submoduleZModEqCol : MixedSampleSpace → ∀ α, ZMod (q α) := fun ω α => X α ω with submoduleZMod_141
  set y := boxSum Finset.univ (fun α => S α (X α)) ⊞₂
    (n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω) with hydef
  have hVMemL : Loc (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω) :=
    Loc.productSubmodules fun α => (hXLeExp α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
  have hSubmoduleMatrixEqFix : ResidueGeometry.IsFixedByStabilizer submoduleZModEqCol y := by
    refine PiCommSMulCommClassTheory.submoduleMatrix_149 (PiCommSMulCommClassTheory.submoduleMatrixSpan_5 _ _ fun α => ?_) (PiCommSMulCommClassTheory.submoduleMatrix_136 _ ?_)
    · exact ((hS α).aevalEqU (hXLeExp α)).mono (PiCommSMulCommClassTheory.decInProof (fun x => x α) fun _ => rfl)
    · exact (submoduleMatrix_3 hVMemL).mono (PiCommSMulCommClassTheory.decInProof (fun x α => (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl)
  have hy0 : y.firstMoment = 0 := by
    have hV0 : (entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)).firstMoment = 0 :=
      (w.A.toGaussianGeometry.normIdentity (setoidKer hVMemL)).1
    rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, PiCommSMulCommClassTheory.spanEqZero_5 w.A.toGaussianGeometry _ _ fun α => hS0 α _ (hXLeExp α), hV0]
    simp
  set detEqFromCols := PiCommSMulCommClassTheory.submoduleZModSubmodule_2 w Ω v S X submoduleInProof_3 with hAddBound_18
  have hreg : y ⊞₂ entropyFiltration w.A.toGaussianGeometry submoduleInProof_3 = boxSum Finset.univ detEqFromCols := PiCommSMulCommClassTheory.zMod_8 w hq S hS hS0 hSubmoduleEqIndepIff
  set ω := boxSum Finset.univ detEqFromCols with expInProof_161
  set v0 := boxSum Finset.univ fun α => siImpl α • entropyFiltration (w.A.res P) (pairVariables (submoduleInProof_2 (P : ℕ) (lieLeNorm (X α))) (submoduleZMod_21 (Ω α) (v α) (X α)))
    with elimInrInr
  set toOverBaseChange := 2 * binEntropyBound (2 * τ) T with hConstantCoeffEqZero
  set C : ℝ := (Fintype.card σ : ℝ) with hCdef
  set δ := √C * (σ₀ + n * toOverBaseChange) with hAddIdentity_8
  have hγ : conePairing (w.A.reduceFiltration P y) v0 ≤ conePairing (w.A.reduceFiltration P ω) v0 := by
    have hr := resIdentity_17 P hSubmoduleMatrixEqFix hy0 indepInProof_38 hIsUnitEqBy.1 1
    rw [one_smul, one_smul, hreg] at hr
    rw [hr, matrixIdentity (w.A.reduceFiltration P y ⊞₂ _), matrixIdentity (w.A.reduceFiltration P y)]
    have h1 := matrixBound v0 (w.A.reduceFiltration P y) (entropyFiltration (w.A.res P) submoduleInProof_3)
    have h2 : 0 ≤ conePairing v0 (entropyFiltration (w.A.res P) submoduleInProof_3) := by
      rw [matrixIdentity]
      refine le_trans ?_ (matrixBound_2 (entropyFiltration (w.A.res P) submoduleInProof_3) Finset.univ _)
      refine Finset.sum_nonneg fun α _ => ?_
      rw [matrixIdentity_2, (entropyFiltration_pair_and_orthogonal_of_indep (Z' := pairVariables (submoduleInProof_2 (P : ℕ) (lieLeNorm (X α))) (submoduleZMod_21 (Ω α) (v α) (X α))) (indepInProof_38.symm.mono (fun _ _ h => h) (PiCommSMulCommClassTheory.decInProof
        (fun x => Prod.mk ((((x α).val : ℕ) : ℤ) : ZMod (P : ℕ)) (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl))).2]
      simp
    linarith
  choose g hg using fun k : Fin n => locEqSubmodule hX indepInProof_38 k
  set u : Fin n → (w.A.res P).M.F := fun k => boxSum Finset.univ fun α =>
    siImpl α • entropyFiltration (w.A.res P) (pairVariables (submoduleElimZMod (P : ℕ) n Ω v X submoduleInProof_3 (.inl (k, α))) (submoduleElimZMod (P : ℕ) n Ω v X submoduleInProof_3 (.inr α)))
    with hudef
  have homogeneousComponentMemMove : ∀ k, dist (g k • ω) ω ≤ δ := fun k =>
    PiCommSMulCommClassTheory.distLeCard_16 w hq S hS hS0 P hSubmoduleEqIndepIff hT hτ hLe_55 hshift k (g k) (hg k)
  have hMulEqRes : radius v0 ≤ √(C * T) := PiCommSMulCommClassTheory.spanLeCard_6 (w.A.res P) hK hq hX P siImpl hsi hT
  have hDistIdentity_20 : ∀ k, dist (g k • v0) (u k) ≤ √C * toOverBaseChange := fun k =>
    PiCommSMulCommClassTheory.distLeCard_19 (w.A.res P) hK hq P hSubmoduleEqIndepIff siImpl hsi hT hτ hLe_55 k (g k) (hg k)
  have hgn : ∀ k, radius (g k • v0) = radius v0 := fun k => by
    have h := matrixIdentity_11 (g k) v0 v0
    rw [matrixEqPow, matrixEqPow] at h
    exact (sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).mp h
  have hValueNonneg : 0 ≤ δ := le_trans dist_nonneg (homogeneousComponentMemMove ⟨0, hn⟩)
  have hu : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      conePairing (w.A.reduceFiltration P ω) v0 - (δ * radius v0 + radius ω * (√C * toOverBaseChange)) ≤ conePairing (w.A.reduceFiltration P ω) (u k) := by
    intro k _
    have e1 : conePairing (w.A.reduceFiltration P ω) v0 = conePairing (w.A.reduceFiltration P (g k • ω)) (g k • v0) := by
      rw [resIdentity_7, matrixIdentity_11]
    have e2 := matrixLeDist (g k • v0) (w.A.reduceFiltration P (g k • ω)) (w.A.reduceFiltration P ω)
    have e3Impl : dist (w.A.reduceFiltration P (g k • ω)) (w.A.reduceFiltration P ω) ≤ δ := le_trans (w.distBound_9 P _ _) (homogeneousComponentMemMove k)
    have e4 := matrixLeDist (w.A.reduceFiltration P ω) (g k • v0) (u k)
    rw [ArithmeticGaussianGeometry.resIdentity_3] at e4
    rw [matrixIdentity (g k • v0), matrixIdentity (g k • v0), hgn] at e2
    have h5 : radius v0 * dist (w.A.reduceFiltration P (g k • ω)) (w.A.reduceFiltration P ω) ≤ δ * radius v0 := by
      rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left e3Impl (valueNonneg _)
    have h6Impl : radius ω * dist (g k • v0) (u k) ≤ radius ω * (√C * toOverBaseChange) :=
      mul_le_mul_of_nonneg_left (hDistIdentity_20 k) (valueNonneg _)
    linarith
  have hM := PiCommSMulCommClassTheory.spanEqSubmodule (w.A.res P) hK hq hSubmoduleEqIndepIff siImpl hsi
  have hMaxEqMaxLe := PiCommSMulCommClassTheory.submoduleEqLog (w.A.res P) hK hq (X := X) (P := (P : ℕ)) hSubmoduleEqIndepIff
  have hv' := PiCommSMulCommClassTheory.logLeMatrix_2 w hq S hS hS0 P hn hSubmoduleEqIndepIff siImpl hsi hκ₁ hT hpos
  have hNormEqNormMul := PiCommSMulCommClassTheory.spanEqLog w hq S hS hS0 hSubmoduleEqIndepIff
  have realInProof_78 := PiCommSMulCommClassTheory.cardLeMatrix_17 Finset.univ (w.A.reduceFiltration P ω) _ _ u hu hM
  rw [Finset.card_univ, Fintype.card_fin, ArithmeticGaussianGeometry.resIdentity_3, hMaxEqMaxLe] at realInProof_78
  have hC0Impl : 0 ≤ C := by positivity
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast hn
  have hSMulCommClass : 0 ≤ toOverBaseChange := by rw [hConstantCoeffEqZero, binEntropyBound]; positivity
  have hPowEqLog_3 : radius ω ^ 2 = ∑ α, (radius (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * conePairing (S α (X α)) (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) + n * Real.log P) := hNormEqNormMul
  have hS2 : ∀ α, radius (S α (X α)) ^ 2 ≤ 4 * T := fun α => by
    have h := pow_le_pow_left₀ (valueNonneg (S α (X α))) (hnorm α) 2
    rwa [mul_pow, Real.sq_sqrt hT0Impl, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have hFV : ∀ α, radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) ≤ √T := fun α => by
    have hL : Loc (submoduleZMod_21 (Ω α) (v α) (X α)) :=
      (hXLeExp α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    rw [← Real.sqrt_sq (valueNonneg _), radius_sq_entropyFiltration_eq_entropy hL]
    refine Real.sqrt_le_sqrt (le_trans (logBound_3 hL) ?_)
    rw [ZMod.card]; exact basisInProof_18 α
  have hSV : ∀ α, |conePairing (S α (X α)) (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)))| ≤ 2 * T := fun α => by
    refine le_trans (matrixLeMul _ _) ?_
    calc radius (S α (X α)) * radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)))
        ≤ (2 * √T) * √T := mul_le_mul (hnorm α) (hFV α) (valueNonneg _) (by positivity)
      _ = 2 * T := by rw [mul_assoc, Real.mul_self_sqrt hT0Impl]
  exact PiCommSMulCommClassTheory.cardBound_211 n hn (Lv := fun α => Real.log (v α)) (S2Impl := fun α => radius (S α (X α)) ^ 2)
    (evalTaylor_4 := fun α => conePairing (S α (X α)) (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α)))) (s := fun α => (siImpl α : ℝ))
    hScEqLeTrans_3 hValueNonneg_101 hLP basisInProof_18 (fun α => (siImpl α).2) hκ₁ hValuationGt hSMulCommClass hS2 submoduleZMod_126 hSV hPowEqLog_3 hMulEqRes realInProof_78 hv' hγ

end ZeroFreeHalfPlane
