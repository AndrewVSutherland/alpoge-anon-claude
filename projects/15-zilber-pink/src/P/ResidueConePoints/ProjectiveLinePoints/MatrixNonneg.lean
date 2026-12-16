module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.RationalPointApproximation.FamilyResidueBounds.OnePointLeMax
public import P.IntegralSubmoduleSystems.IntegralModelReduction.DistLeOnePoint2
public import P.ResidueConePoints.ProjectiveLinePoints.ExistsCardMeasurableCondition
public import P.ResidueConePoints.ProjectiveLinePoints.InjectiveNeZMod
public import P.GaloisPrimeEstimates.ParameterInequalities.ErrLePow
public import P.GaloisPrimeEstimates.ParameterInequalities.DistLeMatrix
public import P.RationalPointApproximation.StepIntegrals.LastCases
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.ResidueConePoints.ProjectiveLinePoints.ZModGtElim
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
namespace LeOfPowLePowLeftInvAntiTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

theorem powBoundInProof_574 {t G e M Λ A K R : ℝ} {c' m : ℕ} (ht : 100 ≤ t) (hG : t ≤ G) (he : 0 < e)
    (heImpl : e ≤ 1 / t) (hM : t ≤ M) (hA0Impl : 0 ≤ A) (hA : A ≤ M ^ 2) (hK0 : 0 ≤ K) (hK : K ≤ M ^ 61) (hR0Impl : 0 ≤ R)
    (hR : R ≤ 7 * M ^ 6) (hm : 10 * c' + 670 ≤ m) (realInProof_47 : (G / e) ^ 20 ≤ Λ) (finrankInProof_24 : M ^ (2 * m) ≤ Λ) :
    ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10 ≤ Λ := by
  have hM1 : 1 ≤ M := by linarith
  have hG0Impl : 0 ≤ G := by linarith
  have hP : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => pow_le_pow_right₀ hM1 h
  have hMc : 0 ≤ M ^ (c' + 6) := by positivity
  have hPowEqOneLePow_55 : 1 ≤ M ^ (c' + 6) := one_le_pow₀ hM1
  have hb1 : M ^ 2 ≤ M ^ (c' + 6) := hP (by omega)
  have hb2 : M ^ 6 ≤ M ^ (c' + 6) := hP (by omega)
  have coeffInProof_53 : M ^ c' ≤ M ^ (c' + 6) := hP (by omega)
  have ht2Impl : t ^ 2 + 100 ≤ 2 * M ^ 2 := by nlinarith
  have hS : (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 ≤ 13 * G * M ^ (c' + 6) := by
    have h1 : A * G ≤ G * M ^ (c' + 6) := by
      have := mul_le_mul_of_nonneg_left (hA.trans hb1) hG0Impl
      linarith [mul_comm A G]
    have h2 : R ≤ 7 * G * M ^ (c' + 6) := by nlinarith
    have h3 : M ^ c' ≤ G * M ^ (c' + 6) := by nlinarith
    have h4 : t ^ 2 + 100 ≤ 2 * G * M ^ (c' + 6) := by nlinarith
    nlinarith
  have hK2 : K + 2 ≤ 3 * M ^ 61 := by
    have : 1 ≤ M ^ 61 := one_le_pow₀ hM1
    linarith
  have hPowIdentity_289 : 0 ≤ (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 := by positivity
  have hX : (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) ≤ 39 * G * M ^ (c' + 67) := by
    calc (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)
        ≤ (3 * M ^ 61) * (13 * G * M ^ (c' + 6)) := mul_le_mul hK2 hS hPowIdentity_289 (by positivity)
      _ = 39 * G * M ^ (c' + 67) := by ring
  have hClosedBallMembership : 0 ≤ (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) := by positivity
  have hte : t ≤ 1 / e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left heImpl (by linarith : (0 : ℝ) ≤ t)
    rw [mul_one_div_cancel (by linarith)] at this
    linarith
  have pointsInProof_15 : (39 : ℝ) * G ≤ G / e := by
    rw [div_eq_mul_one_div]
    nlinarith
  have hQ : (39 * G * M ^ (c' + 67)) ^ 10 ≤ (G / e) ^ 10 * M ^ m := by
    calc (39 * G * M ^ (c' + 67)) ^ 10 = (39 * G) ^ 10 * M ^ (10 * c' + 670) := by ring
      _ ≤ (G / e) ^ 10 * M ^ m :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) pointsInProof_15 10) (hP hm) (by positivity) (by positivity)
  have hValueNonneg_23 : 0 ≤ Λ := le_trans (by positivity) realInProof_47
  have hPowEqBy_23 : (G / e) ^ 10 * M ^ m ≤ Λ := by
    have hsq : ((G / e) ^ 10 * M ^ m) ^ 2 ≤ Λ ^ 2 := by
      calc ((G / e) ^ 10 * M ^ m) ^ 2 = (G / e) ^ 20 * M ^ (2 * m) := by ring
        _ ≤ Λ * Λ := mul_le_mul realInProof_47 finrankInProof_24 (by positivity) hValueNonneg_23
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero hValueNonneg_23 hsq
  calc ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10
      ≤ (39 * G * M ^ (c' + 67)) ^ 10 := pow_le_pow_left₀ hClosedBallMembership hX 10
    _ ≤ Λ := hQ.trans hPowEqBy_23

theorem powBoundInProof_267 {t K Λ : ℝ} (ht : 100 ≤ t) (hK0 : 0 ≤ K) (hK : K ≤ t ^ 61) (hΛ : t ^ 187 ≤ Λ) :
    1 / 10 + (K + 1) * ((t ^ 190)⁻¹ + 4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have ht1Impl : 1 ≤ t := by linarith
  have hPowEqOneLePow : 1 ≤ t ^ 61 := one_le_pow₀ ht1Impl
  have hK1 : K + 1 ≤ 2 * t ^ 61 := by linarith
  have hPowEqBy_264 : 10000 ≤ t ^ 129 := by
    have : t ^ 2 ≤ t ^ 129 := pow_le_pow_right₀ ht1Impl (by norm_num)
    nlinarith
  have hPowIdentity_369 : t ^ 190 = t ^ 61 * t ^ 129 := by ring
  have hPowIdentity_297 : 0 < t ^ 190 := by positivity
  have hA : (K + 1) * (t ^ 190)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hPowIdentity_297, hPowIdentity_369]
    nlinarith
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hPowIdentity_325 : 0 ≤ t ^ 185 := by positivity
  have hPowIdentity_364 : t ^ 187 = t ^ 185 * t ^ 2 := by ring
  have toIntegerInProof : (K + 1) ^ 3 ≤ (2 * t ^ 61) ^ 3 := pow_le_pow_left₀ (by linarith) hK1 3
  have hB : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have heq : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) = 4 * (K + 1) ^ 3 * (t ^ 2 + 1) / Λ := by ring
    rw [heq, div_le_iff₀ hValueNonneg_23]
    have ht2Impl : t ^ 2 + 1 ≤ 2 * t ^ 2 := by nlinarith
    have h8Impl : (2 * t ^ 61) ^ 3 = 8 * t ^ 183 := by ring
    have hX : 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 64 * t ^ 185 := by
      calc 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 4 * (8 * t ^ 183) * (2 * t ^ 2) := by
            apply mul_le_mul (by nlinarith) ht2Impl (by positivity) (by positivity)
        _ = 64 * t ^ 185 := by ring
    have httImpl : 10000 ≤ t ^ 2 := by nlinarith
    nlinarith
  nlinarith

theorem mulBoundInProof_225 {t C τ e : ℝ} (ht : 100 ≤ t) (hC0Impl : 0 ≤ C) (hC : C ≤ t) (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ (e / t) ^ 4)
    (he : 0 < e) (heImpl : e ≤ 1 / t) : 8 * C * (τ / 4) ≤ 1 / 2 := by
  have ht0Impl : 0 < t := by linarith
  set s := e / t with hs
  have hs0 : 0 ≤ s := by positivity
  have htsImpl : t * s = e := by rw [hs]; field_simp
  have hinv : 1 / t ≤ 1 / 100 := by
    rw [div_le_div_iff₀ ht0Impl (by norm_num)]; linarith
  have hts' : t * s ≤ 1 / 100 := by linarith
  have hs1 : s ≤ 1 := by
    have : s ≤ t * s := by nlinarith
    linarith
  have hEquivIdentity : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
  have hPowEqMulLeMul : C * τ ≤ t * s ^ 4 := mul_le_mul hC hτ inlInProof_57 ht0Impl.le
  have : t * s ^ 4 = (t * s) * s ^ 3 := by ring
  have h2 : t * s ^ 4 ≤ 1 / 100 := by
    rw [this]
    calc t * s * s ^ 3 ≤ (1 / 100) * 1 := mul_le_mul hts' hEquivIdentity (by positivity) (by norm_num)
      _ = 1 / 100 := by ring
  nlinarith

theorem htsInProof (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) {c' k : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, MeasurableCondition sc.n (a α)) {matrixInProof_19 lo hi : ℝ} {N : ℕ} [NeZero N] {X : MixedSampleSpace → ZMod N}
    {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (AlgebraicNumbersImpl β)] {U : ∀ β, MixedSampleSpace → ZMod (AlgebraicNumbersImpl β)}
    (hT : 100 ≤ sc.T) (htsInProof_2 : sc.T ^ (100 * c' + 10000) ≤ g.β)
    (htsInProof_3 : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ) (hMatrixBound_12 : g.β ≤ matrixInProof_19) (hMatrixLePow_3 : matrixInProof_19 ≤ g.β * sc.T ^ 2)
    (hLogLeT_2 : hi ≤ g.β * sc.T ^ 2) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (realInProof_83 : (k : ℝ) ≤ sc.T ^ 61) (hk3 : 3 ≤ k) {b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (hBEqMatrix : b = matrixInProof_19.toNNReal • a) (hb : ∀ α, MeasurableCondition sc.n (b α))
    (realInProof_117 : ∀ α m μ, (b α m μ : ℝ) ≤ g.β * sc.T ^ 2) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (realInProof_4 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ)) (hLogBound_39 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T)
    (inrInProof_42 : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (realInProof_123 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    {V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ} (hEqInProof_39 : V none = lieLeNorm X) (hVU : ∀ β, V (some β) = lieLeNorm (U β))
    (locInProof_65 : ∀ α, Loc (V α))
    (submoduleZMod_7 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), SubmoduleCondition_2 (sc.τ / 4) E V)
    {cN : Fin k → ℤ} (hcinj : Function.Injective cN) (logInProof_162 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2)
    (D : BinaryForms.Data w.A.M k) {R₀ : ℕ} (hMatrixIdentity_8 : R₀ = ⌈2 * matrixInProof_19 * sc.T ^ 4⌉₊ + 4) (hCastSuccIdentity : ∀ v, D.g v = zMod_9 (cN v))
    (hRMembership : ∀ v, D.R v = R₀) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ c')
    (hlab : ∀ v, sc.ω.EvalGtNcardCondition (sc.T ^ 190)⁻¹ fun P => ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      SubmoduleCondition_2 (sc.τ / 4) E V → dist (w.A.reduceFiltration P (D.z v))
        (w.lNeCard P sc.n b (submoduleZMod_3 E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹)
    (u₁ : ℤ) (V₁ : MixedSampleSpace → ℤ) (y : w.A.M.F) (hu₁ : Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T) (hNeInProof_12 : ∀ v, cN v ≠ u₁)
    (hInjectiveGt : sc.ω.EvalGtNcardCondition (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁))
    (hV₁ : Loc V₁) (hInrDistinct_2 : eventProbability (fun ω => V₁ ω ≠ lieLeNorm X ω + u₁ * lieLeNorm (U (.inr j)) ω) ≤ sc.τ / 4)
    (hy : w.SubmoduleZModCondition sc a (fun α => α.elim V₁ fun β => lieLeNorm (U β)) y) :
    dist ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u₁ : ℚ), 1)).shiftByNegFirstMoment) (matrixInProof_19.toNNReal • y) ≤
      3 * (g.β * (sc.T ^ 190)⁻¹ + matrixInProof_19 * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hTT : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) htsInProof_2
  have hMatrixNonneg_3 : 0 ≤ matrixInProof_19 := by linarith
  have hOneLeMatrix : (1 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith
  obtain ⟨hy0, hyA, toExtInProof_19⟩ := zModLeMatrix_2 w sc hst hy hMatrixNonneg_3
  have hValueNonneg_23 : 0 < sc.ω.Λ := sc.ω.hValuePos_5
  have hε0 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by positivity
  have hSubMemPow : 0 ≤ (sc.T ^ 190)⁻¹ := by positivity
  have hG : sc.T ≤ sc.G := sc.maxBound
  have hG0Impl : 0 ≤ sc.G := by linarith
  have pointInProof_17 : 0 ≤ matrixInProof_19 * sc.G := mul_nonneg hMatrixNonneg_3 hG0Impl
  have hM : sc.T ≤ g.β * sc.T := by nlinarith
  have hMc : 0 ≤ (g.β * sc.T) ^ c' := by positivity
  have inlInProof_57 : 0 ≤ sc.τ := sc.valuePos_2.le
  have hPowBound_91 : sc.T ^ 187 ≤ sc.ω.Λ := by
    refine le_trans ?_ htsInProof_3
    calc sc.T ^ 187 ≤ sc.T ^ (100 * c' + 10000) := pow_le_pow_right₀ coefficientNormInProof (by omega)
      _ ≤ (g.β * sc.T) ^ (100 * c' + 10000) := pow_le_pow_left₀ (by linarith) hM _
  have hR₀ : (R₀ : ℝ) ≤ 7 * (g.β * sc.T) ^ 6 := by
    have hc : ((⌈2 * matrixInProof_19 * sc.T ^ 4⌉₊ : ℕ) : ℝ) < 2 * matrixInProof_19 * sc.T ^ 4 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h6Impl : matrixInProof_19 * sc.T ^ 4 ≤ (g.β * sc.T) ^ 6 := by
      have hPowEqLeSelfPow_8 : g.β ≤ g.β ^ 6 := le_self_pow₀ hAddBound_15 (by norm_num)
      calc matrixInProof_19 * sc.T ^ 4 ≤ (g.β * sc.T ^ 2) * sc.T ^ 4 := mul_le_mul_of_nonneg_right hMatrixLePow_3 (by positivity)
        _ = g.β * sc.T ^ 6 := by ring
        _ ≤ g.β ^ 6 * sc.T ^ 6 := mul_le_mul_of_nonneg_right hPowEqLeSelfPow_8 (by positivity)
        _ = (g.β * sc.T) ^ 6 := by ring
    have h1 : (1 : ℝ) ≤ (g.β * sc.T) ^ 6 := one_le_pow₀ (by linarith)
    rw [hMatrixIdentity_8]
    push_cast
    linarith
  have hMatrix : (((k : ℝ) + 2) * ((matrixInProof_19 * sc.G + R₀ + (g.β * sc.T) ^ c') + (matrixInProof_19 * sc.G + (g.β * sc.T) ^ c') +
      sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ := by
    refine powBoundInProof_574 (t := sc.T) (M := g.β * sc.T) (m := 50 * c' + 5000) hT hG sc.valuePos sc.addLeLog hM hMatrixNonneg_3
      ?_ (Nat.cast_nonneg _) ?_ (Nat.cast_nonneg _) hR₀ (by omega) sc.hPowBound ?_
    · calc matrixInProof_19 ≤ g.β * sc.T ^ 2 := hMatrixLePow_3
        _ ≤ g.β ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by norm_num)) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    · exact realInProof_83.trans (pow_le_pow_left₀ (by linarith) hM _)
    · rw [show 2 * (50 * c' + 5000) = 100 * c' + 10000 by ring]
      exact htsInProof_3
  have hVEqNatDegree : (fun α => Option.elim α V₁ fun β => V (some β)) = fun α => α.elim V₁ fun β => lieLeNorm (U β) := by
    funext α
    cases α with
    | none => rfl
    | some β => exact hVU β
  have hx : sc.ω.EvalGtNcardCondition (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      SubmoduleCondition_2 sc.τ E' (fun α => Option.elim α V₁ fun β => V (some β)) →
        dist (w.A.reduceFiltration P (matrixInProof_19.toNNReal • y)) (w.lNeCard P sc.n b E') ≤ matrixInProof_19 * sc.e := by
    rw [hVEqNatDegree, hBEqMatrix]
    exact toExtInProof_19
  have hInrEqBy_4 : eventProbability (fun ω => V₁ ω ≠ V none ω + u₁ * V (some (.inr j)) ω) ≤ sc.τ / 4 := by
    rw [hEqInProof_39, hVU]
    exact hInrDistinct_2
  have hT2Impl : (1 : ℝ) ≤ sc.T ^ 2 := le_trans coefficientNormInProof hTT
  have hInfinitePlace : 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ ≤
      (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := le_add_of_nonneg_left hSubMemPow
  have hPresheafIdentity : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right hε0
  have hValueEqZero_16 : ∀ v, (D.R v : ℝ) ≤ matrixInProof_19 * sc.G + R₀ + (g.β * sc.T) ^ c' := fun v => by
    rw [hRMembership v]; linarith only [pointInProof_17, hMc]
  have hDv : ∀ v, w.d.D (D.z v) ≤ matrixInProof_19 * sc.G + (g.β * sc.T) ^ c' := fun v => by
    linarith only [hD v, pointInProof_17]
  have hτ' : 2 * (sc.τ / 4) + sc.τ / 4 ≤ sc.τ := by linarith only [inlInProof_57]
  have hLe_55 : 0 ≤ sc.τ / 4 := by linarith only [inlInProof_57]
  have supportCoeff_37 : matrixInProof_19 * sc.G ≤ matrixInProof_19 * sc.G + R₀ + (g.β * sc.T) ^ c' := by
    have : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
    linarith only [hMc, this]
  have hAB : matrixInProof_19 * sc.G ≤ matrixInProof_19 * sc.G + (g.β * sc.T) ^ c' := le_add_of_nonneg_right hMc
  have hPowBound_117 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ g.β * sc.T ^ 2 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ :=
    fun m μ hd => ⟨((realInProof_123 m μ hd).1.2).trans hLogLeT_2, (realInProof_123 m μ hd).2⟩
  have hn2 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T ^ 2 := fun P hP => (hLogBound_39 P hP).trans hTT
  have hMonoIdentity_37 := TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hInjectiveGt hInfinitePlace fun P _ hP => hP
  have hlab' := fun v => TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (hlab v) hPresheafIdentity fun P _ hP => hP
  have hAdjoinEqHspan_2 := PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hyA supportCoeff_37 hAB le_rfl
  have hSmoothHypersurfacesEqIdx := powBoundInProof_267 hT (Nat.cast_nonneg _) realInProof_83 hPowBound_91
  have hUnfoldIdentity := mulBoundInProof_225 hT (Nat.cast_nonneg _) hcard inlInProof_57 sc.hPowBound_2 sc.valuePos sc.addLeLog
  exact distLeMatrix_10 w hT2Impl hn2 j (hcard.trans hTT) b hb hOneLeMatrix realInProof_117 hsupp realInProof_4 inrInProof_42 hk3 hPowBound_117 V locInProof_65 submoduleZMod_7 cN hcinj
    u₁ hNeInProof_12 logInProof_162 (hu₁.trans hTT) hMonoIdentity_37 D hCastSuccIdentity hValueEqZero_16 hfin hDv hlab' hV₁ hInrEqBy_4 hτ' hy0 hAdjoinEqHspan_2 hx hSmoothHypersurfacesEqIdx hLe_55 hUnfoldIdentity hMatrix

theorem matrixNonneg_3 {T β matrixInProof_19 e hi : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β)
    (hMatrixNonneg_3 : 0 ≤ matrixInProof_19) (hMatrixLePow_3 : matrixInProof_19 ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ k) :
    0 ≤ β * T ^ 2 ∧ 0 ≤ matrixInProof_19 * e ∧ matrixInProof_19 * e ≤ β / T ^ 10 ∧ 0 ≤ β * (T ^ 190)⁻¹ ∧ β * (T ^ 190)⁻¹ ≤ β / T ^ 10 ∧
      ((⌈2 * matrixInProof_19 * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 ∧ 2 * hi / k ≤ β / T ^ 2 ∧ 1 ≤ β / T ^ 10 ∧
      T ^ 200 ≤ β := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hPowEqLeTrans_8 : T ^ 200 ≤ β := le_trans (pow_le_pow_right₀ coefficientNormInProof hc) hβ
  have h1 : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ coefficientNormInProof
  have filterInProof_54 : 0 < β := by linarith
  have hScEqLeTrans_2 : T ^ 12 ≤ T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  refine ⟨by positivity, mul_nonneg hMatrixNonneg_3 he0.le, ?_, by positivity, ?_, ?_, ?_, ?_, hPowEqLeTrans_8⟩
  · calc matrixInProof_19 * e ≤ (β * T ^ 2) * (T ^ 12)⁻¹ :=
          mul_le_mul hMatrixLePow_3 (he.trans (inv_anti₀ (by positivity) hScEqLeTrans_2)) he0.le (by positivity)
      _ = β / T ^ 10 := by field_simp
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))) filterInProof_54.le
  · have hc1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * matrixInProof_19 * T ^ 4)
    have h4 : matrixInProof_19 * T ^ 4 ≤ β * T ^ 6 := by
      calc matrixInProof_19 * T ^ 4 ≤ β * T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right hMatrixLePow_3 (by positivity)
        _ = β * T ^ 6 := by ring
    have h6Impl : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ coefficientNormInProof (by norm_num))
    have h5 : 5 ≤ β * T ^ 6 := by nlinarith
    push_cast
    linarith
  · have hk0Impl : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    rw [div_le_div_iff₀ hk0Impl (by positivity)]
    have hPowEqLeTrans_6 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by norm_num))
    have relIndexInProof_2 : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have hcoordEach_2 : 0 ≤ T ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hPowEqLeTrans_6 (mul_nonneg filterInProof_54.le hcoordEach_2), mul_le_mul_of_nonneg_left hk filterInProof_54.le]
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) hβ

end LeOfPowLePowLeftInvAntiTheory
end ZeroFreeHalfPlane
