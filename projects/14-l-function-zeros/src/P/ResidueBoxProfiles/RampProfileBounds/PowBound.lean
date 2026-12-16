module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem powBoundInProof_558 (c₀ : ℕ) : ∃ c : ℕ, c₀ ≤ c ∧ ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc δ δ₁ o e Λ : ℝ} {q₁ q₂ q' : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc δ δ₁ o e Λ → 0 < q₂ →
    4 ^ artinLSeriesCutOutInWeight β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    ∃ elimInProof_9 q₁' R' : ℕ, 0 < elimInProof_9 ∧ 0 < q₁' ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ elimInProof_9 ∧ (elimInProof_9 : ℝ) * sc.T ^ 4 ≤ q' ∧
      4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁' ∧ (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ ∧ (q₂ : ℝ) ≤ q₁' ∧
      artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  refine ⟨c₀ + 22, by omega, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc δ δ₁ o e Λ q₁ q₂ q' hN hR hq₂ hq₁ hq'
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.subfieldIdentity_2.1
  have h8Impl : (8 : ℝ) ≤ 10 ^ 5000 :=
    calc (8 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hderivPowAt : (8 : ℝ) ≤ sc.T := h8Impl.trans hT
  clear h8Impl hT
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hβ := hN.hValuePos
  have hrN : (r : ℝ) ≤ artinLSeriesCutOutInWeight β r := by
    have h1 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := hN.hLe_12
      have : (0 : ℝ) ≤ r := by positivity
      nlinarith
    exact h1.trans (Nat.le_ceil _)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hN1 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight β r := hr1.trans hrN
  have hOneStrictBound_2 : 1 ≤ Θ := hN1.trans hR.realInProof_8
  have cardInProof_125 : (artinLSeriesCutOutInWeight β r : ℝ) ≤ sc.T :=
    hR.realInProof_8.trans ((le_self_pow₀ hOneStrictBound_2 (by omega)).trans hR.env.hPowBound_10)
  have hOneLeIffNeZeroIdentity_7 : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have hPowEqOneLePow_13 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hA1 : (1 : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le hOneLeIffNeZeroIdentity_7 hPowEqOneLePow_13
  have hPowEqLeCeil_14 : (q₂ : ℝ) * sc.T ^ 10 ≤ (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := Nat.le_ceil _
  have hPowEqBy_715 : ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ 2 * ((q₂ : ℝ) * sc.T ^ 10) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 by positivity)
    linarith
  have hMulEqMulNonneg_11 : (1 : ℝ) ≤ (4 : ℝ) ^ artinLSeriesCutOutInWeight β r := one_le_pow₀ (by norm_num)
  have hB1 : (1 : ℝ) ≤ (4 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 := by
    have : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by linarith
    have := one_le_mul_of_one_le_of_one_le hMulEqMulNonneg_11 this
    exact one_le_mul_of_one_le_of_one_le this hPowEqOneLePow_13
  have hPowBound_126 : ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤
      (4 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := by
    have : (0 : ℝ) ≤ ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) := by positivity
    nlinarith
  have hX1 : (1 : ℝ) ≤
      (4 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := by
    linarith
  have hρ : ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) ≤ 3 * sc.T := by
    simp only [artinLSeriesCutOutInWeight_2]; push_cast; linarith
  have hPowEqEnv : sc.T ^ (c₀ + 22) ≤ h := hR.env.maxBound
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hPowEqEnv
  have hhT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hG : h * sc.T ≤ sc.G :=
    (le_self_pow₀ hhT (by omega)).trans hR.env.hPowBound_5
  have hMap_15 : (8 : ℝ) ≤ sc.G := by nlinarith
  refine ⟨⌈(q₂ : ℝ) * sc.T ^ 10⌉₊,
    ⌈(4 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ)⌉₊,
    ⌈artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) * sc.G ^ 2 + 2⌉₊, ?_, ?_, hPowEqLeCeil_14, ?_, ?_, ?_, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.ceil_pos.mpr (by positivity)
  · exact Nat.ceil_pos.mpr (by linarith)
  · have h6Impl : (2 : ℝ) ≤ sc.T ^ 6 := by
      have : sc.T ≤ sc.T ^ 6 := le_self_pow₀ coefficientNormInProof (by norm_num)
      linarith
    have depCondition_6 : (2 : ℝ) * sc.T ^ 14 ≤ sc.T ^ 20 := by
      calc (2 : ℝ) * sc.T ^ 14 ≤ sc.T ^ 6 * sc.T ^ 14 := by gcongr
        _ = sc.T ^ 20 := by ring
    calc ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) * sc.T ^ 4 ≤ 2 * ((q₂ : ℝ) * sc.T ^ 10) * sc.T ^ 4 := by
          gcongr
      _ = (q₂ : ℝ) * (2 * sc.T ^ 14) := by ring
      _ ≤ (q₂ : ℝ) * sc.T ^ 20 := by gcongr
      _ ≤ q' := hq'
  · exact_mod_cast Nat.le_ceil _
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
      (4 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) by positivity)
    have h2 : (4 : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ≤ sc.T ^ 2 := by nlinarith
    have hPc : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc ((⌈(4 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 *
            (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ)⌉₊ : ℕ) : ℝ) * sc.T ^ c₀
        ≤ (2 * ((4 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 *
            (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ))) * sc.T ^ c₀ := by gcongr; linarith
      _ ≤ (2 * ((4 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 *
            (2 * ((q₂ : ℝ) * sc.T ^ 10)))) * sc.T ^ c₀ := by gcongr
      _ = (4 : ℝ) ^ artinLSeriesCutOutInWeight β r * (4 * ((artinLSeriesCutOutInWeight β r : ℝ) + 1)) * sc.T ^ (20 + c₀) * q₂ := by ring
      _ ≤ (4 : ℝ) ^ artinLSeriesCutOutInWeight β r * sc.T ^ 2 * sc.T ^ (20 + c₀) * q₂ := by gcongr
      _ = (4 : ℝ) ^ artinLSeriesCutOutInWeight β r * sc.T ^ (c₀ + 22) * q₂ := by ring
      _ ≤ q₁ := hq₁
  · have : (q₂ : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) hPowEqOneLePow_13
    have := Nat.le_ceil ((4 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 *
      (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ))
    linarith
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) * sc.G ^ 2 + 2 by
      unfold artinLSeriesCutOutInWeight_3; positivity)
    have integerInProof_19 : artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ 5 * sc.G := by
      unfold artinLSeriesCutOutInWeight_3
      have h0 : (0 : ℝ) ≤ h := by linarith
      calc 7 / 5 * h * (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ 7 / 5 * h * (3 * sc.T) := by gcongr
        _ = 21 / 5 * (h * sc.T) := by ring
        _ ≤ 5 * sc.G := by nlinarith
    have hG2Impl : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
    have h3 : artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) * sc.G ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) * sc.G ^ 2 ≤ 5 * sc.G * sc.G ^ 2 := by gcongr
        _ = 5 * sc.G ^ 3 := by ring
    have hG3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 8 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 8 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := by gcongr
        _ = sc.G ^ 4 := by ring
    linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3
