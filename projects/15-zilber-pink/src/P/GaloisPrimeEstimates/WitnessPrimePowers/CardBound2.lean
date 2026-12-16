module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.OneLtPowTwoLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem LogCondition_3.instConjActToConjAct {B Y G q : ℝ} {n j e c : ℕ} (hB : 2 ≤ B) (hY : 1 ≤ Y) (hG1Impl : 1 ≤ G)
    (hG : G ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : e + 12 * n + 17 ≤ c * (n + 1))
    (hq : Y * B ^ (c * (n + 1)) ≤ q) : (Y * B ^ e + G ^ (n + 3)) * G ^ j ≤ q := by
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hG0Impl : (0 : ℝ) ≤ G := by linarith
  have hY0Impl : (0 : ℝ) ≤ Y := by linarith
  have h1 : G ^ j ≤ B ^ (8 * n + 4) := by
    calc G ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ hG0Impl hG j
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : G ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc G ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ hG0Impl hG _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have hA : Y * B ^ e * G ^ j ≤ Y * B ^ (e + 12 * n + 16) := by
    calc Y * B ^ e * G ^ j ≤ Y * B ^ e * B ^ (8 * n + 4) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hY0Impl (by positivity))
      _ = Y * B ^ (e + (8 * n + 4)) := by rw [pow_add]; ring
      _ ≤ Y * B ^ (e + 12 * n + 16) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) hY0Impl
  have hC : G ^ (n + 3) * G ^ j ≤ Y * B ^ (e + 12 * n + 16) := by
    calc G ^ (n + 3) * G ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul h2 h1 (pow_nonneg hG0Impl j) (by positivity)
      _ = B ^ (12 * n + 16) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (e + 12 * n + 16) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ Y * B ^ (e + 12 * n + 16) := le_mul_of_one_le_left (by positivity) hY
  have hE : Y * B ^ (e + 12 * n + 16) * B ≤ q := by
    calc Y * B ^ (e + 12 * n + 16) * B = Y * B ^ (e + 12 * n + 17) := by rw [pow_succ]; ring
      _ ≤ Y * B ^ (c * (n + 1)) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hc) hY0Impl
      _ ≤ q := hq
  have hSubmoduleDepMembership : 0 ≤ Y * B ^ (e + 12 * n + 16) := mul_nonneg hY0Impl (by positivity)
  calc (Y * B ^ e + G ^ (n + 3)) * G ^ j = Y * B ^ e * G ^ j + G ^ (n + 3) * G ^ j := by ring
    _ ≤ Y * B ^ (e + 12 * n + 16) + Y * B ^ (e + 12 * n + 16) := add_le_add hA hC
    _ = Y * B ^ (e + 12 * n + 16) * 2 := by ring
    _ ≤ Y * B ^ (e + 12 * n + 16) * B := mul_le_mul_of_nonneg_left hB hSubmoduleDepMembership
    _ ≤ q := hE

theorem cardBound_86 (cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
      ∀ γ : QuantitativeCarrier κ Ps sc.n, elimFind (Ps := Ps) g sc.T sc.n q γ ≠ 0 ∧
        sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ elimFind (Ps := Ps) g sc.T sc.n q γ ∧
        (Fintype.card w.D : ℝ) * Real.log (elimFind (Ps := Ps) g sc.T sc.n q γ) ≤ sc.T := by
  refine ⟨30 * cF + 100, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ Θ _ _ X V Ps s hH differentiableOnEqExp
  obtain ⟨⟨-, ⟨-, -, hPowBound_72, -⟩⟩, -⟩ := hH.logBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have filterInProof_54 : (0 : ℝ) < g.β := g.hValuePos
  have hTB : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hT0Impl.le hAddBound_15
  have hB2 : (2 : ℝ) ≤ g.β * sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
      (by rw [sc.ω.expLeAdd]; norm_num)
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P hP
    have hPY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    linarith
  have hSqrtBound_2 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ hY
  have arithmeticCondition_166 : (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ (g.β * sc.T) ^ (30 * cF) := by
    rw [Real.rpow_natCast, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by norm_num)) (by positivity)
  have key : ∀ γ : QuantitativeCarrier κ Ps sc.n,
      sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ (elimFind (Ps := Ps) g sc.T sc.n q γ : ℝ) ∧
        ∃ a, elimFind (Ps := Ps) g sc.T sc.n q γ ≤ q a := by
    rintro (a | ⟨p, a, j⟩)
    · refine ⟨?_, a, le_rfl⟩
      show _ ≤ ((q a : ℕ) : ℝ)
      calc sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1
              (le_trans (by omega : 30 * cF ≤ c) (Nat.le_mul_of_pos_right c (Nat.succ_pos _))))
              (by linarith)
        _ ≤ q a := hH.side a
    · show _ ≤ ((findInProof_3 (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) sc.n (q a) (j.1 + 1) : ℕ) : ℝ) ∧
        ∃ a', findInProof_3 (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) sc.n (q a) (j.1 + 1) ≤ q a'
      have hP2 : 2 ≤ quantitativeInProof p.1 := p.1.1.P.2.two_le
      obtain ⟨-, -, hPdimT, -⟩ := hH.idealNeZero p.1 p.2
      have hd : 1 ≤ Fintype.card w.D := by haveI := w.ω.index_nonempty; exact Fintype.card_pos
      have hP1 : (1 : ℝ) ≤ (quantitativeInProof p.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ quantitativeInProof p.1)
      have hPdimOther : (quantitativeInProof p.1 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ hP1 (by omega)) hPdimT
      have hX : quantitativeInProof_5 g sc.T = (g.β * sc.T) ^ 3 := rfl
      have hX1 : 1 < quantitativeInProof_5 g sc.T := by rw [hX]; exact one_lt_pow₀ (by linarith) (by norm_num)
      obtain ⟨hSide_10, hSide_8, -⟩ := xLeFind hP2 hX1
      have hG1Impl : (1 : ℝ) ≤ (findInProof (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) : ℝ) := by linarith
      have subgroupInProof_13 : (findInProof (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
        calc (findInProof (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) : ℝ) ≤ (quantitativeInProof p.1 : ℝ) * quantitativeInProof_5 g sc.T := hSide_8.le
          _ ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
            rw [hX]; exact mul_le_mul_of_nonneg_right (hPdimOther.trans hTB) (by positivity)
          _ = (g.β * sc.T) ^ 4 := by ring
      obtain ⟨hb1, hb2⟩ := findBound (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) sc.n (q a) (j.1 + 1)
      have hs : (findInProof_2 (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) sc.n : ℝ) =
          (findInProof (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) : ℝ) ^ (sc.n + 3) := by
        rw [findInProof_2, Nat.cast_pow]
      rw [hs] at hb2
      have hk := LogCondition_3.instConjActToConjAct (e := 30 * cF) (c := c) hB2 hSqrtBound_2 hG1Impl subgroupInProof_13 (j := j.1 + 1)
        (by have := j.2; omega)
        (by have h1 := Nat.mul_le_mul_right sc.n (show 100 ≤ c by omega); nlinarith) (hH.side a)
      have hGj : (0 : ℝ) < (findInProof (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) : ℝ) ^ (j.1 + 1) := pow_pos (by linarith) _
      refine ⟨le_of_mul_le_mul_right (by nlinarith [hk, hb2]) hGj, a, ?_⟩
      have hProdPosIdentity : 0 < findInProof (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) := by
        have h0 : (0 : ℝ) < (findInProof (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) : ℝ) := by linarith
        exact_mod_cast h0
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos hProdPosIdentity _)) hb1
  intro γ
  obtain ⟨hM, a, hle⟩ := key γ
  have hM1 : (1 : ℝ) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) :=
    one_le_mul_of_one_le_of_one_le hSqrtBound_2 (one_le_pow₀ hB1)
  have hpos : (0 : ℝ) < elimFind (Ps := Ps) g sc.T sc.n q γ := by linarith
  refine ⟨by exact_mod_cast hpos.ne', ?_, ?_⟩
  · calc sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) :=
          mul_le_mul_of_nonneg_left arithmeticCondition_166 (by linarith)
      _ ≤ _ := hM
  · calc (Fintype.card w.D : ℝ) * Real.log (elimFind (Ps := Ps) g sc.T sc.n q γ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (q a) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (by positivity)
      _ ≤ sc.T := differentiableOnEqExp a

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.OneLtPowTwoLeTheory
