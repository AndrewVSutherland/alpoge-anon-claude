module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData
public import P.GaloisPrimeEstimates.WitnessPrimePowers.FinrankLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition.CardEqNatCardHundredTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powLeMul_33 {d T β Y τ q : ℝ} {n c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hd : d ≤ T) (hd0Impl : 0 ≤ d)
    (hc : 1 ≤ c) (hn1 : 1 ≤ n) (hY : 1 ≤ Y ^ n) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ q) (hτ : β⁻¹ ≤ τ) :
    10 * d * Y ^ n ≤ τ * q := by
  have hB1 : 1 ≤ β * T := by nlinarith
  have hexpImpl : 2 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul hc (show 2 ≤ n + 1 by omega)
    omega
  have hpowImpl : (β * T) ^ 2 ≤ (β * T) ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 hexpImpl
  have h1 : 10 * d ≤ T * T := by nlinarith
  have h2 : T * T * β ≤ (β * T) ^ 2 := by
    have : β ≤ β * β := by nlinarith
    have hTT : 0 ≤ T * T := by positivity
    nlinarith
  have h10Impl : 10 * d * β ≤ (β * T) ^ (c * (n + 1)) := by nlinarith
  have filterInProof_54 : 0 < β := by linarith
  have hY0Impl : 0 ≤ Y ^ n := by linarith
  have hq0Impl : 0 ≤ q := le_trans (mul_nonneg hY0Impl (pow_nonneg (by linarith) _)) hq
  calc 10 * d * Y ^ n = β⁻¹ * (Y ^ n * (10 * d * β)) := by field_simp
    _ ≤ β⁻¹ * (Y ^ n * (β * T) ^ (c * (n + 1))) := by gcongr
    _ ≤ β⁻¹ * q := by gcongr
    _ ≤ τ * q := by gcongr

theorem aLeSd {B Y Γ q sd A : ℝ} {n j c cH : ℕ} (hB : 100 ≤ B) (hY : 1 ≤ Y ^ n) (hOneBound_42 : 1 ≤ Γ)
    (hPowBound_137 : Γ ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : 30 * cH + 40 ≤ c) (hA : A ≤ Y ^ n * B ^ (30 * cH))
    (hq : Y ^ n * B ^ (c * (n + 1)) ≤ q) (hs : q - Γ ^ (n + 3) * Γ ^ j ≤ sd * Γ ^ j) : A ≤ sd := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hPowEqPowPos_21 : 0 < Γ ^ j := pow_pos (by linarith) _
  have hGj : Γ ^ j ≤ B ^ (8 * n + 4) := by
    calc Γ ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ (by linarith) hPowBound_137 _
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have hMvPolynomialEqZero : Γ ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc Γ ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ (by linarith) hPowBound_137 _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have hE1 : B ^ (30 * cH) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have hE2Impl : B ^ (4 * n + 12) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have hE0 : 0 ≤ B ^ (30 * cH + 12 * n + 16) := pow_nonneg hB0 _
  have hMap_3 : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (c * (n + 1)) := by
    have h1 : B ^ (30 * cH + 12 * n + 16 + 1) ≤ B ^ (c * (n + 1)) := by
      apply pow_le_pow_right₀ hB1
      have : 12 * n ≤ c * n := Nat.mul_le_mul_right _ (by omega)
      have : c * (n + 1) = c * n + c := by ring
      omega
    have h2 : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (30 * cH + 12 * n + 16 + 1) := by
      rw [pow_succ B (30 * cH + 12 * n + 16), mul_comm (B ^ (30 * cH + 12 * n + 16)) B]
      exact mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith) hE0
    exact h2.trans h1
  have hY0Impl : 0 ≤ Y ^ n := by linarith
  have k1Impl : A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH) * B ^ (8 * n + 4) := by
          apply mul_le_mul hA hGj hPowEqPowPos_21.le (mul_nonneg hY0Impl (pow_nonneg hB0 _))
      _ = Y ^ n * (B ^ (30 * cH) * B ^ (8 * n + 4)) := by ring
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by gcongr
  have k2Impl : Γ ^ (n + 3) * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc Γ ^ (n + 3) * Γ ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul hMvPolynomialEqZero hGj hPowEqPowPos_21.le (pow_nonneg hB0 _)
      _ ≤ B ^ (30 * cH + 12 * n + 16) := hE2Impl
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := le_mul_of_one_le_left hE0 hY
  have k3 : 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) ≤ q := by
    calc 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) = Y ^ n * (2 * B ^ (30 * cH + 12 * n + 16)) := by ring
      _ ≤ Y ^ n * B ^ (c * (n + 1)) := by gcongr
      _ ≤ q := hq
  have key : A * Γ ^ j ≤ sd * Γ ^ j := by linarith
  exact le_of_mul_le_mul_right key hPowEqPowPos_21

theorem cardLePow_20 {d T : ℝ} {sd q : ℕ} (hd0Impl : 0 ≤ d) (hle : sd ≤ q) (hq : d * Real.log q ≤ T) (hT : 1 ≤ T) :
    d * Real.log sd ≤ T ^ 30 := by
  have hTLePow_2 : T ≤ T ^ 30 := le_self_pow₀ hT (by norm_num)
  rcases Nat.eq_zero_or_pos sd with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, mul_zero]; linarith
  · have differentiableOnEqExp : Real.log (sd : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)
    nlinarith [mul_le_mul_of_nonneg_left differentiableOnEqExp hd0Impl]

theorem cardBound_108 (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ sc₂ : UltrafilterTendstoAtTopRepData, QuantitativeCondition_2 w sc sc₂ g c₂ cF →
      (∀ α, 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc₂.τ * q α) ∧
      (∀ x : Ps × κ × Fin (2 * sc.n + 1),
        sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ elimFind (Ps := Ps) g sc.T sc.n q (Sum.inr x) ∧
        (Fintype.card w.D : ℝ) * Real.log (elimFind (Ps := Ps) g sc.T sc.n q (Sum.inr x)) ≤ sc₂.T) ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Fintype.card (QuantitativeCarrier κ Ps sc.n) ≤ sc.T ^ 5 ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
  refine ⟨30 * cH + 40, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ Θ _ _ X V Ps s h logInProof_150 sc₂ hI
  obtain ⟨⟨⟨_, _⟩, _, _, hLogBound_123, hLoBound_3, _, _, _, _⟩, _, _, hAlgebraMapLeT⟩ := h.logBound
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hLogBound_123
  have hB : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hNeInProof
      rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
      have h1 := sc.ω.expLeAdd
      rw [hNeInProof, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.existsComputableEffectiveCase P hP).1.trans (sc.existsComputableEffectiveCase P hP).2
  have hY : (100 : ℝ) ≤ sc.Y := by
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ hB1 (by omega)
    linarith
  have hSqrtBound_2 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have hAlgebraMapEqHundred : (100 : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.finrankPos
  have hcLT : w.algebraMapInProof ≤ sc.T := (le_self_pow₀ (by linarith) (by norm_num)).trans hAlgebraMapLeT
  have hdT : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans hcLT
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hcf : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have hCardIdentity_46 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hcf]
  have hn : (sc.n : ℝ) ≤ sc.T := by
    have he : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    have hl : (1 : ℝ) ≤ Real.log sc.Y := by
      have := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at this
    have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := sc.hLogLeT
    nlinarith
  have hT₂ : sc₂.T = sc.T ^ 30 := hI.1.2.2.2.2
  have hτ₂ : g.β⁻¹ ≤ sc₂.τ := hI.2.2.1.2.1
  refine ⟨fun α => powLeMul_33 hTBound_2 hAddBound_15 hdT hd0Impl (by omega) sc.nBound hSqrtBound_2 (h.side α) hτ₂, ?_, ?_, ?_⟩
  · rintro ⟨p, α, j⟩
    have hP2 : 2 ≤ quantitativeInProof p.1 := (p.1.1.P).2.two_le
    have hPdimT : ((quantitativeInProof p.1 : ℕ) : ℝ) ≤ sc.T := h.oneLtHaveIMem p.1 p.2
    have hX1 : 1 < quantitativeInProof_5 g sc.T := by
      unfold quantitativeInProof_5
      have : g.β * sc.T ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ hB1 (by norm_num)
      linarith
    obtain ⟨hPowNonneg_9, hAddNonneg_5, -⟩ := xLeFind hP2 hX1
    have hOneBound_42 : (1 : ℝ) ≤ findInProof (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) := le_trans hX1.le hPowNonneg_9
    have hPowBound_137 : (findInProof (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
      have hTB : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hAddBound_15
      have h1 : ((quantitativeInProof p.1 : ℕ) : ℝ) * quantitativeInProof_5 g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
        unfold quantitativeInProof_5
        exact mul_le_mul_of_nonneg_right (hPdimT.trans hTB) (pow_nonneg (by linarith) _)
      have h2 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
      linarith
    have hq : elimFind (Ps := Ps) g sc.T sc.n q (Sum.inr (p, α, j)) =
        findInProof_3 (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) sc.n (q α) (j.1 + 1) := rfl
    rw [hq]
    obtain ⟨hb1, hb2⟩ := findBound (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) sc.n (q α) (j.1 + 1)
    have hS : (findInProof_2 (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) sc.n : ℝ) =
        (findInProof (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) : ℝ) ^ (sc.n + 3) := by
      simp [findInProof_2]
    rw [hS] at hb2
    have hj : j.1 + 1 ≤ 2 * sc.n + 1 := j.2
    refine ⟨?_, ?_⟩
    · have hPowEqBy_177 : (g.β * sc₂.T) ^ cH ≤ (g.β * sc.T) ^ (30 * cH) := by
        rw [hT₂, pow_mul]
        apply pow_le_pow_left₀ (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
        have : g.β ≤ g.β ^ 30 := le_self_pow₀ hAddBound_15 (by norm_num)
        calc g.β * sc.T ^ 30 ≤ g.β ^ 30 * sc.T ^ 30 :=
              mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) _)
          _ = (g.β * sc.T) ^ 30 := (mul_pow g.β sc.T 30).symm
      have hA : sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cH) :=
        mul_le_mul_of_nonneg_left hPowEqBy_177 (by linarith)
      push_cast at hb2
      exact aLeSd hB hSqrtBound_2 hOneBound_42 hPowBound_137 hj hc hA (h.side α) hb2
    · rw [hT₂]
      have hle : findInProof_3 (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) sc.n (q α) (j.1 + 1) ≤ q α := by
        have hpos : 0 < findInProof (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) := by exact_mod_cast (lt_of_lt_of_le one_pos hOneBound_42)
        have : 1 ≤ findInProof (quantitativeInProof p.1) (quantitativeInProof_5 g sc.T) ^ (j.1 + 1) := Nat.one_le_pow _ _ hpos
        exact (Nat.le_mul_of_pos_right _ this).trans hb1
      exact cardLePow_20 hd0Impl hle (logInProof_150 α) coefficientNormInProof
  · have hPowEqLeTrans_4 : (10 : ℝ) ^ 20 ≤ sc.T := by
      have : (100 : ℝ) ^ 10 ≤ w.algebraMapInProof ^ 10 := pow_le_pow_left₀ (by norm_num) hAlgebraMapEqHundred 10
      norm_num at this ⊢
      linarith
    have hdr : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
      have hc0 : (0 : ℝ) ≤ w.algebraMapInProof := by linarith
      have h1 : w.algebraMapInProof = (w.algebraMapInProof ^ 10) ^ ((1 : ℝ) / 10) := by
        have := Real.pow_rpow_inv_natCast hc0 (n := 10) (by norm_num)
        rw [Nat.cast_ofNat] at this
        rw [one_div]; exact this.symm
      rw [← hcf]
      calc (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := hdc
        _ = (w.algebraMapInProof ^ 10) ^ ((1 : ℝ) / 10) := h1
        _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (pow_nonneg hc0 _) hAlgebraMapLeT (by norm_num)
    rw [hCardIdentity_46, hcf]
    exact h.finrankLePow_2 hPowEqLeTrans_4 hdr hn
  · rw [hCardIdentity_46]; exact hdT

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CoeffCondition.CardEqNatCardHundredTheory
