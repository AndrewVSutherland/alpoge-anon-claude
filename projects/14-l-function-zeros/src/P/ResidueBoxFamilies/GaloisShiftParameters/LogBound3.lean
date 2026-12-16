module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries2
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.GaloisShiftParameters.LogBound2
public import P.ResidueBoxFamilies.GaloisShiftParameters.PowLeLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

set_option maxHeartbeats 800000 in
theorem maxLog_3 : ∀ (C₃ c₂ : ℝ) (cG cS : ℕ), ArtinLSeriesCondition_14 (max C₃ 0) c₂ cG →
    ∀ (CP ϑ A' ofRealIdentity_2 h₀ : ℝ) (countableAlgebraicNumbers : ℕ), 0 < ϑ → 12 ≤ ofRealIdentity_2 → 2 * A' + 60 ≤ h₀ →
    1000 * (⌈A'⌉₊ + ⌈ofRealIdentity_2⌉₊ + cG + cS + 20) ≤ countableAlgebraicNumbers → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ), sc.n = n → x ^ countableAlgebraicNumbers ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → LogCondition_9 w sc h η cS →
    ∀ (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (G e₀ side : ℕ),
      m ≤ n → AddMonoidAlgebraCondition η f → (∀ ℓ k, f ℓ k ≤ m) → (Fintype.card Λ : ℝ) ≤ x ^ ofRealIdentity_2 →
      4 * c₂ / Real.log 2 * Real.log n ≤ G → (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 →
      (e₀ : ℝ) ≤ CP * n * Real.log n →
      (m + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (n : ℝ) * Real.log x ^ 3 / Real.log 2 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 →
      padicAlgCl cG ((n : ℝ) ^ 4) sc h η (Fintype.card Λ * (m + 1)) →
      ArtinLSeriesCondition_4 w sc h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) n (sc.T ^ (-(3 / 4 : ℝ)))
        ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3) (x ^ (-(A' + 1))) →
      ∃ E ρ o ε U δ : ℝ, 0 ≤ E ∧ E ≤ max CP 0 * n ^ 2 * Real.log n + 1 ∧ E ≤ (n : ℝ) ^ 3 ∧ ρ ≤ x ^ ofRealIdentity_2 ∧
        sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U ∧ ε ≤ (n : ℝ) ^ (-C₃) ∧ o ≤ sc.T ^ (-(7 / 10 : ℝ)) ∧ δ ≤ x ^ (-A') ∧
        ArtinLSeriesCondition_4 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ := by
  intro C₃ c₂ cG cS hG CP ϑ A' ofRealIdentity_2 h₀ countableAlgebraicNumbers hValuePos_4 matrixIdentity_56 hh₀ hBoundedDegreeIdentity_3 B
  obtain ⟨x₁, hx₁⟩ := MaxLeIffLogRpowTheory.powLeLog_15 CP ϑ ofRealIdentity_2 A' h₀ B cG cS countableAlgebraicNumbers hValuePos_4 matrixIdentity_56 hh₀ hBoundedDegreeIdentity_3
  obtain ⟨x₂, hx₂⟩ := RpowInvRpowIsLittleOPowLogIdAtTopTheory.logBound_172 c₂ CP ϑ hValuePos_4
  refine ⟨max x₁ x₂, ?_⟩
  intro x hx η hη hPowBound_101 n hxn hnx w sc h hn hT hY0Impl hTY hSubmoduleDepMembership hSup m Λ _ _ _ f G e₀ side hmn hW hfm hcard hG1Impl hG2Impl he₀
    hz hs1 hs2Impl hMaxEqBy_2 psumInProof
  obtain ⟨hx1, hLogLeLx, hn1, hSqrtIdentity_3, h9Impl, hb, hc, hB, hcs, hT0Impl, h5, ho, he, extInProof, hU2Impl, hNormLeExp, hUT, hM, hρ, hIsOpenIdentity, hδ⟩ :=
    hx₁ x (le_trans (le_max_left _ _) hx) n hxn hnx sc.T hT
  have hmodImpl := hx₂ x (le_trans (le_max_right _ _) hx) n hxn hnx m G e₀ hmn hG2Impl he₀
  have hn0Impl : (0 : ℝ) ≤ n := by linarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogIdentity_110 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogBound_42 : 0 ≤ Real.log sc.T := le_trans (Real.log_nonneg (by norm_num)) h5
  have hLBound : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hLLeY : 0 ≤ Real.log sc.Y := hY0Impl.le
  have hToNNRealEqCoeToNNReal_5 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hLogEqLogLeSubOneOfPos_5 : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) hSqrtIdentity_3
  have listHeightLog : 0 ≤ h := le_trans (pow_nonneg hT0Impl.le _) hMaxEqBy_2.maxBound
  have hLogEqBy_305 : (n : ℝ) * Real.log x ^ 2 ≤ side := by
    refine le_trans ?_ hs1
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hn0Impl
    refine le_trans (pow_le_pow_right₀ hLogLeLx (by norm_num : 2 ≤ 3)) ?_
    exact le_div_self (by positivity) hl2Impl hLogIdentity_110
  have hSideEqLeTrans : ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ side := le_trans hmodImpl hLogEqBy_305
  have hSideIdentity_2 : e₀ + (G + 1) * m ≤ side := by exact_mod_cast hSideEqLeTrans
  have hsn : (side : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 := hs2Impl
      _ = n * (2 * Real.log x ^ 3 / Real.log 2) := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_left hb hn0Impl
      _ = (n : ℝ) ^ 2 := by ring
  have hSideEqBy : ∀ s, ((if s = 0 then e₀ else side : ℕ) : ℝ) ≤ side := by
    intro s
    split_ifs
    · exact le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) hSideEqLeTrans
    · exact le_rfl
  obtain ⟨E₁, hCoeffMemExpBound⟩ : ∃ E₁ : ℝ, E₁ = max CP 0 * n ^ 2 * Real.log n := ⟨_, rfl⟩
  have hMulNonnegIdentity_34 : 0 ≤ E₁ := by rw [hCoeffMemExpBound]; exact mul_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)) hToNNRealEqCoeToNNReal_5
  have hq : max CP 0 * Real.log n ≤ n - 1 := by
    have := mul_le_mul_of_nonneg_left hLogEqLogLeSubOneOfPos_5 (le_max_right CP 0); linarith
  have hAddBound_21 : E₁ ≤ (n : ℝ) ^ 2 * (n - 1) := by
    rw [hCoeffMemExpBound]; have := mul_le_mul_of_nonneg_left hq (sq_nonneg (n : ℝ)); linarith
  have hContDiffEqContDiffId : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hLeTransIdentity : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (by linarith) 4
  have hinv : 1 / (n : ℝ) ^ 4 ≤ 1 := by rw [div_le_one hLeTransIdentity]; exact one_le_pow₀ hn1
  have hD : matrixMatrix_3 h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) ≤
      matrixMatrix_3 h η m f (fun s => e₀ + (G + 1) * s) E₁ := by
    have hE : CP * n ^ 2 * Real.log n ≤ E₁ := by
      rw [hCoeffMemExpBound]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hToNNRealEqCoeToNNReal_5
    simp only [matrixMatrix_3]
    have := mul_le_mul_of_nonneg_left hE (mul_nonneg listHeightLog (Nat.cast_nonneg (Fintype.card (Λ × Fin (m + 1)))))
    linarith
  obtain ⟨S, hS⟩ := psumInProof
  obtain ⟨S₁, hS₁⟩ := mvPolynomialInProof_2.mono hD le_rfl le_rfl le_rfl S
  have hAlgebraMapIffValuation : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (matrixOfApply_3 h η m f) S₁.y (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
      (x ^ (-(A' + 1))) := by rw [hS₁]; exact hS
  have a1 : m ≤ sc.n := by rw [hn]; exact hmn
  have a4Impl : ∀ s ≤ m, (fun s => e₀ + (G + 1) * s) s ≤ (fun s => if s = 0 then e₀ else side) s := by
    intro s hs
    dsimp only
    split_ifs with h0
    · subst h0; simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G + 1) hs) e₀) hSideIdentity_2
  have ackBound_2 : (fun s => if s = 0 then e₀ else side) 0 = (fun s => e₀ + (G + 1) * s) 0 := by simp
  have ackBound_3 : ((n : ℝ) ^ 4) ^ c₂ ≤ (2 : ℝ) ^ G := by
    have hnpos : (0 : ℝ) < n := by linarith
    have h' : 4 * c₂ * Real.log n ≤ G * Real.log 2 := by
      rw [← div_le_iff₀ hl2Impl, ← div_mul_eq_mul_div]; exact hG1Impl
    rw [← Real.rpow_natCast_mul hn0Impl, ← Real.rpow_natCast (2 : ℝ) G, Real.rpow_def_of_pos hnpos,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have a7 : ∀ s < m, (fun s => e₀ + (G + 1) * s) s + G + 1 ≤ (fun s => e₀ + (G + 1) * s) (s + 1) := by
    intro s _
    exact le_of_eq (by ring)
  have ackBound_5 : ((m : ℝ) + 1) * Real.log 5 + cG * Real.log sc.T ≤
      ((((fun s => e₀ + (G + 1) * s) 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    dsimp only
    simp only [mul_zero, add_zero]
    push_cast at hz
    linarith [mul_nonneg (Nat.cast_nonneg cS : (0 : ℝ) ≤ cS) hLogBound_42]
  have valuationBoundContainsSpecialLe : ∀ s ≤ m, (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
    intro s _
    calc (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hmn' 2) ((hSideEqBy s).trans hsn) (Nat.cast_nonneg _)
            (sq_nonneg _)
      _ = (n : ℝ) ^ 4 := by ring
  have hMulLeMulOfNonnegLeftIdentity_4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn1 (by norm_num)
  have hPowIdentity_21 : E₁ ≤ (n : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left (show (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 by linarith) (sq_nonneg (n : ℝ))
    linarith
  have hAlgebraicIndepOn : (n : ℝ) ^ (-(4 * c₂)) ≤ ((n : ℝ) ^ 4) ^ (-c₂) := by
    rw [← Real.rpow_natCast_mul hn0Impl]; push_cast; exact le_of_eq (by congr 1; ring)
  have hPowEqRpowNonneg_11 : 0 ≤ sc.T ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have hLogEqBy_121 : ∀ s ≤ m, Real.log ((2 : ℝ) ^ (fun s => if s = 0 then e₀ else side) s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    calc (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) * Real.log 2 ≤ side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (hSideEqBy s) hl2Impl.le
      _ ≤ 2 * n * Real.log x ^ 3 / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right hs2Impl hl2Impl.le
      _ = 2 * n * Real.log x ^ 3 := div_mul_cancel₀ _ hl2Impl.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := he
  have hLogBound_89 : ∀ s ≤ m, (m : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (fun s => e₀ + (G + 1) * s) s) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ (((fun s => e₀ + (G + 1) * s) s : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hl2Impl.le
    push_cast at hz
    linarith
  have hLogEqBy_132 : 2 * sc.n * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have rangeConst : (cG : ℝ) ≤ n := by linarith [(Nat.cast_nonneg cS : (0 : ℝ) ≤ cS)]
    have := mul_le_mul rangeConst hTY hLogBound_42 hn0Impl
    linarith
  have hSqrtBound_2 : Real.log sc.Y ≤ (n : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith : (0 : ℝ) ≤ Real.log x)
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1 (by norm_num)
    linarith
  have hLogEqBy_63 : 3 * sc.n * Real.log sc.Y ≤ 3 * (n : ℝ) ^ 4 := by
    rw [hn]
    have := mul_le_mul_of_nonneg_left hSqrtBound_2 hn0Impl
    have e4 : (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 := by ring
    linarith
  have hPowEqRpowNonneg_5 : 0 ≤ x ^ (-(A' + 1)) := Real.rpow_nonneg (by linarith) _
  have hLogIdentity_139 : 0 ≤ (m : ℝ) * Real.log 5 + cS * Real.log sc.T :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hLBound) (mul_nonneg (Nat.cast_nonneg _) hLogBound_42)
  have hLogEqBy_70 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have p1 : (m : ℝ) * Real.log 5 ≤ n * Real.log sc.Y := mul_le_mul hmn' (h5.trans hTY) hLBound hn0Impl
    have p2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y :=
      mul_le_mul (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) hTY hLogBound_42 hn0Impl
    have p3Impl : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg hn0Impl hLLeY
    linarith
  have hLogInProof : NumberFieldFinrankCondition_9 w sc h η m 0 (logInProof_3 η) (3 * sc.n * Real.log sc.Y)
      (sc.T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log sc.T) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) := by
    refine hSup m a1 _ _ ?_ hUT
    rw [hn]
    have q1Impl : (cS : ℝ) * Real.log sc.T ≤ cS * Real.log sc.Y := mul_le_mul_of_nonneg_left hTY (Nat.cast_nonneg _)
    have q2Impl : ((cS : ℝ) + 2) * Real.log sc.Y ≤ 2 * n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) hLLeY
    linarith
  have hCardEqBy_70 : (Fintype.card Λ * (m + 1) : ℝ) * (4 * (n : ℝ) ^ 4) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hM
    have hxa : 0 ≤ x ^ ofRealIdentity_2 := Real.rpow_nonneg (by linarith) _
    refine mul_le_mul_of_nonneg_right (mul_le_mul hcard (by linarith) (by positivity) hxa) (by positivity)
  have key := hG ((n : ℝ) ^ 4) h9Impl w sc h η m Λ f (fun s => e₀ + (G + 1) * s) (fun s => if s = 0 then e₀ else side)
    G E₁ n (sc.T ^ (-(3 / 4 : ℝ))) ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
    (x ^ (-(A' + 1))) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) a1 hW hfm a4Impl ackBound_2 ackBound_3 a7 ackBound_5 valuationBoundContainsSpecialLe hMulLeMulOfNonnegLeftIdentity_4 hMulNonnegIdentity_34 hPowIdentity_21 hAlgebraicIndepOn hPowEqRpowNonneg_11
    ho hLogEqBy_121 hLogBound_89 hLogEqBy_132 hLogEqBy_63 extInProof hPowEqRpowNonneg_5 hU2Impl hLogIdentity_139 hLogEqBy_70 hLogInProof hMaxEqBy_2 hCardEqBy_70 S₁
  obtain ⟨S', hS'⟩ := key
  refine ⟨E₁ + 1 / (n : ℝ) ^ 4, ((n : ℝ) ^ 4) ^ 3, 2 * sc.T ^ (-(3 / 4 : ℝ)) + sc.T⁻¹, ((n : ℝ) ^ 4) ^ (-(max C₃ 0)),
    sc.T ^ (1 / 1000 : ℝ) / 3 - ((n : ℝ) ^ 4) ^ 3,
    2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (sc.T ^ (-(3 / 4 : ℝ)) + o₁ sc + Real.sqrt η),
    add_nonneg hMulNonnegIdentity_34 (by positivity), ?_, ?_, hρ, ?_, ?_, hIsOpenIdentity, hδ η hη hPowBound_101, S', hS' hAlgebraMapIffValuation⟩
  · rw [hCoeffMemExpBound] at hMulNonnegIdentity_34 ⊢; linarith
  · linarith
  · linarith
  · rw [← Real.rpow_natCast_mul hn0Impl]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [le_max_left C₃ 0, le_max_right C₃ 0])

theorem logBound_346 : ∀ (c₂ CP ϑ : ℝ), 0 < ϑ → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m G e₀ : ℕ, m ≤ n →
      (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 → (e₀ : ℝ) ≤ CP * n * Real.log n →
      ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ n * Real.log x ^ 2 :=
  fun c₂ CP ϑ hValuePos_4 => RpowInvRpowIsLittleOPowLogIdAtTopTheory.logBound_172 c₂ CP ϑ hValuePos_4

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
