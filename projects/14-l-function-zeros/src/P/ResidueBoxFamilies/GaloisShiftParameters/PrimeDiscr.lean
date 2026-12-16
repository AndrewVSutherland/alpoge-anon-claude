module

public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries5
public import P.ResidueBoxFamilies.GaloisShiftParameters.TendstoLogAtTopOneLeRpow
public import P.ResidueBoxFamilies.GaloisShiftParameters.ToNat
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries3

@[expose] public section

noncomputable section

namespace ArtinLSeries
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl Filter
variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem primeDiscr_3 (hw : ZeroFreeHalfPlane.Field.QuantitativeImpl.AlgebraMapCondition_11 L) (hh : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) (hc : QuantitativeCondition_3 L)
    (hl : QuantitativeLogCondition L) : PowerSeriesCondition (ZeroFreeHalfPlane.frobeniusWeight L) := by
  classical
  intro β filterInProof_54 hAddBound_15
  obtain ⟨w₀, -⟩ := hw 0
  set β₁ : ℝ := min β (1 / 100) / 2 with minInProof_34
  have hMinpolyDistinct : 0 < min β (1 / 100) := lt_min filterInProof_54 (by norm_num)
  have hGaloisField : 0 < β₁ := by positivity
  have hMinLeRightIdentity_10 : β₁ ≤ 1 / 100 := by have := min_le_right β (1 / 100); rw [minInProof_34]; linarith
  have hMinLeLeftIdentity_14 : β₁ ≤ β / 2 := by have := min_le_left β (1 / 100); rw [minInProof_34]; linarith
  obtain ⟨c₁, hGaloisField_2, hc₁, hcol⟩ := hc w₀ β₁ hGaloisField hMinLeRightIdentity_10
  obtain ⟨K₀, hGaloisField_3, A, hAddLePow_3⟩ := SubTranscendentalCondition.existsLogNeZero_2 L hl w₀ filterInProof_54 hAddBound_15
  set Cc : ℝ := max hGaloisField_2 0 with systemMvPolynomial
  set maxInProof_140 : ℝ := max hGaloisField_3 0 with maxInProof_139
  have hCc : 0 ≤ Cc := le_max_right _ _
  have hLeMaxRightIdentity_35 : 0 ≤ maxInProof_140 := le_max_right _ _
  refine ⟨c₁ / 2, by positivity, Cc + 1, K₀, ?_⟩
  intro ε hε hFabInProof δ hδ powerSeries
  obtain ⟨h₀, hh₀, hcol⟩ := hcol ε (δ / 2) hε (by positivity) (A + 2)
  obtain ⟨a', c₂, hcol⟩ := hcol (h₀ + 1)
  set reprInProof : ℝ := 3 * |a'| + h₀ + 8 with reprInProof_7
  obtain ⟨c₃, hAddLePow_3⟩ := hAddLePow_3 reprInProof
  set c : ℕ := max c₂ c₃ + ⌈|A|⌉₊ + ⌈3 * |a'|⌉₊ + ⌈h₀⌉₊ + 45 with hCEqAdd
  obtain ⟨c', hmjImpl⟩ := SubTranscendentalCondition.existsNNRealNeZero L hh c
  obtain ⟨B, logHeightLeFinrank⟩ := SubTranscendentalCondition.expLePow_8 L w₀ c c' (by omega)
  obtain ⟨x₁, hcol⟩ := hcol B
  obtain ⟨x₂, hAddLePow_3⟩ := hAddLePow_3 B
  set d : ℝ := ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) with vecMulVecInProof_2
  set derivationInProof_6 : ℝ := ((Fintype.card w₀.D : ℕ) : ℝ) with derivationCard
  have hd0Impl : 0 ≤ d := Nat.cast_nonneg _
  have hDerivationEqCastNonneg : 0 ≤ derivationInProof_6 := Nat.cast_nonneg _
  have hcR : (3 : ℝ) * |a'| + 45 ≤ c := by
    have h1 := Nat.le_ceil (3 * |a'|)
    have h2 : ⌈3 * |a'|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈3 * |a'|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have hCNotMemAdjoin : |A| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |A|
    have h2 : ⌈|A|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈|A|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have hDimEqHj : 45 ≤ c := by omega
  have hAddEqBy_185 : h₀ + 1 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil h₀
    have h2 : ⌈h₀⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈h₀⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have hPowEqPowLePowRight_16 : max c₂ c₃ ≤ c := by omega
  have e1 := SubTranscendentalCondition.oneLtLog_4 hh₀ (show (0 : ℝ) < min (β₁ / 2) (1 / 50) by positivity)
  have e2 := SubTranscendentalCondition.powLeLog_27 (d := d) (a' := a') (h₀ := h₀) (c := (c : ℝ)) filterInProof_54 hd0Impl hCc
    (by linarith [abs_nonneg a']) hh₀
  have e3Impl := SubTranscendentalCondition.supportBound_4 (A := A) (ε := ε) (δ := δ) (Cc := Cc)
    (K := (1 + Cc) * (maxInProof_140 + d ^ 2)) (d := d) (c := (c : ℝ)) hε hFabInProof hδ hCNotMemAdjoin
  have e4 := SubTranscendentalCondition.hLeExp (B := B) (c := c) (c' := c') (d := derivationInProof_6) (by omega) hDerivationEqCastNonneg
  obtain ⟨x, ⟨⟨⟨⟨hsx, hstepImpl⟩, hcountImpl⟩, finsuppSingle_53⟩, hmodImpl⟩, hSubalgebraEqLeTrans_7⟩ :=
    ((((logHeightLeFinrank.and e1).and e2).and e3Impl).and e4).and
      (eventually_ge_atTop (max (max x₁ x₂) (Real.exp powerSeries))) |>.exists
  obtain ⟨w, sc, h, hLogBoundIdentity_4, hEvalGtInl, hex, hInlEqBy, hh1Impl, hCardEqBy_2, hsetImpl, hspecInProof⟩ := hsx
  obtain ⟨hx1, hHstep, hHstep_2, hHstep_3, hK1, hKx⟩ := hstepImpl
  obtain ⟨hErrBound, hLogEqBy_48, hCardEqBy_8, hHceil_3, hceil, logInProof_152⟩ := finsuppSingle_53
  obtain ⟨hq1Impl, hq2Impl, hLogLePow_13, hByIdentity_39⟩ := hmodImpl
  have hx0 : 0 < x := by linarith
  have hLeTransIdentity_164 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hSubalgebraEqLeTrans_7
  have hLeTransIdentity_152 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hSubalgebraEqLeTrans_7
  have hExpEqLeTrans_3 : Real.exp powerSeries ≤ x := le_trans (le_max_right _ _) hSubalgebraEqLeTrans_7
  have hLogEqLogPos_4 : 0 < Real.log x := Real.log_pos hx1
  set K : ℕ := ⌈x ^ h₀ * Real.log x⌉₊ with hLogIdentity_4
  set η : ℝ := SubTranscendentalCondition.subInProof_40 h₀ x with antidiagonalTupleInProof_5
  have algebraMapInProof_176 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have expInProof_150 : (K : ℝ) * η = Real.log x := by
    rw [antidiagonalTupleInProof_5, SubTranscendentalCondition.subInProof_40, ← hLogIdentity_4]
    field_simp
  have hValueNonneg_21 : 0 < η := by
    have : (0 : ℝ) < K := by exact_mod_cast hK1
    rw [antidiagonalTupleInProof_5, SubTranscendentalCondition.subInProof_40, ← hLogIdentity_4]
    positivity
  have hMinLeLeftIdentity_19 : η ≤ β₁ / 2 := hHstep_3.trans (min_le_left _ _)
  have hLe_62 : η ≤ 1 / 50 := hHstep_3.trans (min_le_right _ _)
  obtain ⟨m, hm0, hm1, hm2Impl⟩ := SubTranscendentalCondition.mNePow ⌈2 * x ^ (|a'| + 1)⌉₊
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hUnivEqBy : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm0]
  set NF : ℝ := ((2 ^ m : ℕ) : ℝ) with galoisField_2
  have hPowEqLeCeil_18 : 2 * x ^ (|a'| + 1) ≤ NF := (Nat.le_ceil _).trans (by rw [galoisField_2]; exact_mod_cast hm1)
  have hPowEqBy_257 : NF ≤ 4 * x ^ (|a'| + 1) + 4 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * x ^ (|a'| + 1) by positivity)
    have h2 : NF ≤ 2 * (⌈2 * x ^ (|a'| + 1)⌉₊ : ℝ) + 2 := by
      rw [galoisField_2]
      exact_mod_cast hm2Impl
    linarith
  obtain ⟨hAevalEqZero, conjInProof_2, hcnt, hcTImpl, hsq⟩ := hcountImpl NF hPowEqLeCeil_18 hPowEqBy_257
  have listHeightLog : 0 < h := by linarith
  let g : TendstoFinsetSumCondition := ⟨h, η, K, listHeightLog, hValueNonneg_21, hLe_62⟩
  set q : ℕ := ⌈Real.exp (x ^ 2)⌉₊ with rangePolynomial_2
  haveI : NeZero q := ⟨(Nat.ceil_pos.mpr (Real.exp_pos _)).ne'⟩
  let hAlgOfSize : ℕ → Prop := fun n => x ^ ε ≤ n ∧ (n : ℝ) ≤ x ^ (0.9 : ℝ)
  let nR : ℕ → ℕ := fun n => if hAlgOfSize n then n else ⌈x ^ ε⌉₊
  have hnR : ∀ n, hAlgOfSize (nR n) := by
    intro n
    by_cases hn : hAlgOfSize n
    · simp only [nR, if_pos hn]
      exact hn
    · simp only [nR, if_neg hn]
      exact ⟨Nat.le_ceil _, hceil⟩
  have hC := fun n => hcol x hLeTransIdentity_164 η hHstep hHstep_2 (nR n) (hnR n).1 (hnR n).2
  choose CutOutInWeightContainsSpecial Bc matrixValuationSubring hCastLeIdentity_2 hP using hC
  set Q : ℕ → ℕ := fun n => 2 ^ m / CutOutInWeightContainsSpecial n with hQEqAdd
  have hy : ∀ n, Nonempty (Fin (CutOutInWeightContainsSpecial n) × Fin (Q n) ↪ GaloisField 2 m) := by
    intro n
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hUnivEqBy]
    exact Nat.mul_div_le (2 ^ m) (CutOutInWeightContainsSpecial n)
  let constInProof : ∀ n, Fin (CutOutInWeightContainsSpecial n) → ℤ → ℕ := fun n t k => if hAlgOfSize n then matrixValuationSubring n t k else 0
  let finiteIndexInProof_62 : ∀ n, Fin (Bc n) → Bool → ℤ → ℕ := fun n t b k => if hAlgOfSize n then hCastLeIdentity_2 n t b k else 0
  let D : SubTranscendentalCondition.InjectiveNumData (GaloisField 2 m) :=
    ⟨CutOutInWeightContainsSpecial, Bc, Q, constInProof, finiteIndexInProof_62, fun n => (hy n).some, fun n => (hy n).some.injective⟩
  set naturalInProof_56 : ℕ := SubTranscendentalCondition.toNatInProof_7 β₁ η with toNatInProof_19
  have hCoeffConditionFam_2 : ∀ n, hAlgOfSize n → nR n = n := fun n hn => if_pos hn
  have hend : (naturalInProof_56 : ℝ) * η < β₁ + η :=
    (SubTranscendentalCondition.toNatNonneg hGaloisField hValueNonneg_21 ((hP 0).2.2.2.1 ⟨0, (hP 0).1⟩)).2
  have depInProof_135 : (naturalInProof_56 : ℝ) * η + η ≤ β := by linarith
  have hgleImpl : ∀ n t k, D.g n t k ≤ n := by
    intro n t k
    show (if hAlgOfSize n then matrixValuationSubring n t k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.1 t).1 k
      rwa [hCoeffConditionFam_2 n hn] at this
    · exact Nat.zero_le _
  have hByIdentity_781 : ∀ n t b k, D.g' n t b k ≤ n := by
    intro n t b k
    show (if hAlgOfSize n then hCastLeIdentity_2 n t b k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.2.1 t b).1 k
      rwa [hCoeffConditionFam_2 n hn] at this
    · exact Nat.zero_le _
  have hByIdentity_535 : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56 := by
    intro n t k hk
    have hk' : matrixValuationSubring n t k ≠ 0 ∧ hAlgOfSize n := by
      by_cases hn : hAlgOfSize n
      · exact ⟨by simpa [D, constInProof, hn] using hk, hn⟩
      · exact absurd (by simp [D, constInProof, hn]) hk
    exact (SubTranscendentalCondition.toNatNonneg hGaloisField hValueNonneg_21 ((hP n).2.2.2.1 t)).1 k hk'.1
  have hByIdentity_563 : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56 := by
    intro n t b k hk
    have hk' : hCastLeIdentity_2 n t b k ≠ 0 ∧ hAlgOfSize n := by
      by_cases hn : hAlgOfSize n
      · exact ⟨by simpa [D, finiteIndexInProof_62, hn] using hk, hn⟩
      · exact absurd (by simp [D, finiteIndexInProof_62, hn]) hk
    exact (SubTranscendentalCondition.toNatNonneg hGaloisField hValueNonneg_21 ((hP n).2.2.2.2.1 t b)).1 k hk'.1
  have hxa : x ^ a' ≤ x ^ (|a'| + 1) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [le_abs_self a'])
  have hPowEqBy_406 : ∀ n, 2 * CutOutInWeightContainsSpecial n ≤ 2 ^ m := by
    intro n
    have h1 := (hP n).2.2.1
    have h2 : (CutOutInWeightContainsSpecial n : ℝ) ≤ x ^ a' := by
      have : ((CutOutInWeightContainsSpecial n + Bc n : ℕ) : ℝ) = CutOutInWeightContainsSpecial n + Bc n := by push_cast; ring
      have h3 : (0 : ℝ) ≤ Bc n := Nat.cast_nonneg _
      linarith
    have h4 : ((2 * CutOutInWeightContainsSpecial n : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have := hPowEqLeCeil_18
      rw [galoisField_2] at this
      push_cast at this ⊢
      linarith
    exact_mod_cast h4
  have hLogIdentity_3 : β ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hok : SubTranscendentalCondition.SubalgebraBoundGSuppLogPosStartData D naturalInProof_56 K₀ η β :=
    ⟨hValueNonneg_21, hgleImpl, hByIdentity_781, hByIdentity_535, hByIdentity_563, by linarith, hLogIdentity_3, by linarith⟩
  let φ : (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℕ → ℝ := fun τ b n j =>
    if hAlgOfSize n then SubTranscendentalCondition.cardInProof_34 (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (SubTranscendentalCondition.artinLSeries_18 D naturalInProof_56) D.ρ τ b n j
    else 0
  have hT0Impl : powerSeries ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos powerSeries) hExpEqLeTrans_3; rwa [Real.log_exp] at this
  refine ⟨Real.log x, hT0Impl, η, hValueNonneg_21, by linarith, φ, ?_, ?_, ?_, ?_⟩
  · intro τ b n k
    show 0 ≤ (if hAlgOfSize n then _ else 0) ∧ (if hAlgOfSize n then _ else 0) ≤ (n : ℝ)
    split_ifs with hn
    · exact SubTranscendentalCondition.valueNonneg_192 D naturalInProof_56 hgleImpl τ b n k
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro τ b n k hk
    show (if hAlgOfSize n then _ else 0) = 0
    split_ifs with hn
    · refine SubTranscendentalCondition.sumEqZeroMulZero D naturalInProof_56 (fun n t k h => (hByIdentity_535 n t k h).1) τ b n k ?_
      have h1 : ((naturalInProof_56 : ℝ) + 1) * η < ((k : ℝ) + 1) * η := by linarith
      have h2 : (naturalInProof_56 : ℝ) < k := by
        have := lt_of_mul_lt_mul_right h1 hValueNonneg_21.le
        linarith
      exact_mod_cast h2.le
    · rfl
  · intro τ b n hn1 hn2
    have hn : hAlgOfSize n := by
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at hn1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at hn2
        exact hn2
    have hsum : ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k =
        ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
          SubTranscendentalCondition.cardInProof_34 (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (SubTranscendentalCondition.artinLSeries_18 D naturalInProof_56) D.ρ τ b n k :=
      Finset.sum_congr rfl fun k _ => if_pos hn
    have hJImpl : naturalInProof_56 ≤ ⌊β / η⌋₊ + 1 := by
      have h1 : (naturalInProof_56 : ℝ) ≤ β / η := by
        rw [le_div_iff₀ hValueNonneg_21]
        linarith
      have h2 := Nat.le_floor h1
      omega
    rw [hsum, SubTranscendentalCondition.sumMemRange_11 D hValueNonneg_21 n (fun t k h => hByIdentity_535 n t k h) (hP n).1 _ hJImpl τ b]
    have hENNRealGt : c₁ * n ≤ icoInProof_2 β₁ η (D.g n) := by
      have h1 := (hP n).2.2.2.2.2.1
      have h2 : D.g n = matrixValuationSubring n := by funext t k; exact if_pos hn
      rw [h2]
      rwa [hCoeffConditionFam_2 n hn] at h1
    have hCoeffMembership : 2 ^ m ≤ 2 * (Q n * CutOutInWeightContainsSpecial n) := by
      have h1 : 2 ^ m < 2 ^ m / CutOutInWeightContainsSpecial n * CutOutInWeightContainsSpecial n + CutOutInWeightContainsSpecial n := Nat.lt_div_mul_add (by have := (hP n).1; omega)
      show 2 ^ m ≤ 2 * (2 ^ m / CutOutInWeightContainsSpecial n * CutOutInWeightContainsSpecial n)
      have h2 := hPowEqBy_406 n
      generalize 2 ^ m / CutOutInWeightContainsSpecial n * CutOutInWeightContainsSpecial n = P at h1 ⊢
      omega
    have hF : (Fintype.card (GaloisField 2 m) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by rw [hUnivEqBy]
    have hF0 : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hPowIdentity_516 : ((2 ^ m : ℕ) : ℝ) ≤ 2 * ((D.Q n * D.CutOutInWeightContainsSpecial n : ℕ) : ℝ) := by exact_mod_cast hCoeffMembership
    rw [hF]
    have hExpBound_9 : (1 : ℝ) / 2 ≤ ((D.Q n * D.CutOutInWeightContainsSpecial n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hF0]
      linarith
    calc c₁ / 2 * (n : ℝ) = 1 / 2 * (c₁ * n) := by ring
      _ ≤ ((D.Q n * D.CutOutInWeightContainsSpecial n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) * icoInProof_2 β₁ η (D.g n) :=
        mul_le_mul hExpBound_9 hENNRealGt (by positivity) (by positivity)
  · intro ι _ lab num start hnum hIcoInclusion hdisj
    have hNumEqDen : ∀ i, hAlgOfSize (num i) := fun i => by
      obtain ⟨h1, h2⟩ := hnum i
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at h1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at h2
        exact h2
    have hcs : belowHsupp η φ lab num start = belowHsupp η
        (SubTranscendentalCondition.cardInProof_34 (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (SubTranscendentalCondition.artinLSeries_18 D naturalInProof_56) D.ρ) lab num start := by
      funext τ u
      unfold belowHsupp
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      funext j
      exact if_pos (hNumEqDen i)
    rw [hcs]
    have hhx : h ≤ h * x := le_mul_of_one_le_right listHeightLog.le hx1.le
    have hs0 := hsetImpl h le_rfl hhx
    have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
    have isPreconnectedInProof_12 : sc.T = x ^ (c : ℝ) := by rw [hEvalGtInl, Real.rpow_natCast]
    have hxc : x ≤ x ^ c := le_self_pow₀ hx1.le (by omega)
    have hLogEqBy_5 : Real.log x ≤ x ^ c := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have hD : ((Fintype.card w.D : ℕ) : ℝ) = derivationInProof_6 := by
      rw [derivationCard]
      exact congrArg (fun H : ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData L => ((Fintype.card H.D : ℕ) : ℝ)) hLogBoundIdentity_4
    have hIsFractionRingIdentity : sc.τ = (sc.T ^ (4 * c + 4))⁻¹ := by
      have : ((sc.T ^ c)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * c + 4))⁻¹ := by
        rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
        ring_nf
      rw [hInlEqBy, hex, this]
    have hAddEqLeTrans : sc.τ ≤ (sc.T ^ (4 * c + 4))⁻¹ := le_of_eq hIsFractionRingIdentity
    have hNNRealMeasurableCondition : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal, (∀ τ, MeasurableCondition sc.n (a τ)) →
        (∀ τ, g.LamCondition (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.MulSemiringActionCarrier sc q a) := by
      intro a ha hon hle
      have hOneLeMul_2 : (g.K : ℝ) ≤ sc.T := by
        show (K : ℝ) ≤ sc.T
        rw [isPreconnectedInProof_12]
        exact hKx.trans (Real.rpow_le_rpow_of_exponent_le hx1.le hAddEqBy_185)
      have hExpEqBy_84 : Real.exp (g.K * g.η) ≤ sc.T := by
        show Real.exp (K * η) ≤ sc.T
        rw [expInProof_150, Real.exp_log hx0, hEvalGtInl]
        exact hxc
      obtain ⟨hW, hG, hArithmeticActionMemSubmodule⟩ := hspecInProof g le_rfl hhx hOneLeMul_2 hExpEqBy_84
      have hq := (hByIdentity_39 sc.Y h hs0.hLogBound_5 listHeightLog hCardEqBy_2)
      refine hmjImpl w sc g (le_of_eq hex.symm) hW hG hAddEqLeTrans hArithmeticActionMemSubmodule a q ha hon hle ?_ ?_ ?_
      · rw [hs0.n_eq, hEvalGtInl]
        exact_mod_cast hq.1
      · rw [hs0.n_eq, hD, hIsFractionRingIdentity, hEvalGtInl]
        exact_mod_cast hq.2
      · rw [hD, hEvalGtInl]
        exact_mod_cast hLogLePow_13
    have hArtinLSeriesIdentity_11 : ((naturalInProof_56 : ℕ) : ℤ) = artinLSeries_8 β₁ η := by
      rw [toNatInProof_19, SubTranscendentalCondition.toNatInProof_7]
      exact Int.toNat_of_nonneg (Int.ceil_nonneg (div_nonneg hGaloisField.le hValueNonneg_21.le))
    have naturalInProof_71 : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ,
        IndepConditionNumberFieldIsGalois w c B x sc h' → ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.CutOutInWeightContainsSpecial n) ⊕ Fin (D.Bc n),
          w.MulSemiringActionCarrier sc ((fun _ => q) ν)
            fun τ' => MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (inlInr_24 L (D.g n) (D.g' n) τ ν τ')) h' η,
        SubmoduleExpIdentityCondition_2 w J (x ^ a')
          (h' * (∑ ν : Fin (D.CutOutInWeightContainsSpecial n) ⊕ Fin (D.Bc n), ∑ τ' : L ≃ₐ[ℚ] L,
              MatrixInProof.wt (MatrixInProof.matrixInProof_42 (inlInr_24 L (D.g n) (D.g' n) τ ν τ')) η n 0 naturalInProof_56) *
              Real.log q +
            D.CutOutInWeightContainsSpecial n * h' * n ^ 2 * (Cc * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))) := by
      intro n hn1 hn2 h' hs' τ
      have hn : hAlgOfSize n := ⟨hn1, hn2⟩
      have hgn : D.g n = matrixValuationSubring n := by funext t k; exact if_pos hn
      have hCastLeIdentity_3 : D.g' n = hCastLeIdentity_2 n := by funext t b k; exact if_pos hn
      rw [hgn, hCastLeIdentity_3]
      intro J
      have xleInProof_2 := (hP n).2.2.2.2.2.2 w hLogBoundIdentity_4 sc h'
        (SubTranscendentalCondition.coefficientNormPowLePowRight_2 L (le_of_max_le_left hPowEqPowLePowRight_16) hx1.le hs') τ q hq1Impl hq2Impl J
      rw [hCoeffConditionFam_2 n hn] at xleInProof_2
      refine SubTranscendentalCondition.finMean L xleInProof_2 le_rfl ?_ le_rfl
      rw [hArtinLSeriesIdentity_11]
      have hExpEqMulPos : 0 ≤ h' := le_trans (pow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _) hs'.hPowLeH
      have hLeTransIdentity_3 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1.le hε.le).trans hn1
      have hLogLeAdd_2 : 0 ≤ Real.log n := Real.log_nonneg hLeTransIdentity_3
      gcongr
      exact le_max_left _ _
    have hReprIdentity_3 : x ^ (-reprInProof) ≤ η :=
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by rw [reprInProof_7]; linarith [abs_nonneg a'])).trans hHstep
    have carrierInProof_34 := hAddLePow_3 x hLeTransIdentity_152 η hReprIdentity_3 hLe_62 K expInProof_150 w hLogBoundIdentity_4 sc h
      (SubTranscendentalCondition.coefficientNormPowLePowRight_2 L (le_of_max_le_right hPowEqPowLePowRight_16) hx1.le hs0) q hq1Impl hq2Impl
    have hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ sc.T := hs0.algebraMapLeS.trans (by rw [hEvalGtInl]; exact hLogEqBy_5)
    have hAlgebraMapLeLog : w.algebraMapInProof ≤ Real.log x := by
      rcases le_or_gt w.algebraMapInProof 1 with h1 | h1
      · linarith
      · exact (le_self_pow₀ h1.le (by norm_num : (10 : ℕ) ≠ 0)).trans hs0.algebraMapLeS
    have hΛ : sc.T ^ 40 ≤ sc.ω.Λ := by
      have h1 := hs0.hPowBound
      have h2 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) hh1Impl
      calc sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
        _ ≤ (h * sc.T) ^ c := pow_le_pow_left₀ (by linarith) h2 c
        _ ≤ sc.ω.Λ := h1
    have logInProof_175 : Real.log x * sc.T ^ 3 / (h * x) +
        (1 + d * (Real.log x / β + 1) * Cc) / Real.sqrt x ≤ x ^ ε := by
      have coefficientNormMvPolynomial : sc.T ^ 3 ≤ h := (pow_le_pow_right₀ coefficientNormInProof (by omega : 3 ≤ c)).trans hs0.hPowLeH
      have h1 : Real.log x * sc.T ^ 3 / (h * x) ≤ Real.log x / x := by
        rw [div_le_div_iff₀ (mul_pos listHeightLog hx0) hx0]
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coefficientNormMvPolynomial hLogEqLogPos_4.le) hx0.le
        calc Real.log x * sc.T ^ 3 * x ≤ Real.log x * h * x := h3
          _ = Real.log x * (h * x) := by ring
      have h2 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx1.le hε.le
      linarith [hsq]
    exact SubTranscendentalCondition.artinLSeries_49 L w sc g q D hx1 rfl rfl expInProof_150 hok listHeightLog hε hδ hCc hLeMaxRightIdentity_35 hsetImpl hNNRealMeasurableCondition naturalInProof_71
      (fun ν β' _ _ _ _ detEqFromCols h1 h2 h3 st nm ψ h4 h5 h6Impl h7 h8Impl D' J hJImpl => by
        refine (carrierInProof_34 ν β' detEqFromCols h1 h2 h3 st nm ψ h4 h5 h6Impl h7 h8Impl D' J hJImpl).trans ?_
        have h9Impl : 0 ≤ ∑ n, (nm n : ℝ) ^ 2 * Real.exp (-((st n : ℝ) * η)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have h10Impl := mul_le_mul_of_nonneg_right (le_max_left hGaloisField_3 0) h9Impl
        linarith)
      (fun n => ⟨(hP n).1, by rw [hUnivEqBy]; exact hPowEqBy_406 n⟩)
      (fun n => by show 2 ^ m / CutOutInWeightContainsSpecial n = _; rw [hUnivEqBy])
      (fun n => (hP n).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
      hgleImpl depInProof_135 filterInProof_54 le_rfl hAevalEqZero (by rw [hUnivEqBy]; exact conjInProof_2) (by rw [hUnivEqBy]; exact hcnt)
      (by rw [hUnivEqBy, isPreconnectedInProof_12]; exact hcTImpl)
      (by have h1 := (hP 0).2.2.1; have h0 : (1 : ℝ) ≤ CutOutInWeightContainsSpecial 0 := (by exact_mod_cast (hP 0).1)
          push_cast at h1; linarith [(Nat.cast_nonneg (Bc 0) : (0 : ℝ) ≤ _)])
      hAlgebraMapLeT hAlgebraMapLeLog hΛ (by rw [isPreconnectedInProof_12]; exact hErrBound)
      (fun n hn => hLogEqBy_48.trans (by
        have := Real.log_le_log (Real.rpow_pos_of_pos hx0 ε) hn
        rwa [Real.log_rpow hx0] at this))
      (fun n hn => by
        have h1 : d * Cc * Real.log x ≤ δ / 2 * n :=
          hCardEqBy_8.trans (mul_le_mul_of_nonneg_left hn (by positivity))
        calc d * Cc * Real.log x ^ 2 = (d * Cc * Real.log x) * Real.log x := by ring
          _ ≤ (δ / 2 * n) * Real.log x := mul_le_mul_of_nonneg_right h1 hLogEqLogPos_4.le
          _ = δ / 2 * Real.log x * n := by ring)
      hHceil_3 logInProof_175 ι lab num start hNumEqDen hIcoInclusion hdisj

end ArtinLSeries
