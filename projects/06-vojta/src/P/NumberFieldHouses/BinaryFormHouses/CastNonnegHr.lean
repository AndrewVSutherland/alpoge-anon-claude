import P.NumberFieldHouses.BinaryFormHouses.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.modularFormCard Arithmetic.AllDegreesForm

private lemma powBoundInProof_446 {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have hq2Impl : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have hr4 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma logLePow_68 {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have differentiableOnEqExp : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤ ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (powBoundInProof_446 (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have h6Impl : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem castNonnegHr (hC : NumberFieldLogCondition_3) (hL : NumberFieldNormFinrankCondition) : NumberFieldMvPolynomialCondition_60 := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH hOLeH R
  obtain ⟨hD, hμ, hByIdentity_30, hΛ, hLamIdentity_4⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ logInProof_25 F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hL0Impl : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have hlength : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLogEqBy_124 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤ logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) := by
    have hd1Impl : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have hLogEqBy_23 : 1 + Real.log (finrank ℚ F) ≤ logFinrank_3 F := by
      unfold logFinrank_3
      linarith
    exact (hLamIdentity_4 q).trans (mul_le_mul_of_nonneg_right hLogEqBy_23 (by linarith))
  have hE := logLePow_68 hr hH hΛ hByIdentity_30 hLogEqBy_124
  have ho : logFinrank_7 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + logFinrank_3 F) := rfl
  rw [← ho] at hE
  have hLogEqMulNonneg_20 : 0 ≤ (q : ℝ) * logInProof_25 F := mul_nonneg hq hℓ
  have hMeasurePrimeEqMulNonneg : 0 ≤ (r : ℝ) * logInProof_25 F := mul_nonneg (by linarith) hℓ
  have hLogEqMulNonneg_18 : 0 ≤ (r : ℝ) ^ 4 * logInProof_25 F := mul_nonneg (by positivity) hℓ
  have hqL : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq hL0Impl
  have hONonneg_2 : 0 ≤ logFinrank_7 q r F H := by linarith
  have listHeightLog : 0 ≤ h := hONonneg_2.trans hOLeH
  have coeffInProof_59 : 0 ≤ (q : ℝ) * h := mul_nonneg hq listHeightLog
  have hQMembership_3 : 0 ≤ (q : ℝ) * logFinrank_7 q r F H := mul_nonneg hq hONonneg_2
  have hLe_64 : 0 ≤ (K : ℝ) * h := mul_nonneg hK listHeightLog
  have depInProof_136 : 0 ≤ (K : ℝ) * logFinrank_7 q r F H := mul_nonneg hK hONonneg_2
  obtain ⟨hA0Impl, hMatrixEqRhs, -⟩ := hL F (evalInl j G z) (evalInl j G z) R.iffBasicOpen R.iffBasicOpen
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, h6Impl, h8Impl, h9Impl, hu⟩ := R.sizes
  have hφ := R.hInlBound
  have hIsRootEqMemRoots : varLocalHeight (z (.inl 2)) ≤ r * varLocalHeight (z (.inl 2)) :=
    le_mul_of_one_le_left (valueNonneg_7 _) (by linarith)
  have isPrimeMemOrMem : varLocalHeight (z (.inl 0)) ≤ h + logFinrank_7 q r F H := by linarith
  have infinitePlaceInProof_44 : (K : ℝ) * varLocalHeight (z (.inl 0)) ≤ K * (h + logFinrank_7 q r F H) := mul_le_mul_of_nonneg_left isPrimeMemOrMem hK
  have hAbvIdentity : h - logFinrank_7 q r F H ≤ normFinrank (z (.inl 0)) := by linarith
  have hKn : (K : ℝ) * (h - logFinrank_7 q r F H) ≤ K * normFinrank (z (.inl 0)) := mul_le_mul_of_nonneg_left hAbvIdentity hK
  have hLogEqMulLeMulOfNonnegLeft_4 : (r : ℝ) * varLocalHeight s₀ ≤ r * (2 * logInProof_25 F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have b0Impl : varLocalHeight (z (.inl 0)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b1Impl : varLocalHeight (z (.inl 1)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b2Impl : varLocalHeight (z (.inl 2)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b3Impl : varLocalHeight (z (.inl 3)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have phiInProof_2 : varLocalHeight (z (.inl 7)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b4Impl : varLocalHeight (z (.inl 4)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have pointSubmoduleLePow : varLocalHeight (z (.inl 5)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have phiInProof : varLocalHeight (z (.inl 6)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have aclInProof : varLocalHeight (z (.inl 8)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have reindexFromBlocks : varLocalHeight (z (.inl 9)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith, fun i => by linarith [R.coeff i]⟩,
    ⟨hA0Impl, by linarith⟩, ⟨isPrimeMemOrMem, by linarith, hAbvIdentity⟩, ⟨by linarith, by linarith⟩, by linarith [R.mvPolynomialInProof_4], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [b0Impl, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof, reindexFromBlocks]
  · linarith [hu i]

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl
