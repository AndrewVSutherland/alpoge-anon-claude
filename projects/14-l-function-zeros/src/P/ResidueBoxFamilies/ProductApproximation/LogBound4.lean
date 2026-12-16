module
public import P.ResidueBoxFamilies.ProductApproximation.PowLeNames
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane

set_option maxHeartbeats 800000 in
theorem logBound_198 : ∀ (C₀ c : ℕ) (ϑ K B : ℝ), 0 < ϑ → 1 ≤ C₀ → 1 ≤ c → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ {ce : ℕ} {b₀ b a x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {M : ℕ},
    x₀ ≤ x → RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce (c * ⌈b⌉₊) B x sc h → x ^ ϑ ≤ sc.n → (sc.n : ℝ) ≤ x ^ (0.95 : ℝ) →
    2 ≤ b₀ → b₀ ≤ b → a ≤ b → x ^ (-a) ≤ η → η ≤ x ^ (-(C₀ * b₀)) → (M : ℝ) ≤ x ^ b →
    MetricSpaceCountablePolynomialDep ce c C₀ B x (x ^ b₀) (x ^ b) sc h η M ∧
      K * Real.log x ^ 2 * Real.log (h * sc.T) ^ 2 ≤ sc.n := by
  intro C₀ c ϑ K B hValuePos_4 hC₀ hc
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 8 / ϑ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 + 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have hK1 : 1 ≤ |K| + 1 := by linarith [abs_nonneg K]
  have hB1 : 1 ≤ B ^ 2 + 1 := by linarith [sq_nonneg B]
  have hD1 : 1 ≤ (D + 1) ^ 4 := one_le_pow₀ (by linarith)
  have hDD : D ≤ (D + 1) ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ D + 1) (by norm_num))
  have htargetInProof : |B| ≤ B ^ 2 + 1 := by nlinarith [sq_abs B, abs_nonneg B]
  have hP0 : 0 ≤ (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 := by positivity
  have hR2Impl : 2 ≤ R := by rw [hR]; linarith
  refine ⟨max (max 100 (20 * (|B| + 1))) (R ^ (8 / ϑ)),
    le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro ce b₀ b a x sc h η M hx hS hnl hnuImpl hb₀ hAddEqFrame hab hLamEqLeMaxOfLeRight hByIdentity_6 hM
  have hLeTransIdentity_6 : 100 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxB : 20 * (|B| + 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxR : R ^ (8 / ϑ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL0Impl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hOneLeLog : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = x ^ (ϑ / 8) := ⟨_, rfl⟩
  have hSpecEqFromSpec : R ≤ u := by
    have h1 : (R ^ (8 / ϑ)) ^ (ϑ / 8) ≤ x ^ (ϑ / 8) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hxR (by positivity)
    rwa [← Real.rpow_mul (by linarith), show 8 / ϑ * (ϑ / 8) = 1 by field_simp, Real.rpow_one, ← hu] at h1
  have hu1 : 1 ≤ u := by linarith
  have hValueNonneg_33 : Real.log x ≤ D * u := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (ϑ / 8) by positivity)
    rw [Real.log_rpow hx0, ← hu] at h1
    calc Real.log x = D * (ϑ / 8 * Real.log x) := by rw [hD]; field_simp
      _ ≤ D * u := mul_le_mul_of_nonneg_left (by linarith) hD0.le
  have hPowEqOneLeRpow_2 : x ^ ϑ = u ^ 8 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have hCardEqBy_14 : u ^ 2 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  have hPowEqPowLePowRight_149 : u ^ 5 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  have hPowEqMulLeMulOfNonnegLeft : u ^ 8 ≤ sc.n := hPowEqOneLeRpow_2 ▸ hnl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hS.hPowLeH
  have hhT : 0 < h * sc.T := by positivity
  have hLogEqLogNonneg_27 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hceil : (2 : ℝ) ≤ ⌈b⌉₊ := le_trans (by linarith) (Nat.le_ceil b)
  have hk : ((c * ⌈b⌉₊ : ℕ) : ℝ) * Real.log (h * sc.T) ≤ Real.log sc.Y := by
    have h1 : (h * sc.T) ^ (c * ⌈b⌉₊) ≤ sc.Y := hS.mulBoundInProof_2.trans sc.logLe_2
    have h2 := Real.log_le_log (pow_pos hhT _) h1
    rwa [Real.log_pow] at h2
  have hSubmoduleDepMembership : Real.log sc.Y ≤ |B| * Real.log x :=
    hS.hLogBound_5.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hL0Impl)
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcb : (c : ℝ) ≤ ((c * ⌈b⌉₊ : ℕ) : ℝ) := by
    push_cast; nlinarith
  have hLogIdentity_223 : c * Real.log (h * sc.T) ≤ |B| * Real.log x :=
    (mul_le_mul_of_nonneg_right hcb hLogEqLogNonneg_27).trans (hk.trans hSubmoduleDepMembership)
  have logInProof_166 : Real.log (h * sc.T) ≤ |B| * Real.log x :=
    (le_mul_of_one_le_left hLogEqLogNonneg_27 hc1).trans hLogIdentity_223
  have hLogEqMulNonneg_16 : 0 ≤ |B| * Real.log x := mul_nonneg (abs_nonneg B) hL0Impl
  have hMulEqBy_198 : |B| * D ≤ R := by
    have h1 : |B| * D ≤ (B ^ 2 + 1) * (D + 1) ^ 4 := mul_le_mul htargetInProof hDD hD0.le (by positivity)
    have h2 : (B ^ 2 + 1) * (D + 1) ^ 4 ≤ (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hK1
    rw [hR]; linarith
  have hLogEqBy_278 : |B| * Real.log x ≤ sc.n := by
    calc |B| * Real.log x ≤ |B| * (D * u) := mul_le_mul_of_nonneg_left hValueNonneg_33 (abs_nonneg B)
      _ = (|B| * D) * u := by ring
      _ ≤ u * u := mul_le_mul_of_nonneg_right (hMulEqBy_198.trans hSpecEqFromSpec) (by linarith)
      _ = u ^ 2 := by ring
      _ ≤ sc.n := hCardEqBy_14.trans hPowEqMulLeMulOfNonnegLeft
  have hLogEqBy_73 : Real.log x ≤ 20 * x ^ (0.05 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (0.05 : ℝ) by positivity)
    rw [Real.log_rpow hx0] at h1
    linarith
  have hx2 : x * x = x ^ (2 : ℕ) := by ring
  have logInProof_151 : (sc.n : ℝ) * Real.log sc.Y ≤ x ^ (2 : ℕ) := by
    have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have hxx : x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ) = x := by
      rw [← Real.rpow_add hx0]; norm_num
    calc (sc.n : ℝ) * Real.log sc.Y ≤ sc.n * (|B| * Real.log x) := mul_le_mul_of_nonneg_left hSubmoduleDepMembership hn0Impl
      _ ≤ x ^ (0.95 : ℝ) * (|B| * Real.log x) := mul_le_mul_of_nonneg_right hnuImpl hLogEqMulNonneg_16
      _ ≤ x ^ (0.95 : ℝ) * (|B| * (20 * x ^ (0.05 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogEqBy_73 (abs_nonneg B)) (by positivity)
      _ = 20 * |B| * (x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ)) := by ring
      _ = 20 * |B| * x := by rw [hxx]
      _ ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
      _ = x ^ (2 : ℕ) := hx2
  have hLogEqBy_193 : Real.log (h * sc.T) ≤ x ^ (2 : ℕ) := by
    rw [← hx2]
    calc Real.log (h * sc.T) ≤ |B| * Real.log x := logInProof_166
      _ ≤ |B| * x := mul_le_mul_of_nonneg_left hOneLeLog (abs_nonneg B)
      _ ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
  have hPowEqBy_279 : ∀ {t : ℝ}, 2 ≤ t → x ^ (2 : ℕ) ≤ x ^ t := fun ht => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hRpowLeRpowOfExponentLe_4 := hPowEqBy_279 hb₀
  have hRpowLeRpowOfExponentLe_5 := hPowEqBy_279 (hb₀.trans hAddEqFrame)
  have hmarkedImpl : (100 : ℝ) ≤ x ^ (2 : ℕ) := by nlinarith
  have hValuePos_37 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hLamEqLeMaxOfLeRight
  have hcle : c ≤ c * ⌈b⌉₊ := Nat.le_mul_of_pos_right c (by exact_mod_cast (show (0 : ℝ) < ⌈b⌉₊ by linarith))
  have hstepImpl : RampProfiles.PowLeNamesEtaBoxData c (x ^ b) sc h η M :=
    { ge := hmarkedImpl.trans hRpowLeRpowOfExponentLe_5
      pow_le := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        refine le_trans ?_ hS.tEqLeSelfPowLe
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
        push_cast
        rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (Nat.le_ceil b) (by positivity)
      names := hM
      eta := by
        have h1 : η⁻¹ ≤ (x ^ (-a))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) hLamEqLeMaxOfLeRight
        rw [Real.rpow_neg hx0.le, inv_inv] at h1
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 hab)
      oneLeMulOfOneLeOfOneLe := logInProof_151.trans hRpowLeRpowOfExponentLe_5
      hT := hLogEqBy_193.trans hRpowLeRpowOfExponentLe_5
      subringMembershipIdentity := hValuePos_37
      arithmeticPos := by
        refine hByIdentity_6.trans (le_trans (Real.rpow_le_rpow_of_exponent_le hx1
          (show -((C₀ : ℝ) * b₀) ≤ -2 by
            have : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
            nlinarith)) ?_)
        rw [Real.rpow_neg hx0.le, Real.rpow_two, one_div]
        exact inv_anti₀ (by norm_num) (by nlinarith)
      hNBound := by
        have h1 : (2 : ℝ) ≤ sc.n := le_trans (by linarith) (((le_self_pow₀ hu1 (by norm_num)).trans hPowEqMulLeMulOfNonnegLeft))
        exact_mod_cast h1 }
  refine ⟨⟨PostCarrier.leTransMaxBound hx1 hcle hS, hstepImpl, hmarkedImpl.trans hRpowLeRpowOfExponentLe_4, Real.rpow_le_rpow_of_exponent_le hx1 hAddEqFrame,
    hValuePos_37, ?_, logInProof_151.trans hRpowLeRpowOfExponentLe_4, hLogEqBy_193.trans hRpowLeRpowOfExponentLe_4, hLogIdentity_223.trans hLogEqBy_278⟩, ?_⟩
  · rw [← Real.rpow_mul hx0.le, show b₀ * -(C₀ : ℝ) = -(C₀ * b₀) by ring]; exact hByIdentity_6
  ·
    have hsq : Real.log (h * sc.T) ^ 2 ≤ (|B| * Real.log x) ^ 2 := pow_le_pow_left₀ hLogEqLogNonneg_27 logInProof_166 2
    have frameInProof_5 : Real.log x ^ 4 ≤ (D * u) ^ 4 := pow_le_pow_left₀ hL0Impl hValueNonneg_33 4
    have hPowEqBy_634 : |K| * B ^ 2 * D ^ 4 ≤ R := by
      have h1 : |K| ≤ |K| + 1 := by linarith
      have h2 : B ^ 2 ≤ B ^ 2 + 1 := by linarith
      have h3 : D ^ 4 ≤ (D + 1) ^ 4 := pow_le_pow_left₀ hD0.le (by linarith) 4
      have h4 : |K| * B ^ 2 * D ^ 4 ≤ (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 :=
        mul_le_mul (mul_le_mul h1 h2 (sq_nonneg B) (by positivity)) h3 (by positivity) (by positivity)
      rw [hR]; linarith
    have hPowIdentity_10 : 0 ≤ u ^ 4 := by positivity
    calc K * Real.log x ^ 2 * Real.log (h * sc.T) ^ 2
        ≤ |K| * Real.log x ^ 2 * Real.log (h * sc.T) ^ 2 := by
          gcongr; exact le_abs_self K
      _ ≤ |K| * Real.log x ^ 2 * (|B| * Real.log x) ^ 2 := by gcongr
      _ = |K| * B ^ 2 * Real.log x ^ 4 := by rw [mul_pow, sq_abs]; ring
      _ ≤ |K| * B ^ 2 * (D * u) ^ 4 := by gcongr
      _ = (|K| * B ^ 2 * D ^ 4) * u ^ 4 := by ring
      _ ≤ R * u ^ 4 := mul_le_mul_of_nonneg_right hPowEqBy_634 hPowIdentity_10
      _ ≤ u * u ^ 4 := mul_le_mul_of_nonneg_right hSpecEqFromSpec hPowIdentity_10
      _ = u ^ 5 := by ring
      _ ≤ sc.n := hPowEqPowLePowRight_149.trans hPowEqMulLeMulOfNonnegLeft

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
