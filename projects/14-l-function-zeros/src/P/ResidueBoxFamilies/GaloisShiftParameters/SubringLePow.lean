module

public import P.ResidueBoxFamilies.GaloisShiftParameters.PowIdentity

@[expose] public section

noncomputable section

open Filter Real ArtinLSeries.GaloisConjugateShifts.LogbRpowAddTheory.LogDivLogIsLittleOLogRpowAtTopTheory

namespace ArtinLSeries.GaloisConjugateShifts.LogbRpowAddTheory.LogbExpandTheory

theorem finrankLeNcard (A aQ c₀ x : ℝ) (d n K : ℕ) (hA : 0 ≤ A) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hK : (K : ℝ) ≤ x ^ aQ)
    (hC : (2 ^ 23 * 51 * d : ℝ) ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))) :
    ((K * (50 * n + 1) * 2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) * d : ℕ) : ℝ) *
      2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10 + 1) ≤ x ^ c₀ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hG := logbLePow (2 * A + 7) x (by linarith) hx
  set g := ⌈(2 * A + 7) * logb 2 x⌉₊ + 10 with hg
  have hn' : (50 * (n : ℝ) + 1) ≤ 51 * x ^ (0.9 : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have p1 : 0 ≤ x ^ aQ := rpow_nonneg hx0.le _
  have p2 : 0 ≤ x ^ (0.9 : ℝ) := rpow_nonneg hx0.le _
  have p3Impl : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have q1Impl : (0 : ℝ) ≤ 2 ^ g := by positivity
  have s1 : (K : ℝ) * (50 * n + 1) ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) :=
    mul_le_mul hK hn' (by positivity) p1
  have s2 : (K : ℝ) * (50 * n + 1) * 2 ^ g ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) :=
    mul_le_mul s1 hG q1Impl (mul_nonneg p1 (by positivity))
  have s3Impl : (K : ℝ) * (50 * n + 1) * 2 ^ g * d ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d :=
    mul_le_mul_of_nonneg_right s2 (by positivity)
  have s4Impl : (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d * (2 * (2 ^ 11 * x ^ (2 * A + 7))) :=
    mul_le_mul s3Impl (by linarith) (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg p1 (by positivity)) (by positivity)) (by positivity))
  have e : x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7) =
      x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
    rw [rpow_add hx0 (aQ + 0.9 + (2 * A + 7)), rpow_add hx0 (aQ + 0.9), rpow_add hx0 aQ]
  have valuationLtOne_3 : 0 ≤ x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := rpow_nonneg hx0.le _
  push_cast
  calc (K : ℝ) * (50 * n + 1) * 2 ^ g * d * 2 ^ (g + 1)
      = (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) := by ring
    _ ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d *
        (2 * (2 ^ 11 * x ^ (2 * A + 7))) := s4Impl
    _ = (2 ^ 23 * 51 * d) * (x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7)) := by ring
    _ ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7))) *
        x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
      rw [e]; exact mul_le_mul_of_nonneg_right hC valuationLtOne_3
    _ = x ^ c₀ := by rw [← rpow_add hx0, sub_add_cancel]

theorem logbBound (A c₀ submoduleResidueField x lq : ℝ) (n : ℕ) (hA : 0 ≤ A) (hc : 0 ≤ c₀) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hlq : lq ≤ 2 * x ^ 2)
    (logbInProof_3 : 40 * ((2 * A + 7) / log 2) * c₀ * log x ^ 2 +
      (2 * ((2 * A + 7) / log 2) * log 2 + 500 * c₀) * log x + 24 * log 2 ≤ log x ^ 3)
    (hL3 : 1 * log x ^ 3 ≤ x) (hbig : 100 * log (max submoduleResidueField 4) + 4 ≤ x) :
    lq + (2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * log (⌈max submoduleResidueField 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * log (⌈max submoduleResidueField 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * log (max submoduleResidueField 4) + 1) * n + log x ^ 3 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 ≤ log x := log_nonneg hx
  have varsX_2 : (4 : ℝ) ≤ max submoduleResidueField 4 := le_max_right _ _
  have hMDivisibility_2 : 0 < log (max submoduleResidueField 4) := log_pos (by linarith)
  have hS : 1 ≤ x ^ c₀ := one_le_rpow hx hc
  have hy1 : 1 ≤ (x ^ c₀) ^ 20 := one_le_pow₀ hS
  have hMaxEqMaxLe : 1 ≤ max submoduleResidueField 4 ^ (50 * n) := one_le_pow₀ (by linarith)
  have hy2 : 1 ≤ max submoduleResidueField 4 ^ (50 * n) * (x ^ c₀) ^ 30 :=
    one_le_mul_of_one_le_of_one_le hMaxEqMaxLe (one_le_pow₀ hS)
  have coefficientNormInProof : log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ log 2 + 20 * c₀ * log x := by
    have := oneLeEvalIdentity _ hy1
    rw [Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have hCoefficientNormIdentity := logNonneg_65 _ hy1
  have hT2Impl : log (⌈max submoduleResidueField 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      log 2 + 50 * n * log (max submoduleResidueField 4) + 30 * c₀ * log x := by
    have := oneLeEvalIdentity _ hy2
    rw [log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have hg := logbLeLog (2 * A + 7) x (by linarith) hx
  set u := (2 * A + 7) / log 2 with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (log_nonneg one_le_two)
  set g : ℝ := ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) with hgdef
  have prod : g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ (u * log x + 11) * (log 2 + 20 * c₀ * log x) :=
    mul_le_mul hg coefficientNormInProof hCoefficientNormIdentity (by positivity)
  have expand : 2 * ((u * log x + 11) * (log 2 + 20 * c₀ * log x)) =
      40 * u * c₀ * log x ^ 2 + (2 * u * log 2 + 440 * c₀) * log x + 22 * log 2 := by ring
  have hLeTransIdentity_3 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsum : 2 * g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
      2 * log (⌈max submoduleResidueField 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      (100 * log (max submoduleResidueField 4) + 1) * n + log x ^ 3 := by
    nlinarith
  refine ⟨?_, hsum⟩
  have hPowEqRpowNonneg_6 : x ^ (0.9 : ℝ) ≤ x := by
    have := rpow_le_rpow_of_exponent_le hx (show (0.9 : ℝ) ≤ 1 by norm_num)
    rwa [rpow_one] at this
  have hnx : (100 * log (max submoduleResidueField 4) + 1) * n ≤ (100 * log (max submoduleResidueField 4) + 1) * x :=
    mul_le_mul_of_nonneg_left (le_trans hn hPowEqRpowNonneg_6) (by linarith)
  have hx2 : (100 * log (max submoduleResidueField 4) + 2) * x ≤ (100 * log (max submoduleResidueField 4) + 2) * x ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hx3 : (100 * log (max submoduleResidueField 4) + 4) * x ^ 2 ≤ x * x ^ 2 :=
    mul_le_mul_of_nonneg_right hbig (by positivity)
  have e3Impl : x * x ^ 2 = x ^ 3 := by ring
  linarith

theorem logLePow_3 (B c₀ x hLeibnizLieIdentity : ℝ) (k : ℕ) (hx : 2 ≤ x) (hLogBound_48 : hLeibnizLieIdentity ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (hc : 160 * c₀ * log x ≤ x) :
    k * hLeibnizLieIdentity + 80 * c₀ * log x ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have hk0Impl : (0 : ℝ) ≤ k := by positivity
  have h1 : hLeibnizLieIdentity ≤ |B| * log x := le_trans hLogBound_48 (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have hAlgebraMapIdentity_8 : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have h2 : (k : ℝ) * hLeibnizLieIdentity ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left h1 hk0Impl
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk hAlgebraMapIdentity_8
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  nlinarith

theorem logLePow_45 (B c₀ x varLocalHeight : ℝ) (hx : 1 ≤ x) (hlh : varLocalHeight ≤ B * log x)
    (h : (2 * |B| + 100 * c₀) * log x ≤ x ^ c₀) : 2 * varLocalHeight + 100 * c₀ * log x ≤ x ^ c₀ := by
  have hL : 0 ≤ log x := log_nonneg hx
  have h1 : varLocalHeight ≤ |B| * log x := le_trans hlh (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  nlinarith

theorem subringLePow_5 (B x hLeibnizLieIdentity varLocalHeight locInProof_64 : ℝ) (countableAlgebraicNumbers subringInProof_20 k : ℕ) (hx : 2 ≤ x) (hLogBound_48 : hLeibnizLieIdentity ≤ B * log x)
    (hlh : varLocalHeight ≤ B * log x) (hLogBound_42 : locInProof_64 ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (hJImpl : 2 * ((subringInProof_20 : ℝ) * ((countableAlgebraicNumbers : ℝ) + 2)) * |B| * log x ≤ x) :
    k * hLeibnizLieIdentity + subringInProof_20 * (varLocalHeight + (countableAlgebraicNumbers + 1) * locInProof_64) ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have hk0Impl : (0 : ℝ) ≤ k := by positivity
  have hJ0Impl : (0 : ℝ) ≤ subringInProof_20 := by positivity
  have hAevalGtElim : (0 : ℝ) ≤ (countableAlgebraicNumbers : ℝ) + 1 := by positivity
  have hAlgebraMapIdentity_8 : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have up : ∀ y : ℝ, y ≤ B * log x → y ≤ |B| * log x := fun y hy =>
    le_trans hy (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have h2 : (k : ℝ) * hLeibnizLieIdentity ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left (up _ hLogBound_48) hk0Impl
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk hAlgebraMapIdentity_8
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  have h5 : varLocalHeight + (countableAlgebraicNumbers + 1) * locInProof_64 ≤ |B| * log x + (countableAlgebraicNumbers + 1) * (|B| * log x) :=
    add_le_add (up _ hlh) (mul_le_mul_of_nonneg_left (up _ hLogBound_42) hAevalGtElim)
  have h6Impl : (subringInProof_20 : ℝ) * (varLocalHeight + (countableAlgebraicNumbers + 1) * locInProof_64) ≤ subringInProof_20 * (|B| * log x + (countableAlgebraicNumbers + 1) * (|B| * log x)) :=
    mul_le_mul_of_nonneg_left h5 hJ0Impl
  nlinarith

end ArtinLSeries.GaloisConjugateShifts.LogbRpowAddTheory.LogbExpandTheory
