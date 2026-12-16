import Mathlib
import P.EllipticTranscendence.PeriodLattices.MaxSynthPendingDepth
import P.EllipticTranscendence.UnlikelyIntersections.IteratedTower
import P.EllipticTranscendence.UnlikelyIntersections.DerivIdealSheafIteratePowLe
import P.EllipticTranscendence.UnlikelyIntersections.ContainsSpecialLinear
import P.EllipticTranscendence.UnlikelyIntersections.Model

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.AlgebraicIndependentIsAlgebraic_2

noncomputable section

theorem powLeExp {V : ℝ} (hV : 2 ≤ V) (j : ℕ) : (2 : ℝ) ^ j ≤ V ^ j :=
  pow_le_pow_left₀ (by norm_num) hV j

theorem oneLeV {V : ℝ} (hV : 2 ≤ V) : 1 ≤ V := by linarith

theorem powBoundInProof_1737 {V A c : ℝ} (hV : 2 ≤ V) (hstrictImpl : A ≤ V) (hc0 : 0 ≤ c) (j B : ℕ)
    (hc : c ≤ 2 ^ j) : 1024 * A * c ^ (B + 4) + 1 ≤ V ^ (12 + j * (B + 4)) := by
  have hV1 := oneLeV hV
  have hP : c ^ (B + 4) ≤ V ^ (j * (B + 4)) := by
    calc c ^ (B + 4) ≤ ((2 : ℝ) ^ j) ^ (B + 4) := pow_le_pow_left₀ hc0 hc _
      _ ≤ (V ^ j) ^ (B + 4) := pow_le_pow_left₀ (by positivity) (powLeExp hV j) _
      _ = V ^ (j * (B + 4)) := by rw [← pow_mul]
  set P := V ^ (j * (B + 4)) with hNatDegreeLeN
  have hP1 : 1 ≤ P := one_le_pow₀ hV1
  have hcp : 0 ≤ c ^ (B + 4) := pow_nonneg hc0 _
  have h11Impl : (2048 : ℝ) ≤ V ^ 11 := by
    have := powLeExp hV 11
    norm_num at this
    linarith
  have e : V ^ (12 + j * (B + 4)) = V ^ 11 * V * P := by
    rw [hNatDegreeLeN, pow_add, show (12 : ℕ) = 11 + 1 from rfl, pow_succ]
  rw [e]
  have s1 : 1024 * A * c ^ (B + 4) ≤ 1024 * V * P := by
    have := mul_le_mul hstrictImpl hP hcp (by linarith)
    nlinarith
  have s2 : (1 : ℝ) ≤ V * P := by nlinarith
  have s3Impl : 1024 * V * P + 1 ≤ 2048 * (V * P) := by nlinarith
  have s4Impl : 2048 * (V * P) ≤ V ^ 11 * (V * P) := mul_le_mul_of_nonneg_right h11Impl (by positivity)
  nlinarith

theorem powBoundInProof_1564 {V A : ℝ} (hV : 2 ≤ V) (hstrictImpl : A ≤ V) (B : ℕ) :
    JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 6 ≤ V ^ (12 + 6 * (B + 4)) := by
  unfold JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl
  exact powBoundInProof_1737 hV hstrictImpl (by norm_num) 6 B (by norm_num)

theorem powBoundInProof_1082 {V A : ℝ} (hV : 2 ≤ V) (hstrictImpl : A ≤ V) (B : ℕ) :
    JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 72 ≤ V ^ (12 + 9 * (B + 4)) := by
  unfold JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl
  exact powBoundInProof_1737 hV hstrictImpl (by norm_num) 9 B (by norm_num)

theorem oneBound_375 {A : ℝ} (hA1 : 1 ≤ A) (B m : ℕ) : 1 ≤ JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B m := by
  unfold JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl
  have : 0 ≤ 1024 * A * (6 * (m : ℝ)) ^ (B + 4) := by positivity
  linarith

theorem powBoundInProof_521 {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (hstrictImpl : A ≤ V) (B : ℕ) :
    JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.coeffEqConstantCoeff A B ≤
      V ^ (3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (IsogenyEstimates.k1Impl + 2))) := by
  have hV1 := oneLeV hV
  unfold JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.coeffEqConstantCoeff
  have hk := powBoundInProof_1564 hV hstrictImpl B
  have hk0Impl : 0 ≤ JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 6 := by linarith [oneBound_375 hA1 B 6]
  have h6Impl : (6 : ℝ) ≤ V ^ 3 := by
    have := powLeExp hV 3
    norm_num at this
    linarith
  have hc : IsogenyEstimates.isElliptic ^ 2 ≤ V ^ 14400 := by
    unfold IsogenyEstimates.isElliptic
    have h10Impl : (10 : ℝ) ≤ V ^ 4 := by
      have := powLeExp hV 4
      norm_num at this
      linarith
    calc ((10 : ℝ) ^ 1800) ^ 2 = (10 : ℝ) ^ 3600 := by rw [← pow_mul]
      _ ≤ (V ^ 4) ^ 3600 := pow_le_pow_left₀ (by norm_num) h10Impl _
      _ = V ^ 14400 := by rw [← pow_mul]
  have hPowEqBy_570 : (360 : ℝ) ≤ V ^ 9 := by
    have := powLeExp hV 9
    norm_num at this
    linarith
  have hkp : JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 6 ^ (IsogenyEstimates.k1Impl + 2) ≤
      V ^ ((12 + 6 * (B + 4)) * (IsogenyEstimates.k1Impl + 2)) := by
    calc JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 6 ^ (IsogenyEstimates.k1Impl + 2) ≤ (V ^ (12 + 6 * (B + 4))) ^ (IsogenyEstimates.k1Impl + 2) :=
          pow_le_pow_left₀ hk0Impl hk _
      _ = _ := by rw [← pow_mul]
  have hinImpl : 360 * JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 6 ^ (IsogenyEstimates.k1Impl + 2) ≤
      V ^ (9 + (12 + 6 * (B + 4)) * (IsogenyEstimates.k1Impl + 2)) := by
    rw [pow_add V 9 ((12 + 6 * (B + 4)) * (IsogenyEstimates.k1Impl + 2))]
    exact mul_le_mul hPowEqBy_570 hkp (pow_nonneg hk0Impl _) (pow_nonneg (by linarith) _)
  have hin' : (360 * JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 6 ^ (IsogenyEstimates.k1Impl + 2)) ^ 360 ≤
      V ^ (360 * (9 + (12 + 6 * (B + 4)) * (IsogenyEstimates.k1Impl + 2))) := by
    calc (360 * JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 6 ^ (IsogenyEstimates.k1Impl + 2)) ^ 360 ≤
          (V ^ (9 + (12 + 6 * (B + 4)) * (IsogenyEstimates.k1Impl + 2))) ^ 360 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hk0Impl _)) hinImpl _
      _ = _ := by rw [← pow_mul, mul_comm]
  rw [pow_add V (3 + 14400) (360 * (9 + (12 + 6 * (B + 4)) * (IsogenyEstimates.k1Impl + 2))), pow_add V 3 14400]
  have hPowEqSqNonneg_4 : 0 ≤ IsogenyEstimates.isElliptic ^ 2 := sq_nonneg _
  have t1 : 6 * IsogenyEstimates.isElliptic ^ 2 ≤ V ^ 3 * V ^ 14400 :=
    mul_le_mul h6Impl hc hPowEqSqNonneg_4 (pow_nonneg (by linarith) _)
  exact mul_le_mul t1 hin' (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg hk0Impl _)) _)
    (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))

theorem coeffIdentityLePow {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (hstrictImpl : A ≤ V) (B : ℕ) :
    JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.coeffIdentity_3 A B 15 ≤ V ^ (4 * (10 + (12 + 9 * (B + 4)) * IsogenyEstimates.k1Impl)) := by
  have hV1 := oneLeV hV
  unfold JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.coeffIdentity_3
  have hk := powBoundInProof_1082 hV hstrictImpl B
  have hk1Impl := oneBound_375 hA1 B 72
  have hkp : JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 72 ^ IsogenyEstimates.k1Impl ≤ V ^ ((12 + 9 * (B + 4)) * IsogenyEstimates.k1Impl) := by
    calc JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 72 ^ IsogenyEstimates.k1Impl ≤ (V ^ (12 + 9 * (B + 4))) ^ IsogenyEstimates.k1Impl :=
          pow_le_pow_left₀ (by linarith) hk _
      _ = _ := by rw [← pow_mul]
  have hPowEqOneLePow_64 : 1 ≤ JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 72 ^ IsogenyEstimates.k1Impl := one_le_pow₀ hk1Impl
  have h10Impl : (1024 : ℝ) ≤ V ^ 10 := by
    have := powLeExp hV 10
    norm_num at this
    linarith
  have hinImpl : 576 * JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 72 ^ IsogenyEstimates.k1Impl + 15 ≤
      V ^ (10 + (12 + 9 * (B + 4)) * IsogenyEstimates.k1Impl) := by
    rw [pow_add V 10 ((12 + 9 * (B + 4)) * IsogenyEstimates.k1Impl)]
    have : 576 * JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 72 ^ IsogenyEstimates.k1Impl + 15 ≤
        1024 * JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 72 ^ IsogenyEstimates.k1Impl := by linarith
    refine this.trans ?_
    exact mul_le_mul h10Impl hkp (by linarith) (pow_nonneg (by linarith) _)
  calc (576 * JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.kkImpl A B 72 ^ IsogenyEstimates.k1Impl + 15) ^ 4 ≤
        (V ^ (10 + (12 + 9 * (B + 4)) * IsogenyEstimates.k1Impl)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) hinImpl _
    _ = _ := by rw [← pow_mul, mul_comm]

theorem addBound_629 (B : ℕ) :
    3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (IsogenyEstimates.k1Impl + 2)) +
      2 * JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.zilberPinkHeightsIdentity B ≤ ModularRelationBounds.zilberPinkHeightsIdentity B := by
  unfold JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.zilberPinkHeightsIdentity ModularRelationBounds.zilberPinkHeightsIdentity IsogenyEstimates.k1Impl
  norm_num
  nlinarith

theorem addBound_612 (B : ℕ) :
    4 * (10 + (12 + 9 * (B + 4)) * IsogenyEstimates.k1Impl) + JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.zilberPinkHeightsIdentity B ≤ ModularRelationBounds.zilberPinkHeightsIdentity B := by
  unfold JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.zilberPinkHeightsIdentity ModularRelationBounds.zilberPinkHeightsIdentity IsogenyEstimates.k1Impl
  norm_num
  nlinarith

theorem powBoundInProof_1128 {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m * m) :
    JInvariantUnlikelyIntersections.G.injectiveNeSubmatrix A B d ≤ (2 * A * m) ^ ModularRelationBounds.zilberPinkHeightsIdentity B := by
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have hMLeR_2 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set V : ℝ := 2 * A * m with hDerivBound
  have hV : 2 ≤ V := by nlinarith
  have hV1 := oneLeV hV
  have hstrictImpl : A ≤ V := by nlinarith
  have hSupportSubsetV : (m : ℝ) ≤ V := by nlinarith
  have h1 := JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.powBoundInProof_602 A (by linarith) B d hd
  have h2 := powBoundInProof_521 hV hA1 hstrictImpl B
  have hdr : (d : ℝ) ≤ V ^ 2 := by
    have : (d : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast hdm
    nlinarith
  have h3 : (d : ℝ) ^ JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.zilberPinkHeightsIdentity B ≤ V ^ (2 * JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.zilberPinkHeightsIdentity B) := by
    calc (d : ℝ) ^ JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.zilberPinkHeightsIdentity B ≤ (V ^ 2) ^ JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.zilberPinkHeightsIdentity B :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
      _ = _ := by rw [← pow_mul]
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (addBound_629 B)

theorem powBoundInProof_1590 {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    JInvariantUnlikelyIntersections.G.logLeSubmodule A B d 15 ≤ (2 * A * m) ^ ModularRelationBounds.zilberPinkHeightsIdentity B := by
  have hMLeR_2 : (1 : ℝ) ≤ m := by exact_mod_cast hd.trans hdm
  set V : ℝ := 2 * A * m with hDerivBound
  have hV : 2 ≤ V := by nlinarith
  have hV1 := oneLeV hV
  have hstrictImpl : A ≤ V := by nlinarith
  have hSupportSubsetV : (m : ℝ) ≤ V := by nlinarith
  have h1 := JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.coeffIdentityBound A (by linarith) B d hd 15 (by norm_num)
  have h2 := coeffIdentityLePow hV hA1 hstrictImpl B
  have hdr : (d : ℝ) ≤ V := le_trans (by exact_mod_cast hdm) hSupportSubsetV
  have h3 : (d : ℝ) ^ JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.zilberPinkHeightsIdentity B ≤ V ^ JInvariantUnlikelyIntersections.G.CompAlgebraMapOfTowerBaseChangeTheory.zilberPinkHeightsIdentity B :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (addBound_612 B)

end

end ModularRelationBounds.AlgebraicIndependentIsAlgebraic_2

namespace ModularRelationBounds.AlgebraicIndependentIsAlgebraic_2

open JInvariantUnlikelyIntersections

noncomputable section

theorem powLeFinrank_3 (hW : ModularRelationBounds.submoduleInProof_24) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : IsogenyEstimates.NumberFieldAffineHeightCondition A B)
    (subfieldInProof_4 : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ subfieldInProof_4) (mvPowerSeriesConstantCoeff_5 : ℂ) (b c : ℤ) (inlInProof_57 : mvPowerSeriesConstantCoeff_5 ∈ HsInProof)
    (hq : mvPowerSeriesConstantCoeff_5 ^ 2 + (b : ℂ) * mvPowerSeriesConstantCoeff_5 + (c : ℂ) = 0) (hj0 : upperHalfPlaneOfComplex mvPowerSeriesConstantCoeff_5 ∈ subfieldInProof_4)
    (hsq : ∃ r ∈ subfieldInProof_4, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
      (8 * (6 * (Module.finrank ℚ subfieldInProof_4 : ℝ)) *
        (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * Module.finrank ℚ subfieldInProof_4) : ℝ) ^ IsogenyEstimates.k1Impl + 15) ^ 4 := by
  obtain ⟨r, hRMemSubfield, hr2Impl⟩ := hsq
  have hd0Impl : 1 ≤ Module.finrank ℚ subfieldInProof_4 := Module.finrank_pos
  have hFinrankIdentity_21 : (1 : ℝ) ≤ (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * Module.finrank ℚ subfieldInProof_4) : ℝ) ^ IsogenyEstimates.k1Impl :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * Module.finrank ℚ subfieldInProof_4) by
      have := IsogenyEstimates.unfoldHdLe hA B (show 1 ≤ 6 * Module.finrank ℚ subfieldInProof_4 by omega); omega))
  set K' : ℝ := (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * Module.finrank ℚ subfieldInProof_4) : ℝ) ^ IsogenyEstimates.k1Impl with hK'
  set d0 : ℝ := (Module.finrank ℚ subfieldInProof_4 : ℝ) with hCell
  have hAlgebraMapNeIsFractionRing : (1 : ℝ) ≤ d0 := by rw [hCell]; exact_mod_cast hd0Impl
  set Z : ℝ := 8 * (6 * d0) * K' + 15 with hZImpl
  have hZC : (15 : ℝ) ≤ Z := by nlinarith
  have hy : 0 < mvPowerSeriesConstantCoeff_5.im := inlInProof_57
  have isCoprimeInProof_29 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * mvPowerSeriesConstantCoeff_5.im ^ 2 := by
    have hreImpl := congrArg Complex.re hq
    have himImpl := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hreImpl himImpl
    have hb : (b : ℝ) = -2 * mvPowerSeriesConstantCoeff_5.re := by
      have e : ((b : ℝ) + 2 * mvPowerSeriesConstantCoeff_5.re) * mvPowerSeriesConstantCoeff_5.im = 0 := by linear_combination himImpl
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * mvPowerSeriesConstantCoeff_5.im ^ 2 := by
      push_cast
      rw [hb] at hreImpl ⊢
      linear_combination (-4) * hreImpl
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : (2 : ℝ) ≤ mvPowerSeriesConstantCoeff_5.im
  · have differentiableOnEqExp := hW.1 mvPowerSeriesConstantCoeff_5 hY
    obtain ⟨d1, N, hd1Impl, hN1, hNX, hXN, hcaseImpl⟩ :=
      JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory.d1LeFinrank A B hA hU subfieldInProof_4 hF0 mvPowerSeriesConstantCoeff_5 b c inlInProof_57 hq hj0 r hRMemSubfield hr2Impl
    have hLattice_3 : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have hLeTransIdentity_12 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans hLeTransIdentity_12 hLattice_3
    have hKInclusion : (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory.unfoldCeilMonoLe (by linarith) B hd1Impl) _
    have hK0 : (0 : ℝ) ≤ (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl := pow_nonneg (Nat.cast_nonneg _) _
    rcases hcaseImpl with hc1 | hc2Impl
    · have h1 : (N : ℝ) ≤ (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl := by exact_mod_cast hc1
      have hMulIdentity_39 : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast              hXN
      have hZ1 : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ hZ1 (by norm_num)
    · have hLogBound_38 : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := JInvariantUnlikelyIntersections.G.oneLeRpowLog X hX1
      have hPowEqMulNonneg_11 : 0 ≤ (d1 : ℝ) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl := mul_nonneg (Nat.cast_nonneg _) hK0
      have hdd : (d1 : ℝ) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [hCell]; exact_mod_cast hd1Impl) hKInclusion hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl * Real.log (6 * N)) ≤
          (d1 : ℝ) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans hLogBound_38 hq4) hPowEqMulNonneg_11
      have hFinrankIdentity_3 : 2 * Real.pi * mvPowerSeriesConstantCoeff_5.im - 10 ≤
          8 * ((d1 : ℝ) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans differentiableOnEqExp hc2Impl) h2
        linarith
      have hAddLeZ : 8 * ((d1 : ℝ) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B d1 : ℝ) ^ IsogenyEstimates.k1Impl) + 15 ≤ Z := by
        rw [hZImpl]
        linarith
      exact JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory.xLePow_30 X mvPowerSeriesConstantCoeff_5.im 10 _ Z 15 hy isCoprimeInProof_29 hX1 hPowEqMulNonneg_11 hAddLeZ (by norm_num)
        (by norm_num) hFinrankIdentity_3
  · push Not at hY
    have h1 : X ≤ (15 : ℝ) ^ 4 := by
      rw [isCoprimeInProof_29]
      nlinarith
    calc X ≤ (15 : ℝ) ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by norm_num) hZC 4

theorem finrankBound_93 (hW : ModularRelationBounds.submoduleInProof_24) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : IsogenyEstimates.NumberFieldAffineHeightCondition A B)
    (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F) (x : ℂ) (hx : x ∈ F) (hcmImpl : IsCMImpl x) :
    ModularRelationBounds.DiscriminantCondition_3 (JInvariantUnlikelyIntersections.G.logLeSubmodule A B (Module.finrank ℚ F) 15) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ JInvariantUnlikelyIntersections.G.logLeSubmodule A B (Module.finrank ℚ F) 15 ∧ DiscriminantCondition N x x := by
  obtain ⟨τ, a0, b0Impl, c0, ha0, hq0Impl, rfl⟩ := hcmImpl
  obtain ⟨a, b, c, ha, hp, hq⟩ := JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory.isUnitEqZero (τ : ℂ) a0 b0Impl c0 ha0 hq0Impl
  have hτ : (τ : ℂ) ∈ HsInProof := τ.im_pos
  have hRangeNeSubtype : upperHalfPlaneOfComplex (τ : ℂ) ∈ F := by rw [unfoldUpperHalfPlaneEq]; exact hx
  obtain ⟨F', hFinrankIdentity_7, hDvdNeg, hdegImpl, hj, r, hGt_12, hr2Impl⟩ :=
    JInvariantUnlikelyIntersections.G.mInProof F hF τ a b c hτ ha hp hq hRangeNeSubtype
  have hRingHomIdentity_7 : (a : ℂ) * τ ∈ HsInProof := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, hGt_12, by rw [hr2Impl, hD]⟩
  have hbdImpl := powLeFinrank_3 hW A B hA hU F' hDvdNeg ((a : ℂ) * τ) b (a * c) hRingHomIdentity_7 hq' hj hsq
  rw [hD] at hbdImpl
  have hbd' : ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ JInvariantUnlikelyIntersections.G.logLeSubmodule A B (Module.finrank ℚ F) 15 :=
    le_trans hbdImpl (JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory.logBound_43 (by linarith) B hdegImpl (by norm_num))
  refine ⟨⟨τ, a, b, c, ha.ne', hq, rfl, hbd'⟩, ?_⟩
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := JInvariantUnlikelyIntersections.J.hyNPos_3.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := JInvariantUnlikelyIntersections.J.hyNPos_3.2.1.1 (JInvariantUnlikelyIntersections.J.matrixInProof_407 a b c κ) τ τ hτ hM
  rw [JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.oneIdentity_115 hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [unfoldUpperHalfPlaneEq] at hrel
  set g := (JInvariantUnlikelyIntersections.J.matrixInProof_407 a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have hCoeffLeN : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [hCoeffLeN]
  have hLtOfLtOfLeIdentity_2 : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans hLtOfLtOfLeIdentity_2 hbd'

end

end ModularRelationBounds.AlgebraicIndependentIsAlgebraic_2

namespace ModularRelationBounds.AlgebraicIndependentIsAlgebraic_2

noncomputable section

theorem unfoldInProof_13 {X Y : ℝ} {x : ℂ} (h : ModularRelationBounds.DiscriminantCondition_3 X x) (hXY : X ≤ Y) : ModularRelationBounds.DiscriminantCondition_3 Y x := by
  obtain ⟨τ, a, b, c, ha, hq, hx, hb⟩ := h
  exact ⟨τ, a, b, c, ha, hq, hx, hb.trans hXY⟩

open Polynomial IntermediateField JInvariantUnlikelyIntersections JInvariantUnlikelyIntersections.C in
theorem powBoundInProof_1498 (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : IsogenyEstimates.NumberFieldAffineHeightCondition A B) (r : ℕ) (t : Fin r → ℂ)
    (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x y : ℂ) (N : ℕ) (hxa : IsAlgebraic (intermediateFieldInProof_8 t) x)
    (hya : IsAlgebraic (intermediateFieldInProof_8 t) y) (hdx : (minpoly (intermediateFieldInProof_8 t) x).natDegree ≤ m)
    (hdy : (minpoly (intermediateFieldInProof_8 t) y).natDegree ≤ m) (isCM_5 : ¬ IsCMImpl x) (hmodImpl : DiscriminantCondition N x y) :
    (N : ℝ) ≤ (2 * A * m) ^ ModularRelationBounds.zilberPinkHeightsIdentity B := by
  classical
  have hMatrixBound_2 : matrixInProof_20 := matrixInProof_452 JInvariantUnlikelyIntersections.G.subgroupConditionSubgroup
  have hC3 : fEqFinrank := addGt_8
  have submoduleMatrix_21 : logHeightDistinct := mvPolynomialInProof_142
  have hG0Impl : EvalEvalCondition := arootsInProof
  have complexInProof_24 : JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5 := JInvariantUnlikelyIntersections.G.addGt_6
  have hHyNPosIdentity : JInvariantUnlikelyIntersections.J.IsCMCondition_3 := JInvariantUnlikelyIntersections.J.hyNPos
  have hfin := hMatrixBound_2 A B hA hU m
  let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
  have hbx : aeval x b ≠ 0 := by
    simp only [b, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro c' hc' h0
    rw [Set.Finite.mem_toFinset] at hc'
    exact isCM_5 (MaxSynthPendingDepthToValuationTheory.isCM hG0Impl complexInProof_24 hHyNPosIdentity c' x hc'.1 (MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 c' hc'.2.1) h0)
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd hmodImpl (notImPosUpperHalfPlane _ _)
    · exact h0
  obtain ⟨q, Ψ, hΨ⟩ := hC3 N hN
  have hxy := (hΨ x y).1 hmodImpl
  obtain ⟨a, x', y', hEvalNeAevalEqEval, hSubEqValuation, hValuationSubringEqLeOfLt, hP⟩ := submoduleMatrix_21 r t ht m x y hxa hya hdx hdy b hbx
  have discriminantInProof_6 : DiscriminantCondition N (x' : ℂ) (y' : ℂ) := by
    refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
    have h1 := hP (MaxSynthPendingDepthToValuationTheory.mvPolynomialInProof_209 (Ψ j)) (by
      rw [MaxSynthPendingDepthToValuationTheory.mvPolynomialEqEval_6]
      simpa using hxy j)
    rw [MaxSynthPendingDepthToValuationTheory.mvPolynomialEqEval_6] at h1
    simpa using h1
  have hIsCMEqBy : ¬ IsCMImpl (x' : ℂ) := by
    intro hcmImpl
    apply hEvalNeAevalEqEval
    simp only [b, map_prod]
    refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
    rw [Set.Finite.mem_toFinset]
    exact ⟨hcmImpl, x'.2, hSubEqValuation⟩
  have hix := MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 (x' : ℂ) x'.2
  have hOneDivPosIdentity := MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 (y' : ℂ) y'.2
  have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
  have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional hOneDivPosIdentity
  have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
  have hbound := JInvariantUnlikelyIntersections.G.latticeInProof_4 A B hA hU (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) hIsCMEqBy discriminantInProof_6
  have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
    refine (finrank_sup_le _ _).trans ?_
    rw [adjoin.finrank hix, adjoin.finrank hOneDivPosIdentity]
    exact Nat.mul_le_mul hSubEqValuation hValuationSubringEqLeOfLt
  have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
  exact hbound.trans (powBoundInProof_1128 hA B _ m hpos hfr)

open Polynomial IntermediateField JInvariantUnlikelyIntersections JInvariantUnlikelyIntersections.C in
theorem comapIffValuation_2 (hW : ModularRelationBounds.submoduleInProof_24) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : IsogenyEstimates.NumberFieldAffineHeightCondition A B) (r : ℕ)
    (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x : ℂ)
    (hdx : (minpoly (intermediateFieldInProof_8 t) x).natDegree ≤ m) (hcmImpl : IsCMImpl x) :
    ModularRelationBounds.DiscriminantCondition_3 ((2 * A * m) ^ ModularRelationBounds.zilberPinkHeightsIdentity B) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ ModularRelationBounds.zilberPinkHeightsIdentity B ∧ DiscriminantCondition N x x := by
  obtain ⟨inlInr_2, inlInr, hm0⟩ := (JInvariantUnlikelyIntersections.J.hyNPos x).1 hcmImpl
  have hAlgebraicClosureEqInlInr : x ∈ algebraicClosure ℚ ℂ := polynomialEvalAddGt inlInr_2 inlInr x hm0
  have hDLtQ := isAlgebraicIntermediateField_4 mvPolynomialInProof_142 r t ht m x hAlgebraicClosureEqInlInr hdx
  have hix := MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 x hAlgebraicClosureEqInlInr
  have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
  obtain ⟨hC, N, hN2, hMulIdentityEqSqrt, hmN⟩ := finrankBound_93 hW A B hA hU ℚ⟮x⟯ hfd x (mem_adjoin_simple_self ℚ x) hcmImpl
  have hd1Impl : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
  have hX := powBoundInProof_1590 hA B (Module.finrank ℚ ℚ⟮x⟯) m (by rw [adjoin.finrank hix]; exact hd1Impl)
    (by rw [adjoin.finrank hix]; exact hDLtQ)
  exact ⟨unfoldInProof_13 hC hX, N, hN2, hMulIdentityEqSqrt.trans hX, hmN⟩

end

end ModularRelationBounds.AlgebraicIndependentIsAlgebraic_2

namespace ModularRelationBounds

theorem powBoundInProof_532 (hW : submoduleInProof_24) : AlgebraicIndependentIsAlgebraic_2 := by
  intro A B hA hU r t ht m
  refine ⟨fun x y N hxa hya hdx hdy isCM_5 hmodImpl =>
    ModularRelationBounds.AlgebraicIndependentIsAlgebraic_2.powBoundInProof_1498 A B hA hU r t ht m x y N hxa hya hdx hdy isCM_5 hmodImpl, ?_⟩
  intro x _ hdx hcmImpl
  exact ModularRelationBounds.AlgebraicIndependentIsAlgebraic_2.comapIffValuation_2 hW A B hA hU r t ht m x hdx hcmImpl

end ModularRelationBounds
