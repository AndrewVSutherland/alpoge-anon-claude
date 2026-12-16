module
public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition

public section

namespace Corollaries.ConductorCountBounds

open AbcStatement Finset

private theorem natAbsPos {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : negCubicDiscr A B ≠ 0) :
    0 < (natAbsInProof_7 A B).1 ∧ 0 < (natAbsInProof_7 A B).2 ∧
      (natAbsInProof_7 A B).1.Coprime (natAbsInProof_7 A B).2 := by
  have hGPos : 0 < gcdNatAbs A B :=
    Nat.gcd_pos_of_pos_left _ (by have := Int.natAbs_pos.mpr hA; positivity)
  have hu : ((gcdNatAbs A B : ℕ) : ℤ) ∣ 4 * A ^ 3 := Int.ofNat_dvd_left.mpr (by
    simpa [gcdNatAbs, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _)
  have hvImpl : ((gcdNatAbs A B : ℕ) : ℤ) ∣ 27 * B ^ 2 := Int.ofNat_dvd_left.mpr (by
    simpa [gcdNatAbs, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _)
  have hu' : corollariesInProof_55 A B * gcdNatAbs A B = 4 * A ^ 3 := Int.ediv_mul_cancel hu
  have hv' : corollariesInProof_58 A B * gcdNatAbs A B = 27 * B ^ 2 := Int.ediv_mul_cancel hvImpl
  have hw' : corollariesInProof_70 A B * gcdNatAbs A B = negCubicDiscr A B := by
    rw [corollariesInProof_70, add_mul, hu', hv', negCubicDiscr]
  have hu0 : corollariesInProof_55 A B ≠ 0 := fun h ↦ hA (by simpa [h] using hu'.symm)
  have hv0Impl : corollariesInProof_58 A B ≠ 0 := fun h ↦ hB (by simpa [h] using hv'.symm)
  have hw0 : corollariesInProof_70 A B ≠ 0 := fun h ↦ hD (by simpa [h] using hw'.symm)
  have hua : (corollariesInProof_55 A B).natAbs = 4 * A.natAbs ^ 3 / gcdNatAbs A B := by
    refine (Nat.div_eq_of_eq_mul_left hGPos ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hu').symm
  have hva : (corollariesInProof_58 A B).natAbs = 27 * B.natAbs ^ 2 / gcdNatAbs A B := by
    refine (Nat.div_eq_of_eq_mul_left hGPos ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hv').symm
  have huv : IsCoprime (corollariesInProof_55 A B) (corollariesInProof_58 A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, hua, hva]
    exact Nat.coprime_div_gcd_div_gcd hGPos
  obtain ⟨x, y, hxy⟩ := huv
  have hwu : IsCoprime (corollariesInProof_70 A B) (corollariesInProof_55 A B) :=
    ⟨y, x - y, by rw [corollariesInProof_70]; linear_combination hxy⟩
  have hvw : IsCoprime (corollariesInProof_58 A B) (corollariesInProof_70 A B) :=
    ⟨y - x, x, by rw [corollariesInProof_70]; linear_combination hxy⟩
  have hcop : ∀ {m k : ℤ}, IsCoprime m k → m.natAbs.Coprime k.natAbs :=
    fun h ↦ Int.isCoprime_iff_gcd_eq_one.mp h
  unfold natAbsInProof_7
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr hv0Impl, hcop ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, hcop hwu⟩
  · exact ⟨Int.natAbs_pos.mpr hv0Impl, Int.natAbs_pos.mpr hw0, hcop hvw⟩

private theorem oneLeAbcStatement (m : ℕ) : 1 ≤ naturalRadical m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem oneBound_447 (A B : ℤ) : 1 ≤ gcdNatAbs_2 A B :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private theorem powBoundInProof_1553 {c H : ℝ} (hc : 0 < c) (hH : 1 ≤ H) (hCLeH : c ≤ 31 * H) :
    c * H ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
  have hH0 : 0 < H := one_pos.trans_le hH
  have hsplit : c = c ^ ((5 : ℝ) / 6) * c ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hc]; norm_num
  have h31 : (31 : ℝ) ^ ((1 : ℝ) / 6) ≤ 31 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hc6Impl : c ^ ((1 : ℝ) / 6) ≤ 31 * H ^ ((1 : ℝ) / 6) :=
    calc c ^ ((1 : ℝ) / 6) ≤ (31 * H) ^ ((1 : ℝ) / 6) := by gcongr
      _ = 31 ^ ((1 : ℝ) / 6) * H ^ ((1 : ℝ) / 6) := Real.mul_rpow (by norm_num) hH0.le
      _ ≤ 31 * H ^ ((1 : ℝ) / 6) := by gcongr
  have hAevalEqBy_6 : H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hH0]; norm_num
  calc c * H ^ (-(1 : ℝ) / 6)
      = c ^ ((5 : ℝ) / 6) * (c ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by
        rw [← mul_assoc, ← hsplit]
    _ ≤ c ^ ((5 : ℝ) / 6) * (31 * H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by gcongr
    _ = 31 * c ^ ((5 : ℝ) / 6) := by rw [mul_assoc, hAevalEqBy_6]; ring

private theorem maxBound_202 (hPR : PrimeConditionNaturalRadical) {K : ℕ → ℕ} (hK : CoprimeNaturalRadicalCondition_2 K)
    {X Z : ℝ} (hX : 1 ≤ X) (hZImpl : 1 ≤ Z) {A B : ℤ} (h : PrimeConditionCondition X Z A B) :
    (gcdNatAbs_2 A B : ℝ) ≤ corollariesInProof_10 * maxInProof_48 K * X ^ 9 := by
  obtain ⟨hred, hA, hB, hD, hN, hH⟩ := h
  obtain ⟨ha, hb, hab⟩ := natAbsPos hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B hred hA hB hD
  set a := (natAbsInProof_7 A B).1
  set b := (natAbsInProof_7 A B).2
  set c : ℝ := ((a + b : ℕ) : ℝ) with submoduleInProof_696
  set R : ℝ := (corollariesInProof_10 : ℝ)
  have hR : 1 ≤ R := by simp [R, corollariesInProof_10]
  have expInProof_149 : 1 ≤ (integralExistsLift A B : ℝ) := hZImpl.trans hH
  have hr : 1 ≤ (naturalRadical (a * b * (a + b)) : ℝ) := by exact_mod_cast oneLeAbcStatement _
  have hs : 1 ≤ (gcdNatAbs_2 A B : ℝ) := by exact_mod_cast oneBound_447 A B
  have hc : 0 < c := by rw [submoduleInProof_696]; exact_mod_cast Nat.add_pos_left ha b
  have hCLeH : c ≤ 31 * integralExistsLift A B := by rw [submoduleInProof_696]; exact_mod_cast h2
  have hpowImpl : 0 ≤ (integralExistsLift A B : ℝ) ^ (-(1 : ℝ) / 6) := by positivity
  have hrs : (naturalRadical (a * b * (a + b)) : ℝ) * gcdNatAbs_2 A B ≤
      R * X * (c * (integralExistsLift A B : ℝ) ^ (-(1 : ℝ) / 6)) :=
    h1.trans (by rw [← mul_assoc]; gcongr)
  have hradImpl : (naturalRadical (a * b * (a + b)) : ℝ) ≤ 31 * R * X * c ^ ((5 : ℝ) / 6) :=
    calc (naturalRadical (a * b * (a + b)) : ℝ) ≤ (naturalRadical (a * b * (a + b)) : ℝ) * gcdNatAbs_2 A B :=
          le_mul_of_one_le_right (by positivity) hs
      _ ≤ R * X * (c * (integralExistsLift A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
      _ ≤ R * X * (31 * c ^ ((5 : ℝ) / 6)) := by
        exact mul_le_mul_of_nonneg_left (powBoundInProof_1553 hc expInProof_149 hCLeH) (by positivity)
      _ = 31 * R * X * c ^ ((5 : ℝ) / 6) := by ring
  have hL : 1 ≤ 31 * R * X := by nlinarith
  have hcXImpl : c ≤ maxInProof_48 K * X ^ 8 :=
    calc c ≤ (K 34 : ℝ) ^ 7 * (31 * R * X) ^ 8 := hK _ hL a b ha hb hab hradImpl
      _ = ((K 34 ^ 7 * (31 * corollariesInProof_10) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast [R]; ring
      _ ≤ maxInProof_48 K * X ^ 8 := by
        gcongr; exact_mod_cast le_max_right _ _
  calc (gcdNatAbs_2 A B : ℝ) ≤ (naturalRadical (a * b * (a + b)) : ℝ) * gcdNatAbs_2 A B :=
        le_mul_of_one_le_left (by positivity) hr
    _ ≤ R * X * (c * (integralExistsLift A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
    _ ≤ R * X * (maxInProof_48 K * X ^ 8 * 1) := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos expInProof_149 (by norm_num)
    _ = R * maxInProof_48 K * X ^ 9 := by ring

private theorem logLePow_122 {P X : ℝ} (hP : 1 ≤ P) (hX : 1 ≤ X) (n : ℕ) :
    1 + Real.log ⌊P * X ^ 9⌋₊ ≤
      (1 + P + 36 * ((n : ℝ) + 1)) * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hPowIdentity_24
  have hε : 0 < ε := by positivity
  have hClosedBallMembership : 0 < X := one_pos.trans_le hX
  have hPowEqOneLeRpow_4 : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have hdimLe_2 : 1 ≤ P * X ^ 9 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hX)
  have hRangeFilterMembership : Real.log ⌊P * X ^ 9⌋₊ ≤ Real.log (P * X ^ 9) := by
    rcases Nat.eq_zero_or_pos ⌊P * X ^ 9⌋₊ with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg hdimLe_2
    · exact Real.log_le_log (by exact_mod_cast h) (Nat.floor_le (by linarith))
  have differentiableOnEqExp : Real.log (P * X ^ 9) = Real.log P + 9 * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have hLogEqLogLeLog : Real.log X ≤ 2 * ((n : ℝ) + 1) * X ^ ε := by
    have h := Real.log_le_rpow_div hClosedBallMembership.le hε
    rwa [hPowIdentity_24, div_div_eq_mul_div, div_one, mul_comm, ← hPowIdentity_24] at h
  have hLogLeS : Real.log P ≤ P := Real.log_le_self (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hPowEqOneLeRpow_4 (by linarith : (0 : ℝ) ≤ 1 + P),
    mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (by positivity : (0 : ℝ) ≤ X ^ ε)]

theorem maxOneLeMulOfOneLeOfOneLe : MaxCondition_31 := by
  intro hPR K C hK hT n X Z hX hZImpl S hS
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hPowIdentity_24
  set P : ℝ := (corollariesInProof_10 : ℝ) * maxInProof_48 K with lmulCharpoly_5
  set N := ⌊P * X ^ 9⌋₊
  set T : ℝ := (maxInProof_39 K C n : ℝ) * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6) with hSubmatrixSucc
  have hP : 1 ≤ P := by
    refine one_le_mul_of_one_le_of_one_le (by simp [corollariesInProof_10]) ?_
    exact_mod_cast one_le_two.trans (le_max_left 2 _)
  have hClosedBallMembership : 0 < X := one_pos.trans_le hX
  have hmaps : (S : Set (ℤ × ℤ)).MapsTo (fun q ↦ gcdNatAbs_2 q.1 q.2) (Icc 1 N) := fun q hq ↦
    Finset.mem_Icc.mpr ⟨oneBound_447 _ _, Nat.le_floor (maxBound_202 hPR hK hX hZImpl (hS q hq))⟩
  have hSLeUniv (s : ℕ) (hs : s ∈ Icc 1 N) :
      ((S.filter (fun q ↦ gcdNatAbs_2 q.1 q.2 = s)).card : ℝ) ≤ T / s :=
    hT n X Z hX hZImpl s (Finset.mem_Icc.mp hs).1 _ fun q hq ↦
      ⟨hS q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have hT0Impl : 0 ≤ T := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hClosedBallMembership.le _))
    (Real.rpow_nonneg (zero_le_one.trans hZImpl) _)
  have hexpImpl : X ^ (1 + 1 / ((n : ℝ) + 1)) = X ^ (1 + ε) * X ^ ε := by
    rw [← Real.rpow_add hClosedBallMembership, hPowIdentity_24]; congr 1; field_simp; ring
  calc (S.card : ℝ)
      = ∑ s ∈ Icc 1 N, ((S.filter (fun q ↦ gcdNatAbs_2 q.1 q.2 = s)).card : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ s ∈ Icc 1 N, T / s := Finset.sum_le_sum hSLeUniv
    _ = T * harmonic N := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ T * (1 + Real.log N) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hT0Impl
    _ ≤ T * ((1 + P + 36 * ((n : ℝ) + 1)) * X ^ ε) :=
        mul_le_mul_of_nonneg_left (logLePow_122 hP hX n) hT0Impl
    _ = maxInProof_21 K C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
        rw [hexpImpl, maxInProof_21, hSubmatrixSucc, lmulCharpoly_5]; push_cast; ring

end Corollaries.ConductorCountBounds
