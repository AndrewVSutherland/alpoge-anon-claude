import P.ResidueGeometry.PrimeErrorTerms.PrimesErr

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairMemDomUpperData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition

theorem powBoundInProof_828 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have e3Impl : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem logTpos : SubringMembershipCondition := by
  intro A d n W
  have hB := W.containsSpecialLinearLog
  have hTBound_5 : (20 : ℝ) ≤ Real.log W.J := by
    have h := hB.hLe_6.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < Real.log W.J := by linarith
  have b1Impl : 1 ≤ W.b := by have := hB.hBBound; omega
  have hη : subringMembership W.J = (Real.log W.J ^ 2)⁻¹ := by
    show (Real.log W.J)⁻¹ ^ 2 = _
    rw [inv_pow]
  have hSubringMembershipIdentity_3 : 0 < subringMembership W.J := by rw [hη]; positivity
  have hSubringMembershipEqFieldSimp : subringMembership W.J * Real.log W.J ^ 2 = 1 := by rw [hη]; field_simp
  have hLogIdentity_80 : (400 : ℝ) ≤ Real.log W.J ^ 2 := by nlinarith
  have hSubringMembershipEqMulLeMulOf : subringMembership W.J ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left hLogIdentity_80 hSubringMembershipIdentity_3.le]
  have hSubringMembershipIdentity_2 : subringMembership W.J < 1 / 4 := by linarith
  have hLogEqBy_66 : (20 : ℝ) ≤ Real.log W.J ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log W.J) b1Impl
    rw [pow_one] at this
    linarith
  have hLogIdentity_81 : 0 < Real.log W.J ^ W.b := by linarith
  have hs := rangeBoundSqNonneg (θ := 1 / 2) (η := subringMembership W.J) (L := Real.log W.J ^ W.b) (by norm_num) (by norm_num)
    hSubringMembershipIdentity_3 hSubringMembershipIdentity_2 hLogIdentity_81
  have hmem := memImagePosMem (θ := 1 / 2) (η := subringMembership W.J) (L := Real.log W.J ^ W.b) (by norm_num) (by norm_num)
    hSubringMembershipIdentity_3 hSubringMembershipIdentity_2 hLogIdentity_81
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := PrimePowerModules.SideWindowsTheory.sumBound_18 hSubringMembershipIdentity_3 hSubringMembershipIdentity_2 hΛ
  have hk : zilberPinkHeightsIdentity W.J W.Λ = ∑ l ∈ cardFactorialLinearIndependent (1 / 2) (subringMembership W.J) (Real.log W.J ^ W.b),
      ResidueGeometry.lo (subringMembership W.J) l ^ 2 * ResidueGeometry.windowMass (subringMembership W.J) := rfl
  rw [← hk] at hs
  replace hX : zilberPinkHeightsIdentity W.J W.Λ ≤ PrimePowerModules.zetaInProof (subringMembership W.J) W.Λ ∧
      PrimePowerModules.zetaInProof (subringMembership W.J) W.Λ ≤ (1 + subringMembership W.J) ^ 2 * zilberPinkHeightsIdentity W.J W.Λ := hX
  have hLogEqLogBound : Real.log W.J ^ W.b ≤ ((leCeilPrimes W.b W.J : ℕ) : ℝ) := logBound_17
  have hLogEqCeilLtAddOne : ((leCeilPrimes W.b W.J : ℕ) : ℝ) < Real.log W.J ^ W.b + 1 := Nat.ceil_lt_add_one hLogIdentity_81.le
  set L := Real.log W.J ^ W.b with hL
  set K := zilberPinkHeightsIdentity W.J W.Λ with hK
  set X := PrimePowerModules.zetaInProof (subringMembership W.J) W.Λ with hAlgebraMapEqEval
  set η := subringMembership W.J with antidiagonalTupleInProof_5
  set lam := ((leCeilPrimes W.b W.J : ℕ) : ℝ) with hlam
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have hPowEqSqNonneg : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hPowIdentity_134 : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have hSideIdentity : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have valueNeZero_21 : 0 ≤ lam := by positivity
  have hLamIdentity_18 : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have powLeAck_5 : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / Real.log W.J ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right powLeAck_5 K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left hSideIdentity (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (powBoundInProof_828 hSubringMembershipIdentity_3.le hSubringMembershipEqMulLeMulOf) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul hLogEqLogBound hLogEqLogBound hLogIdentity_81.le valueNeZero_21
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end Arithmetic.E.PairMemDomUpperData
