import P.PointedCurveHeights.PointedCurveCells.CellsTrunc

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.IterateZeroApplyMonotoneNatOfLeTheory

theorem monotoneInProof_8 : Monotone ex := by
  intro a b h
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem powBoundInProof_121 (n : ℕ) : (n + 2) ^ 2 ≤ ex n := by
  unfold ex
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem addBound_78 (n : ℕ) : 2 * n + 1 ≤ ex n := by
  have := powBoundInProof_121 n
  nlinarith

theorem monotoneGtPow_4 (g : ℕ) : Monotone fun k => ex^[k] g := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [Function.iterate_succ_apply']
  have := addBound_78 (ex^[k] g)
  omega

def arithmeticGenus (g : ℕ) : ℕ := 8 * ex (ex (ex^[20 * (9 * g + 3)] g))

theorem powBoundInProof_333 (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := powBoundInProof_121 g
    nlinarith
  have h2 : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc (4 * g + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex g) := powBoundInProof_121 _
  exact h2.trans (monotoneGtPow_4 g (show 2 ≤ 20 * (9 * g + 3) by omega))

theorem mulBoundInProof_260 (g : ℕ) : ex (ex (4 * g)) ≤ arithmeticGenus g := by
  have h : 4 * g ≤ ex^[20 * (9 * g + 3)] g := by
    have := powBoundInProof_333 g
    nlinarith
  unfold arithmeticGenus
  have := monotoneInProof_8 (monotoneInProof_8 h)
  omega

theorem powBoundInProof_1454 {m : ℕ} (hm : 2 ≤ m) : 8 * (m + 1) ^ 2 ≤ ex m := by
  unfold ex
  have h1 : (m + 2) ^ 4 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 16 ≤ (m + 2) ^ 2 := by nlinarith
  have h3 : (m + 2) ^ 4 = (m + 2) ^ 2 * (m + 2) ^ 2 := by ring
  nlinarith

theorem powIdentity_1204 (g k : ℕ) : ex^[k + 1] g = ex (ex^[k] g) :=
  Function.iterate_succ_apply' ex k g

theorem unfoldLeSelfPowLe (n : ℕ) : 2 ≤ ex n := by
  unfold ex
  calc 2 ≤ n + 2 := by omega
    _ ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _

theorem factorialBound_30 (n : ℕ) : n.factorial ≤ ex n := by
  unfold ex
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem addLePow_150 {g : ℕ} (hg : 0 < g) : 20 * (9 * g + 3) + 5 ≤ ex^[9] g := by
  have h1 : 2 * g + 1 ≤ ex^[1] g := by
    rw [powIdentity_1204]; exact addBound_78 g
  have h2 : 8 * (ex^[1] g + 1) ^ 2 ≤ ex^[2] g := by
    rw [powIdentity_1204 g 1]; exact powBoundInProof_1454 (by omega)
  have h3 : 8 * (ex^[2] g + 1) ^ 2 ≤ ex^[3] g := by
    rw [powIdentity_1204 g 2]; exact powBoundInProof_1454 (by nlinarith)
  have h9Impl : ex^[3] g ≤ ex^[9] g := monotoneGtPow_4 g (by norm_num)
  nlinarith

theorem powBoundInProof_1717 {g k : ℕ} (hg : 0 < g) (hk : k ≤ 20 * (9 * g + 3) + 5) : ex^[k] g ≤ powLeAck_2 g := by
  unfold powLeAck_2
  exact monotoneGtPow_4 g (hk.trans (addLePow_150 hg))

theorem addLePow_256 (g : ℕ) :
    2 * arithmeticGenus g + 1 ≤ ex^[20 * (9 * g + 3) + 3] g := by
  unfold arithmeticGenus
  have e2 : ex (ex (ex^[20 * (9 * g + 3)] g)) = ex^[20 * (9 * g + 3) + 2] g := by
    rw [powIdentity_1204, powIdentity_1204]
  rw [e2, powIdentity_1204 g (20 * (9 * g + 3) + 2)]
  have hm : 2 ≤ ex^[20 * (9 * g + 3) + 2] g := by
    rw [powIdentity_1204 g (20 * (9 * g + 3) + 1)]; exact unfoldLeSelfPowLe _
  have := powBoundInProof_1454 hm
  nlinarith

theorem powBoundInProof_368 {g : ℕ} (hg : 0 < g) :
    5 * ((4 * g + 2) ^ 2 * (2 * arithmeticGenus g + 1)) ≤ powLeAck_2 g := by
  set m := ex^[20 * (9 * g + 3) + 3] g with hm
  have hB := addLePow_256 g
  have hsq : (4 * g + 2) ^ 2 ≤ m :=
    (powBoundInProof_333 g).trans (monotoneGtPow_4 g (by omega))
  have hm2Impl : 2 ≤ m := by rw [hm]; exact powIdentity_1204 g _ ▸ unfoldLeSelfPowLe _
  have hstepImpl : 8 * (m + 1) ^ 2 ≤ ex^[20 * (9 * g + 3) + 4] g := by
    rw [powIdentity_1204]; exact powBoundInProof_1454 hm2Impl
  have hprodImpl : (4 * g + 2) ^ 2 * (2 * arithmeticGenus g + 1) ≤ m * m := Nat.mul_le_mul hsq hB
  calc 5 * ((4 * g + 2) ^ 2 * (2 * arithmeticGenus g + 1)) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[20 * (9 * g + 3) + 4] g := hstepImpl
    _ ≤ powLeAck_2 g := powBoundInProof_1717 hg (by omega)

theorem smallBound_3 {g : ℕ} (hg : 0 < g) : (ex (arithmeticGenus g) + 2) * (small g + 1) ≤ powLeAck_2 g := by
  have hB2 := addLePow_256 g
  set k := 20 * (9 * g + 3) with hk
  have hB : arithmeticGenus g ≤ ex^[k + 3] g := by omega
  have hLogIdentity_48 : ex (arithmeticGenus g) ≤ ex^[k + 4] g := by
    rw [powIdentity_1204]; exact monotoneInProof_8 hB
  have hs0 : 2 ≤ ex^[k] g := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk', powIdentity_1204]; exact unfoldLeSelfPowLe _
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[k] g := powBoundInProof_333 g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[k + 1] g := by
    rw [powIdentity_1204]
    have := powBoundInProof_1454 hs0
    have e : (4 * g + 2) ^ 4 = (4 * g + 2) ^ 2 * (4 * g + 2) ^ 2 := by ring
    have := Nat.mul_le_mul hsq hsq
    nlinarith
  have finsuppSingle_53 : small g ≤ ex^[k + 4] g := by
    unfold small
    calc ((4 * g + 2) ^ 4).factorial ≤ ex ((4 * g + 2) ^ 4) := factorialBound_30 _
      _ ≤ ex (ex^[k + 1] g) := monotoneInProof_8 h4
      _ = ex^[k + 2] g := (powIdentity_1204 g (k + 1)).symm
      _ ≤ ex^[k + 4] g := monotoneGtPow_4 g (by omega)
  set m := ex^[k + 4] g with hm
  have hm2Impl : 2 ≤ m := by rw [hm]; exact powIdentity_1204 g _ ▸ unfoldLeSelfPowLe _
  have hstepImpl : 8 * (m + 1) ^ 2 ≤ ex^[k + 5] g := by
    rw [powIdentity_1204]; exact powBoundInProof_1454 hm2Impl
  have hprodImpl : (ex (arithmeticGenus g) + 2) * (small g + 1) ≤ (m + 2) * (m + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc (ex (arithmeticGenus g) + 2) * (small g + 1) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[k + 5] g := hstepImpl
    _ ≤ powLeAck_2 g := powBoundInProof_1717 hg (by omega)

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.IterateZeroApplyMonotoneNatOfLeTheory
