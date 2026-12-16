module

public import P.GaloisReductionEstimates.LocalResidueTowers.PosOfNeZeroNeZero

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.SubSumMatrixCases

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory

variable (S : LogCondition_3)

theorem valuePos_11 : 0 < S.P := by
  have := S.hPBound_2
  omega

theorem mulIdentity_180 (j : ℕ) : S.N j = S.P * S.AlgSpanBoundCondition j := by
  obtain ⟨r', hr⟩ : ∃ r', S.r = r' + 1 := ⟨S.r - 1, by have := S.hOneLeR; omega⟩
  simp only [LogCondition_3.N, LogCondition_3.AlgSpanBoundCondition, LogCondition_3.Ω, hr, Nat.add_sub_cancel]
  ring

theorem powIdentity_26 (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) := by
  have h : S.r - j = (S.r - (j + 1)) + 1 := by omega
  simp only [LogCondition_3.N, h]
  ring

theorem mulIdentity_95 : S.N 0 = S.Ω * S.cardOnePoint := by
  simp [LogCondition_3.N, LogCondition_3.cardOnePoint]

theorem signTypeIdentity_3 (j : ℕ) (a T : ℤ) : signType S.P j a T % S.P = T % S.P := by
  unfold signType
  split_ifs
  · have h := (Int.mod_modEq (T + a % S.P) S.P).sub_right (a % S.P)
    simp only [add_sub_cancel_right] at h
    exact h
  · have h := (Int.mod_modEq (a % S.P - T) S.P).sub_left (a % S.P)
    simp only [sub_sub_cancel] at h
    exact h

theorem addEqQ_5 {P q r : ℤ} (hP : 0 < P) (h0 : 0 ≤ r) (h1 : r < P) : (P * q + r) / P = q := by
  rw [add_comm, Int.add_mul_ediv_left _ _ hP.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]

theorem signTypeIdentity_5 (j : ℕ) (a T : ℤ) : (a + mulEqSubmonoid j * signType S.P j a T) / S.P = a / S.P := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast valuePos_11 S
  have ha := Int.emod_def a S.P
  unfold signType mulEqSubmonoid
  split_ifs with hj
  · rw [hj.neg_one_pow, one_mul]
    have e : a + ((T + a % S.P) % S.P - a % S.P) = S.P * (a / S.P) + (T + a % S.P) % S.P := by
      linarith
    rw [e, addEqQ_5 hP (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)]
  · rw [(Nat.not_even_iff_odd.1 hj).neg_one_pow]
    have e : a + -1 * (a % S.P - (a % S.P - T) % S.P) = S.P * (a / S.P) + (a % S.P - T) % S.P := by
      linarith
    rw [e, addEqQ_5 hP (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)]

theorem signTypeStrictBound (j : ℕ) (a T : ℤ) : |signType S.P j a T| < S.P := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast valuePos_11 S
  unfold signType
  rw [abs_lt]
  split_ifs
  · have h1 := Int.emod_nonneg (T + a % S.P) hP.ne'
    have h2 := Int.emod_lt_of_pos (T + a % S.P) hP
    have h3 := Int.emod_nonneg a hP.ne'
    have h4 := Int.emod_lt_of_pos a hP
    constructor <;> linarith
  · have h1 := Int.emod_nonneg (a % S.P - T) hP.ne'
    have h2 := Int.emod_lt_of_pos (a % S.P - T) hP
    have h3 := Int.emod_nonneg a hP.ne'
    have h4 := Int.emod_lt_of_pos a hP
    constructor <;> linarith

variable {S} {D : Type} [Fintype D] [DecidableEq D] (L : RedData S D)

theorem redDataLe (j : ℕ) (ω : MixedSampleSpace) (c : D) : |L.T j ω c| ≤ S.Ω := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast valuePos_11 S
  have mvPowerSeriesPderiv : (1 : ℤ) ≤ S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne S.Ω)
  induction j with
  | zero =>
    simp only [RedData.T]
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (L.submoduleExpIdentity_2 ω c)).le
  | succ j ih =>
    simp only [RedData.T]
    set t := signType S.P j (L.posOfNeZero j ω c) (L.T j ω c)
    have hd : (S.P : ℤ) ∣ L.T j ω c - t := by
      refine Int.dvd_of_emod_eq_zero ?_
      rw [Int.sub_emod, signTypeIdentity_3, sub_self, Int.zero_emod]
    obtain ⟨q, hq⟩ := hd
    rw [hq, Int.mul_ediv_cancel_left _ hP.ne']
    have ht : |t| < S.P := signTypeStrictBound S j (L.posOfNeZero j ω c) (L.T j ω c)
    have h1 : |(S.P : ℤ) * q| ≤ S.Ω + S.P - 1 := by
      rw [← hq]
      have := abs_sub (L.T j ω c) t
      omega
    rw [abs_mul, abs_of_pos hP] at h1
    nlinarith [abs_nonneg q]

theorem expIdentityIdentity_7 (j : ℕ) (ω : MixedSampleSpace) : expIdentity_12 S.P (L.X' j ω) = L.δ j ω := by
  have hdvd : S.P ∣ S.N j := ⟨S.AlgSpanBoundCondition j, mulIdentity_180 S j⟩
  funext c
  simp only [expIdentity_12, RedData.X', RedData.δ, RedData.X]
  rw [← ZMod.cast_eq_val, ZMod.cast_add hdvd, ZMod.cast_mul hdvd, ZMod.cast_natCast hdvd,
    ZMod.cast_intCast hdvd, ZMod.natCast_self, zero_mul, add_zero]

theorem redDataGt : IsDeterminedBy (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hV, hA⟩ := h
  funext j c
  simp only [RedData.H, RedData.posOfNeZero, hV, hA]

end ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.SubSumMatrixCases
