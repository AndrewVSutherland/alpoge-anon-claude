module

public import P.GaloisReductionEstimates.LocalResidueTowers.RedDataGt

@[expose] public section

noncomputable section

namespace ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.IhrEdivLtOfLtMulTheory

open ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory

theorem coordEqAlgebraMap (S : LogCondition_3) (x y : ℕ → ℤ)
    (hx0 : ∃ v : ℤ, 0 ≤ v ∧ v < S.cardOnePoint ∧ x 0 = S.Ω * v) (hy0 : ∃ v : ℤ, 0 ≤ v ∧ v < S.cardOnePoint ∧ y 0 = S.Ω * v)
    (hx : ∀ j, 1 ≤ j → j ≤ S.r → 0 ≤ x j ∧ x j < S.N j) (hy : ∀ j, 1 ≤ j → j ≤ S.r → 0 ≤ y j ∧ y j < S.N j)
    (hH : ∀ j < S.r, ((x j / S.P + x (j + 1) : ℤ) : ZMod (S.AlgSpanBoundCondition j)) = ((y j / S.P + y (j + 1) : ℤ) : ZMod (S.AlgSpanBoundCondition j)))
    (hC : x S.r / S.w = y S.r / S.w) :
    ∀ j ≤ S.r, x j = y j := by
  have hP : (0 : ℤ) < S.P := by have := S.hPBound_2; omega
  have hw : (0 : ℤ) < S.w := by exact_mod_cast S.hValuePos_10
  have hr := S.hOneLeR
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (S.P : ℤ) ^ (S.r - 1) * S.w := ⟨_, rfl⟩
  have hM0Impl : 0 < M := by rw [hM]; positivity
  have mvPowerSeriesPderiv : (S.Ω : ℤ) = S.P * M := by
    have e : S.r = S.r - 1 + 1 := by omega
    simp only [LogCondition_3.Ω, hM]
    push_cast
    rw [e, pow_succ, Nat.add_sub_cancel]
    ring
  have hEmodDef : ∀ j, M ∣ (S.AlgSpanBoundCondition j : ℤ) := fun j =>
    ⟨(S.P : ℤ) ^ (S.a + (S.r - j) * (S.υ + 1)), by simp only [LogCondition_3.AlgSpanBoundCondition, hM]; push_cast; ring⟩
  have hMulIdentity_374 : (S.AlgSpanBoundCondition 0 : ℤ) = M * S.cardOnePoint := by
    simp only [LogCondition_3.AlgSpanBoundCondition, LogCondition_3.cardOnePoint, hM, Nat.sub_zero]
    push_cast
    ring
  have hN : ∀ j, (S.N j : ℤ) = S.P * S.AlgSpanBoundCondition j := fun j => by
    have e : S.r = S.r - 1 + 1 := by omega
    simp only [LogCondition_3.N, LogCondition_3.AlgSpanBoundCondition, LogCondition_3.Ω]
    push_cast
    rw [e, pow_succ, Nat.add_sub_cancel]
    ring
  have hHImpl : ∀ j < S.r, (S.AlgSpanBoundCondition j : ℤ) ∣ (y j / S.P + y (j + 1)) - (x j / S.P + x (j + 1)) := fun j hj =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hH j hj)
  obtain ⟨valuationLtOne_9, hEmodDef_2, hValuationIdentity_66, hvx⟩ := hx0
  obtain ⟨valuationLePow_5, hValuationNeLtTrans, hValuationIdentity_37, hvy⟩ := hy0
  have hq0Impl : x 0 / S.P = M * valuationLtOne_9 ∧ y 0 / S.P = M * valuationLePow_5 :=
    ⟨by rw [hvx, mvPowerSeriesPderiv, mul_assoc]; exact Int.mul_ediv_cancel_left _ hP.ne',
      by rw [hvy, mvPowerSeriesPderiv, mul_assoc]; exact Int.mul_ediv_cancel_left _ hP.ne'⟩
  have hrem : ∀ a b : ℤ, |a % S.P - b % S.P| < S.P := fun a b => by
    have h1 := Int.emod_nonneg a hP.ne'
    have h2 := Int.emod_lt_of_pos a hP
    have h3 := Int.emod_nonneg b hP.ne'
    have h4 := Int.emod_lt_of_pos b hP
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hupImpl : ∀ k, 1 ≤ k → k ≤ S.r → ((S.P : ℤ) ^ (S.r - k) * S.w ∣ x k - y k) ∧
      ∀ i, 1 ≤ i → i < k → x i % S.P = y i % S.P := by
    intro k hk1Impl
    induction k, hk1Impl using Nat.le_induction with
    | base =>
      intro _
      refine ⟨?_, fun i hi hi' => absurd hi' (by omega)⟩
      have h := (hEmodDef 0).trans (hHImpl 0 (by omega))
      rw [hq0Impl.1, hq0Impl.2] at h
      have e : x 1 - y 1 = M * (valuationLePow_5 - valuationLtOne_9) - ((M * valuationLePow_5 + y (0 + 1)) - (M * valuationLtOne_9 + x (0 + 1))) := by ring
      rw [← hM, e]
      exact dvd_sub (dvd_mul_right _ _) h
    | succ k hk ih =>
      intro hMulNonneg
      obtain ⟨succInProof_14, ihr⟩ := ih (by omega)
      obtain ⟨t, ht⟩ : ∃ t, S.r = k + 1 + t := ⟨S.r - (k + 1), by omega⟩
      have e1 : S.r - k = t + 1 := by omega
      have e2 : S.r - (k + 1) = t := by omega
      have e3Impl : S.r - 1 = k + t := by omega
      rw [e1] at succInProof_14
      rw [e2]
      have hh := hHImpl k (by omega)
      have ex := Int.emod_def (x k) S.P
      have eyImpl := Int.emod_def (y k) S.P
      have key : (x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1)) =
          (x k - y k) + S.P * ((y k / S.P + y (k + 1)) - (x k / S.P + x (k + 1))) := by
        linear_combination ex - eyImpl
      have hQ : (S.P : ℤ) ^ (t + 1) * S.w ∣ (x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1)) := by
        rw [key]
        refine dvd_add succInProof_14 ?_
        have hPowBound_76 : (S.P : ℤ) ^ (t + 1) * S.w ∣ S.P * M :=
          ⟨(S.P : ℤ) ^ k, by rw [hM, e3Impl]; ring⟩
        exact hPowBound_76.trans (mul_dvd_mul_left _ ((hEmodDef k).trans hh))
      have hPQ : (S.P : ℤ) ∣ (S.P : ℤ) ^ (t + 1) * S.w := ⟨(S.P : ℤ) ^ t * S.w, by ring⟩
      have he : x k % S.P - y k % S.P = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd ?_ (hrem _ _)
        have h := hPQ.trans hQ
        have e : x k % S.P - y k % S.P =
            ((x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1))) + S.P * (x (k + 1) - y (k + 1)) := by
          ring
        rw [e]
        exact dvd_add h (dvd_mul_right _ _)
      refine ⟨?_, fun i hi hi' => ?_⟩
      · rw [he, zero_sub] at hQ
        have e : (S.P : ℤ) ^ (t + 1) * S.w = S.P * ((S.P : ℤ) ^ t * S.w) := by ring
        rw [e, dvd_neg] at hQ
        exact (mul_dvd_mul_iff_left hP.ne').1 hQ
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
        · exact ihr i hi h
        · subst h
          linarith
  obtain ⟨hdr, hres⟩ := hupImpl S.r hr le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hdr
  have htop : x S.r = y S.r := by
    have ex := Int.emod_def (x S.r) S.w
    have eyImpl := Int.emod_def (y S.r) S.w
    have h1 := Int.emod_nonneg (x S.r) hw.ne'
    have h2 := Int.emod_lt_of_pos (x S.r) hw
    have h3 := Int.emod_nonneg (y S.r) hw.ne'
    have h4 := Int.emod_lt_of_pos (y S.r) hw
    have e : x S.r - y S.r = x S.r % S.w - y S.r % S.w := by
      rw [hC] at ex
      linarith
    have h0 := Int.eq_zero_of_abs_lt_dvd hdr (by rw [e]; exact abs_lt.2 ⟨by linarith, by linarith⟩)
    linarith
  have hdownImpl : ∀ k ≤ S.r, x (S.r - k) = y (S.r - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using htop
    | succ k ih =>
      intro hk
      obtain ⟨j, hj⟩ : ∃ j, S.r - (k + 1) = j := ⟨_, rfl⟩
      have hj1 : S.r - k = j + 1 := by omega
      rw [hj]
      have hnext := ih (by omega)
      rw [hj1] at hnext
      have hh := hHImpl j (by omega)
      rw [hnext, add_sub_add_right_eq_sub] at hh
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        rw [hq0Impl.1, hq0Impl.2, hMulIdentity_374, ← mul_sub] at hh
        have hvImpl := Int.eq_zero_of_abs_lt_dvd ((mul_dvd_mul_iff_left hM0Impl.ne').1 hh)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
        rw [hvx, hvy]
        have : valuationLtOne_9 = valuationLePow_5 := by linarith
        rw [this]
      · obtain ⟨hx1, hx2⟩ := hx j hpos (by omega)
        obtain ⟨hy1, hy2⟩ := hy j hpos (by omega)
        have hNsubH : (0 : ℤ) < S.AlgSpanBoundCondition j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (S.AlgSpanBoundCondition j))
        have powBoundCastInjective : x j / S.P < S.AlgSpanBoundCondition j := Int.ediv_lt_of_lt_mul hP (by rw [mul_comm, ← hN]; exact hx2)
        have hEdivLtOfLtMulIdentity : y j / S.P < S.AlgSpanBoundCondition j := Int.ediv_lt_of_lt_mul hP (by rw [mul_comm, ← hN]; exact hy2)
        have hEdivNonnegIdentity_3 := Int.ediv_nonneg hx1 hP.le
        have hEdivNonnegIdentity := Int.ediv_nonneg hy1 hP.le
        have hq := Int.eq_zero_of_abs_lt_dvd hh (abs_lt.2 ⟨by linarith, by linarith⟩)
        have hr' := hres j hpos (by omega)
        have ex := Int.emod_def (x j) S.P
        have eyImpl := Int.emod_def (y j) S.P
        have hq' : x j / S.P = y j / S.P := by linarith
        rw [hq'] at ex
        linarith
  intro j hj
  have h := hdownImpl (S.r - j) (by omega)
  rwa [Nat.sub_sub_self hj] at h

end ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.IhrEdivLtOfLtMulTheory
