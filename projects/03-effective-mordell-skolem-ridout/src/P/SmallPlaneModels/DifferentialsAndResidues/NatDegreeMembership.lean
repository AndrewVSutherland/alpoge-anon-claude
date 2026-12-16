module
public import P.SmallPlaneModels.BranchClasses.CarrierCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.AddSubgroupMonoEqZeroOfNegEqZeroOf
open Polynomial
variable {T : Type*} [CommRing T] (Φ : AddSubgroupMonoEqZeroOfNegEqZeroOf T)

private theorem natDegreeEqDegree_2 [Nontrivial T] {w : ℕ} {D : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.carrierCoeff w).F (w * D.natDegree) 0) (n : ℕ) :
    ∀ {a : ℤ} {b : ℕ} {N : T[X]}, N.degree < n → N ∈ (Φ.carrierCoeff w).F a b →
      ∃ q r : T[X], q ∈ (Φ.carrierCoeff w).F (a - w * D.natDegree) b ∧ r ∈ (Φ.carrierCoeff w).F a b ∧
        r + D * q = N ∧ r.degree < D.degree := by
  induction n with
  | zero =>
    intro a b N hN hNF
    have h0 : N = 0 := by
      rw [← degree_eq_bot]
      exact WithBot.lt_coe_bot.mp hN
    subst h0
    exact ⟨0, 0, zero_mem _, zero_mem _, by simp, by
      rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hm.ne_zero⟩
  | succ n ih =>
    intro a b N hN hNF
    by_cases hlt : N.degree < D.degree
    · exact ⟨0, N, zero_mem _, hNF, by simp, hlt⟩
    rw [not_lt] at hlt
    have inlInr : N ≠ 0 := by
      rintro rfl
      simp [hm.ne_zero] at hlt
    have hmn : D.natDegree ≤ N.natDegree := natDegree_le_natDegree hlt
    set k := N.natDegree - D.natDegree with hk
    set P : T[X] := C N.leadingCoeff * X ^ k with hP
    have hlc : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr inlInr
    have hMvPolynomialIdentity_4 : P ∈ (Φ.carrierCoeff w).F (a - w * D.natDegree) b := by
      have h1 := (Φ.carrierCoeff w).mul_mem (Φ.carrierCoeffMembership w ((Φ.carrierCoeffIffCoeff.1 hNF) N.natDegree))
        ((Φ.carrierCoeff w).comapLinearMap (Φ.carrierCoeffMembership_2 w) k)
      convert h1 using 2
      · rw [hk, Nat.cast_sub hmn]; ring
      · simp
    have hdInProof : P * D ∈ (Φ.carrierCoeff w).F a b := by
      convert (Φ.carrierCoeff w).mul_mem hMvPolynomialIdentity_4 hD using 2
      simp
    have hdegImpl : (P * D).degree = N.degree := by
      rw [hm.degree_mul, hP, degree_C_mul_X_pow k hlc, degree_eq_natDegree inlInr,
        degree_eq_natDegree hm.ne_zero, hk]
      norm_cast
      omega
    have hsub : (N - P * D).degree < N.degree := by
      apply degree_sub_lt_left hdegImpl.symm inlInr
      rw [leadingCoeff_mul_monic hm, hP, leadingCoeff_C_mul_X_pow]
    have hle : N.degree ≤ n := by
      rw [degree_eq_natDegree inlInr] at hN ⊢
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hN)
    obtain ⟨q, r, hq, hr, hrq, hrd⟩ := ih (hsub.trans_le hle) (sub_mem hNF hdInProof)
    refine ⟨q + P, r, add_mem hq hMvPolynomialIdentity_4, hr, ?_, hrd⟩
    rw [mul_add, ← add_assoc, hrq]
    ring

theorem subsingletonOrNontrivialMem {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.carrierCoeff w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.carrierCoeff w).F a b) :
    N %ₘ D ∈ (Φ.carrierCoeff w).F a b := by
  cases subsingleton_or_nontrivial T
  · rwa [Subsingleton.elim (N %ₘ D) N]
  have hdegImpl : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, -, hr, hrq, hrd⟩ := Φ.natDegreeEqDegree_2 hm hD (N.natDegree + 1) hdegImpl hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).2]

theorem natDegreeMembership_2 {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.carrierCoeff w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.carrierCoeff w).F a b) :
    N /ₘ D ∈ (Φ.carrierCoeff w).F (a - w * D.natDegree) b := by
  cases subsingleton_or_nontrivial T
  · rw [Subsingleton.elim (N /ₘ D) 0]; exact zero_mem _
  have hdegImpl : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, hq, -, hrq, hrd⟩ := Φ.natDegreeEqDegree_2 hm hD (N.natDegree + 1) hdegImpl hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).1]

end Arithmetic.CurveReduction.AddSubgroupMonoEqZeroOfNegEqZeroOf
