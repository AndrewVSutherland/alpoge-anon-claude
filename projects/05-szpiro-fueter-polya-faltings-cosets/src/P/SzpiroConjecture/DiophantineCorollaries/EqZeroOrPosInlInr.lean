module
public import P.SzpiroConjecture.DiophantineCorollaries.LogMaxCondition

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma naturalRadicalIdentity_4 {y q : ℕ} (hq : q ≠ 0) : naturalRadical (y ^ q) = naturalRadical y := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow y hq]

private lemma naturalRadicalLeY_2 {y : ℕ} (hy : y ≠ 0) : naturalRadical y ≤ y :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (Nat.prod_primeFactors_dvd y)

private lemma oneLeNaturalRadical (y : ℕ) : 1 ≤ naturalRadical y :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma qLtLog {y q K D : ℕ} (hy : 2 ≤ y) (h : y ^ q ≤ D * y ^ K) :
    q < K + Nat.log 2 D + 1 := by
  have hD : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have isUnitInProof_124 : 2 ^ (Nat.log 2 D + 1) ≤ y ^ (Nat.log 2 D + 1) := Nat.pow_le_pow_left hy _
  have hIsIntegralIdentity : 0 < y ^ K := pow_pos (by omega) K
  have hlt : y ^ q < y ^ (K + Nat.log 2 D + 1) := by
    calc y ^ q ≤ D * y ^ K := h
      _ < y ^ (Nat.log 2 D + 1) * y ^ K :=
          Nat.mul_lt_mul_of_pos_right (hD.trans_le isUnitInProof_124) hIsIntegralIdentity
      _ = y ^ (K + Nat.log 2 D + 1) := by rw [← pow_add]; ring_nf
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt

theorem eqZeroOrPosInlInr : CoprimeConditionMaxCondition := by
  intro κ C hR g hg k N y q hcop hcongInProof_3 hy hN
  rcases Nat.eq_zero_or_pos q with hq | hq
  · omega
  have hy0 : y ≠ 0 := by omega
  have inlInr : 0 < N := by rw [hN]; exact pow_pos (by omega) q
  have hb := hR g hg k N inlInr hcop hcongInProof_3
  rw [hN, naturalRadicalIdentity_4 hq.ne'] at hb
  have isIntegralAdjoin_72 : y ^ q ≤ C g k * naturalRadical y ^ κ g k := by exact_mod_cast hb
  have hle : C g k * naturalRadical y ^ κ g k ≤ max (C g k) 1 * y ^ max (κ g k) 1 :=
    Nat.mul_le_mul (le_max_left _ _)
      ((Nat.pow_le_pow_right (oneLeNaturalRadical y) (le_max_left _ _)).trans
        (Nat.pow_le_pow_left (naturalRadicalLeY_2 hy0) _))
  exact (qLtLog hy (isIntegralAdjoin_72.trans hle)).le

end Corollaries
