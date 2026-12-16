module
public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition

public section

namespace Corollaries.ConductorCountBounds

open AbcStatement

private theorem factorizationEqSum {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod fun p hp => (hS p hp).ne_zero, Finset.sum_apply',
    Finset.sum_congr rfl fun p hp => by rw [(hS p hp).factorization, Finsupp.single_apply]]
  simp

private theorem bDivisibility_2 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ negCubicDiscr A B) (hA : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have realInProof_45 := Nat.prime_iff_prime_int.mp hp
  have memComplSingletonIff_3 : (p : ℤ) ∣ 27 * B ^ 2 :=
    (dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hA three_ne_zero) 4)).mp hD
  rcases realInProof_45.dvd_or_dvd memComplSingletonIff_3 with h | h
  · have h3 : p ∣ 3 ^ 3 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    omega
  · exact realInProof_45.dvd_of_dvd_pow h

private theorem aDivisibility_10 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ negCubicDiscr A B) (hB : (p : ℤ) ∣ B) : (p : ℤ) ∣ A := by
  have realInProof_45 := Nat.prime_iff_prime_int.mp hp
  have h4 : (p : ℤ) ∣ 4 * A ^ 3 :=
    (dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hB two_ne_zero) 27)).mp hD
  rcases realInProof_45.dvd_or_dvd h4 with h | h
  · have h2 : p ∣ 2 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    omega
  · exact realInProof_45.dvd_of_dvd_pow h

private theorem factorizationIdentity_10 {q : ℕ} (hq : q.Prime) (k c : ℕ) {m : ℕ}
    (hm : m ≠ 0) (p : ℕ) :
    (q ^ k * m ^ c).factorization p = (if q = p then k else 0) + c * m.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero k hq.ne_zero) (pow_ne_zero c hm), Finsupp.add_apply,
    hq.factorization_pow, Finsupp.single_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]

private theorem addBound_670 {p r s k n α β δ u v w G : ℕ} (hp : p = 2 ∨ p = 3 ∨ 5 ≤ p)
    (hr : r ≤ 1 ∧ (1 ≤ r → 1 ≤ u + v + w))
    (hs : s ≤ 1 ∧ (1 ≤ s → 5 ≤ p ∧ 1 ≤ α ∧ 1 ≤ β ∧ u + v + w = 0))
    (hu : u + G = (if 2 = p then 2 else 0) + 3 * α)
    (hvImpl : v + G = (if 3 = p then 3 else 0) + 2 * β) (hw : w + G = δ)
    (hG : G = min ((if 2 = p then 2 else 0) + 3 * α) ((if 3 = p then 3 else 0) + 2 * β))
    (hred : ¬ (4 ≤ α ∧ 6 ≤ β)) (hk2Impl : p = 2 → 12 ≤ k) (hk3 : p = 3 → 14 ≤ k)
    (hn1 : 5 ≤ p → 1 ≤ δ → 1 ≤ n) (hn2 : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 2 ≤ n)
    (hab : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 1 ≤ β) (hba : 5 ≤ p → 1 ≤ δ → 1 ≤ β → 1 ≤ α) :
    r + G + s ≤ k + n + α + β := by
  rcases hp with rfl | rfl | h5
  · norm_num at hu hvImpl hG
    have := hk2Impl rfl
    clear hk3 hn1 hn2 hab hba hw
    omega
  · norm_num at hu hvImpl hG
    have := hk3 rfl
    clear hk2Impl hn1 hn2 hab hba hw
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hG
    rw [ite_eq_right (by omega)] at hu
    rw [ite_eq_right (by omega)] at hvImpl
    clear hk2Impl hk3
    rcases Nat.eq_zero_or_pos δ with hδ | hδ
    · clear hn1 hn2 hab hba
      omega
    · have := hn1 h5 hδ
      replace hn2 := hn2 h5 hδ
      replace hab := hab h5 hδ
      replace hba := hba h5 hδ
      omega

theorem hTripleHtriple : CorollariesCondition_133 := by
  intro hTriple A B hred hA hB hD
  obtain ⟨-, -, -, -, htriple⟩ := hTriple A B hA hB hD
  have ha : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hb : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hd : (negCubicDiscr A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have hA3 : 2 ^ 2 * A.natAbs ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
  have hB2 : 3 ^ 3 * B.natAbs ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  have hg : gcdNatAbs A B ≠ 0 := Nat.gcd_ne_zero_left (by norm_num at hA3 ⊢; exact hA3)
  have hgA : (gcdNatAbs A B : ℤ) ∣ 4 * A ^ 3 := by
    rw [Int.natCast_dvd]
    simpa [gcdNatAbs, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _
  have hgB : (gcdNatAbs A B : ℤ) ∣ 27 * B ^ 2 := by
    rw [Int.natCast_dvd]
    simpa [gcdNatAbs, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _
  have hU : (corollariesInProof_55 A B).natAbs * gcdNatAbs A B = 2 ^ 2 * A.natAbs ^ 3 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgA)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hV : (corollariesInProof_58 A B).natAbs * gcdNatAbs A B = 3 ^ 3 * B.natAbs ^ 2 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgB)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hW : (corollariesInProof_70 A B).natAbs * gcdNatAbs A B = (negCubicDiscr A B).natAbs := by
    have h : corollariesInProof_70 A B * gcdNatAbs A B = negCubicDiscr A B := by
      rw [corollariesInProof_70, add_mul, corollariesInProof_55, corollariesInProof_58, Int.ediv_mul_cancel hgA,
        Int.ediv_mul_cancel hgB, negCubicDiscr]
    rw [← h, Int.natAbs_mul, Int.natAbs_natCast]
  have habc : (natAbsInProof_7 A B).1 * (natAbsInProof_7 A B).2 * ((natAbsInProof_7 A B).1 + (natAbsInProof_7 A B).2) =
      (corollariesInProof_55 A B).natAbs * (corollariesInProof_58 A B).natAbs * (corollariesInProof_70 A B).natAbs := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hg) 3) ?_
    rw [htriple, ← hW]
    norm_num at hU hV
    rw [← hU, ← hV]
    ring
  rw [habc]
  set U := (corollariesInProof_55 A B).natAbs
  set V := (corollariesInProof_58 A B).natAbs
  set W := (corollariesInProof_70 A B).natAbs
  set g := gcdNatAbs A B
  have hU0Impl : U ≠ 0 := left_ne_zero_of_mul (hU ▸ hA3)
  have hV0 : V ≠ 0 := left_ne_zero_of_mul (hV ▸ hB2)
  have hPolynomialGtAlgebraMap : W ≠ 0 := left_ne_zero_of_mul (hW ▸ hd)
  have hMulNeMulNeZero_5 : U * V * W ≠ 0 := mul_ne_zero (mul_ne_zero hU0Impl hV0) hPolynomialGtAlgebraMap
  have hr : naturalRadical (U * V * W) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hs : gcdNatAbs_2 A B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  have hN : natAbsPrimeFactors_2 A B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => by
    have hq0Impl := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    split_ifs
    exacts [pow_ne_zero 2 hq0Impl, hq0Impl]
  have hK : corollariesInProof_10 ≠ 0 := by norm_num [corollariesInProof_10]
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (by positivity)) ((Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero hr hg) hs) (by positivity)).mp (Finsupp.le_def.mpr fun p => ?_))
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul (mul_ne_zero hr hg) hs, Nat.factorization_mul hr hg,
    Nat.factorization_mul (by positivity) hb, Nat.factorization_mul (by positivity) ha,
    Nat.factorization_mul hK hN]
  simp only [Finsupp.add_apply]
  have hFactorizationIdentity : (U * V * W).factorization p =
      U.factorization p + V.factorization p + W.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero hU0Impl hV0) hPolynomialGtAlgebraMap, Nat.factorization_mul hU0Impl hV0]
    rfl
  have hMulIff_3 : p ∣ U * V * W ↔
      1 ≤ U.factorization p + V.factorization p + W.factorization p := by
    rw [hp.dvd_iff_one_le_factorization hMulNeMulNeZero_5, hFactorizationIdentity]
  have hNatAbsIdentity_4 : ∀ {z : ℤ}, z ≠ 0 → ((p : ℤ) ∣ z ↔ 1 ≤ z.natAbs.factorization p) := fun hz => by
    rw [Int.natCast_dvd, hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hz)]
  have hradImpl : (naturalRadical (U * V * W)).factorization p ≤ 1 ∧ (1 ≤ (naturalRadical (U * V * W)).factorization p →
      1 ≤ U.factorization p + V.factorization p + W.factorization p) := by
    rw [naturalRadical, factorizationEqSum fun q hq => Nat.prime_of_mem_primeFactors hq]
    split_ifs with h
    · exact ⟨le_rfl, fun _ => hMulIff_3.mp (Nat.dvd_of_mem_primeFactors h)⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have htwImpl : (gcdNatAbs_2 A B).factorization p ≤ 1 ∧ (1 ≤ (gcdNatAbs_2 A B).factorization p →
      5 ≤ p ∧ 1 ≤ A.natAbs.factorization p ∧ 1 ≤ B.natAbs.factorization p ∧
        U.factorization p + V.factorization p + W.factorization p = 0) := by
    rw [gcdNatAbs_2, factorizationEqSum fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1]
    split_ifs with h
    · obtain ⟨hmem, h5, hPrimeNatAbs⟩ := Finset.mem_filter.mp h
      have hpg := Nat.dvd_of_mem_primeFactors hmem
      rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, hMulIff_3] at hPrimeNatAbs
      exact ⟨le_rfl, fun _ => ⟨h5, (hp.dvd_iff_one_le_factorization ha).mp
        (hpg.trans (Nat.gcd_dvd_left _ _)), (hp.dvd_iff_one_le_factorization hb).mp
        (hpg.trans (Nat.gcd_dvd_right _ _)), by omega⟩⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have hfU : U.factorization p + g.factorization p =
      (if 2 = p then 2 else 0) + 3 * A.natAbs.factorization p := by
    rw [← factorizationIdentity_10 Nat.prime_two 2 3 ha, ← hU,
      Nat.factorization_mul hU0Impl hg, Finsupp.add_apply]
  have hfVImpl : V.factorization p + g.factorization p =
      (if 3 = p then 3 else 0) + 2 * B.natAbs.factorization p := by
    rw [← factorizationIdentity_10 Nat.prime_three 3 2 hb, ← hV,
      Nat.factorization_mul hV0 hg, Finsupp.add_apply]
  have hfW : W.factorization p + g.factorization p = (negCubicDiscr A B).natAbs.factorization p := by
    rw [← hW, Nat.factorization_mul hPolynomialGtAlgebraMap hg, Finsupp.add_apply]
  have hfg : g.factorization p = min ((2 ^ 2 * A.natAbs ^ 3).factorization p)
      ((3 ^ 3 * B.natAbs ^ 2).factorization p) := by
    rw [show g = Nat.gcd (2 ^ 2 * A.natAbs ^ 3) (3 ^ 3 * B.natAbs ^ 2) from rfl,
      Nat.factorization_gcd hA3 hB2, Finsupp.inf_apply]
  rw [factorizationIdentity_10 Nat.prime_two 2 3 ha,
    factorizationIdentity_10 Nat.prime_three 3 2 hb] at hfg
  have primeCondition_25 : ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
    rintro ⟨h4, h6Impl⟩
    have h4Impl := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization ha).mpr h4)
    have hMulLeOne_2 := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hb).mpr h6Impl)
    push_cast at h4Impl hMulLeOne_2
    exact hred p hp ⟨h4Impl, hMulLeOne_2⟩
  have hK2 : p = 2 → 12 ≤ corollariesInProof_10.factorization p := by
    rintro rfl
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hK).mp (dvd_mul_right _ _)
  have subgroupInProof_124 : p = 3 → 14 ≤ corollariesInProof_10.factorization p := by
    rintro rfl
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hK).mp (dvd_mul_left _ _)
  have hNormalCoreEqBy : 5 ≤ p → 1 ≤ (negCubicDiscr A B).natAbs.factorization p →
      (if (p : ℤ) ∣ A then p ^ 2 else p) ∣ natAbsPrimeFactors_2 A B := fun h5 hδ =>
    Finset.dvd_prod_of_mem (fun q : ℕ => if (q : ℤ) ∣ A then q ^ 2 else q)
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, (hp.dvd_iff_one_le_factorization hd).mpr hδ, hd⟩, h5⟩)
  have hN1 : 5 ≤ p → 1 ≤ (negCubicDiscr A B).natAbs.factorization p →
      1 ≤ (natAbsPrimeFactors_2 A B).factorization p := fun h5 hδ => by
    have h := hNormalCoreEqBy h5 hδ
    split_ifs at h
    · exact (hp.dvd_iff_one_le_factorization hN).mp ((dvd_pow_self p two_ne_zero).trans h)
    · exact (hp.dvd_iff_one_le_factorization hN).mp h
  have hN2 : 5 ≤ p → 1 ≤ (negCubicDiscr A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 2 ≤ (natAbsPrimeFactors_2 A B).factorization p :=
    fun h5 hδ hα => by
      have h := hNormalCoreEqBy h5 hδ
      rw [ite_eq_left ((hNatAbsIdentity_4 hA).mpr hα)] at h
      exact (hp.pow_dvd_iff_le_factorization hN).mp h
  have hAB : 5 ≤ p → 1 ≤ (negCubicDiscr A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 1 ≤ B.natAbs.factorization p := fun h5 hδ hα =>
    (hNatAbsIdentity_4 hB).mp (bDivisibility_2 hp h5 ((hNatAbsIdentity_4 hD).mpr hδ) ((hNatAbsIdentity_4 hA).mpr hα))
  have hBA : 5 ≤ p → 1 ≤ (negCubicDiscr A B).natAbs.factorization p →
      1 ≤ B.natAbs.factorization p → 1 ≤ A.natAbs.factorization p := fun h5 hδ hβ =>
    (hNatAbsIdentity_4 hA).mp (aDivisibility_10 hp h5 ((hNatAbsIdentity_4 hD).mpr hδ) ((hNatAbsIdentity_4 hB).mpr hβ))
  have hPowEqZeroLe : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  have hp2 := hp.two_le
  exact addBound_670 (by omega) hradImpl htwImpl hfU hfVImpl hfW hfg primeCondition_25 hK2 subgroupInProof_124 hN1 hN2 hAB hBA

end Corollaries.ConductorCountBounds
