module

public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

private theorem valuePos_250 {A : ℤ} (B : ℤ) (hA : A ≠ 0) : 0 < gcdNatAbs A B :=
  Nat.gcd_pos_of_pos_left _ (by positivity)

private theorem mulEqPow_64 (A B : ℤ) : corollariesInProof_55 A B * gcdNatAbs A B = 4 * A ^ 3 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [gcdNatAbs, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _

private theorem mulEqPow_85 (A B : ℤ) :
    corollariesInProof_58 A B * gcdNatAbs A B = 27 * B ^ 2 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [gcdNatAbs, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _

private theorem addIdentity_1250 {A B : ℤ} {a b : ℕ} (hA : A ≠ 0) (h : natAbsInProof_7 A B = (a, b)) :
    (corollariesInProof_55 A B = a ∧ corollariesInProof_58 A B = b) ∨ (corollariesInProof_55 A B = -b ∧ corollariesInProof_58 A B = a + b) ∨
      (corollariesInProof_55 A B = -(a + b) ∧ corollariesInProof_58 A B = a) := by
  have hvImpl : 0 ≤ corollariesInProof_58 A B := by
    have h1 := mulEqPow_85 A B
    have h2 : (0 : ℤ) < gcdNatAbs A B := by exact_mod_cast valuePos_250 B hA
    nlinarith [sq_nonneg B]
  unfold natAbsInProof_7 corollariesInProof_70 at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem factorizationEqNatAbs_3 {A : ℤ} (B : ℤ) (hA : A ≠ 0) (p : ℕ) :
    (4 : ℕ).factorization p + 3 * A.natAbs.factorization p =
      (corollariesInProof_55 A B).natAbs.factorization p + (gcdNatAbs A B).factorization p := by
  have h : (corollariesInProof_55 A B).natAbs * gcdNatAbs A B = 4 * A.natAbs ^ 3 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (mulEqPow_64 A B)
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hu : (corollariesInProof_55 A B).natAbs ≠ 0 := by
    rintro hu; simp [hu, hA] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul hu (valuePos_250 B hA).ne', Nat.factorization_mul
    (by norm_num : (4 : ℕ) ≠ 0) (pow_ne_zero 3 hA'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem factorizationEqNatAbs_2 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (p : ℕ) :
    (27 : ℕ).factorization p + 2 * B.natAbs.factorization p =
      (corollariesInProof_58 A B).natAbs.factorization p + (gcdNatAbs A B).factorization p := by
  have h : (corollariesInProof_58 A B).natAbs * gcdNatAbs A B = 27 * B.natAbs ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (mulEqPow_85 A B)
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hvImpl : (corollariesInProof_58 A B).natAbs ≠ 0 := by
    rintro hvImpl; simp [hvImpl, hB] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul hvImpl (valuePos_250 B hA).ne', Nat.factorization_mul
    (by norm_num : (27 : ℕ) ≠ 0) (pow_ne_zero 2 hB'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem natAbsBound_20 {A B : ℤ} (hr : PrimeCondition A B) (hA : A ≠ 0)
    (hB : B ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
  rintro ⟨h4, h6Impl⟩
  refine hr p hp ⟨?_, ?_⟩
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hA)).mpr h4
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hB)).mpr h6Impl

private theorem natAbsIff_4 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) {p : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (hAddEqOne : ¬ (p : ℤ) ∣ corollariesInProof_55 A B * corollariesInProof_58 A B * corollariesInProof_70 A B) :
    p ∣ gcdNatAbs_2 A B ↔ 2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p := by
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hu : (corollariesInProof_55 A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      hAddEqOne (((Int.natCast_dvd.mpr h).mul_right _).mul_right _)
  have hvImpl : (corollariesInProof_58 A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      hAddEqOne (((Int.natCast_dvd.mpr h).mul_left _).mul_right _)
  have h4 : (4 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have memComplSingletonIff_3 : (27 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by norm_num; exact h))
    omega
  have hc := factorizationEqNatAbs_3 B hA p
  have hs := factorizationEqNatAbs_2 hA hB p
  have hgcd : Nat.gcd A.natAbs B.natAbs ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  unfold gcdNatAbs_2
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq.1.1).mp hpq
    have h1 := (hp.dvd_iff_one_le_factorization hA').mp (hq.1.2.1.trans (Nat.gcd_dvd_left _ _))
    omega
  · rintro ⟨h2, -⟩
    refine ⟨p, ?_, dvd_rfl⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hp, Nat.dvd_gcd ?_ ?_, hgcd⟩, h5, hAddEqOne⟩
    · exact (hp.dvd_iff_one_le_factorization hA').mpr (by omega)
    · exact (hp.dvd_iff_one_le_factorization hB').mpr (by omega)

private theorem aIdentity_181 {A B A' B' : ℤ} (hr : PrimeCondition A B) (hr' : PrimeCondition A' B')
    (hA : A ≠ 0) (hB : B ≠ 0) (hA' : A' ≠ 0) (hB' : B' ≠ 0)
    (hu : corollariesInProof_55 A B = corollariesInProof_55 A' B') (hvImpl : corollariesInProof_58 A B = corollariesInProof_58 A' B')
    (hLtInProof_10 : 0 < B ↔ 0 < B')
    (primeInProof_33 : ∀ p : ℕ, p.Prime →
      (2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p ↔
        2 ≤ A'.natAbs.factorization p ∧ 3 ≤ B'.natAbs.factorization p)) :
    A = A' ∧ B = B' := by
  have hg : gcdNatAbs A B = gcdNatAbs A' B' := by
    refine Nat.eq_of_factorization_eq (valuePos_250 B hA).ne' (valuePos_250 B' hA').ne' fun p => ?_
    by_cases hp : p.Prime
    · have := factorizationEqNatAbs_3 B hA p
      have := factorizationEqNatAbs_3 B' hA' p
      have := factorizationEqNatAbs_2 hA hB p
      have := factorizationEqNatAbs_2 hA' hB' p
      have := natAbsBound_20 hr hA hB hp
      have := natAbsBound_20 hr' hA' hB' hp
      have := primeInProof_33 p hp
      rw [hu, hvImpl] at *
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have toIntegerInProof := mulEqPow_64 A B
  have hsq := mulEqPow_85 A B
  rw [hu, hvImpl, hg, mulEqPow_64] at *
  rw [hg, mulEqPow_85] at hsq
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective (by linarith), ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : B ^ 2 = B' ^ 2) with h | h <;> omega

theorem htriplePrimeFactors : CorollariesCondition_155 := by
  classical
  intro htriple a b s F hF
  set P := (6 * a * b * (a + b)).primeFactors with hPdef
  set T : Finset (ℤ × ℤ) := {((a : ℤ), (b : ℤ)), (-(b : ℤ), (a : ℤ) + b), (-((a : ℤ) + b), (a : ℤ))}
  let key : ℤ × ℤ → (ℤ × ℤ) × Bool × Finset ℕ := fun q =>
    ((corollariesInProof_55 q.1 q.2, corollariesInProof_58 q.1 q.2), decide (0 < q.2),
      P.filter fun p => 2 ≤ q.1.natAbs.factorization p ∧ 3 ≤ q.2.natAbs.factorization p)
  have hmaps : Set.MapsTo key F
      ((T ×ˢ ((Finset.univ : Finset Bool) ×ˢ P.powerset) : Finset _) : Set _) := by
    intro q hq
    obtain ⟨-, hA, -, -, hab, -⟩ := hF q (Finset.mem_coe.mp hq)
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_powerset,
      Finset.filter_subset, and_true, key, T, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    exact addIdentity_1250 hA hab
  have hinj : Set.InjOn key F := by
    intro q hq q' hq' hkeyImpl
    obtain ⟨hr, hA, hB, hD, hab, hs⟩ := hF q (Finset.mem_coe.mp hq)
    obtain ⟨hr', hA', hB', -, hab', hs'⟩ := hF q' (Finset.mem_coe.mp hq')
    simp only [key, Prod.mk.injEq, decide_eq_decide] at hkeyImpl
    obtain ⟨⟨hu, hvImpl⟩, hLtInProof_10, hRangeIdentity_5⟩ := hkeyImpl
    have ha := (htriple q.1 q.2 hA hB hD).1
    have hb := (htriple q.1 q.2 hA hB hD).2.1
    rw [hab] at ha hb
    have hn : 6 * a * b * (a + b) ≠ 0 := by positivity
    refine Prod.ext_iff.mpr (aIdentity_181 hr hr' hA hB hA' hB' hu hvImpl hLtInProof_10 fun p hp => ?_)
    by_cases hpP : p ∈ P
    · have := congrArg (p ∈ ·) hRangeIdentity_5
      simpa [hpP] using this
    have hPrimeNatAbs : ¬ p ∣ 6 * a * b * (a + b) := fun h => hpP (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)
    have h5 : 5 ≤ p := by
      have h2 : p ≠ 2 := by rintro rfl; exact hPrimeNatAbs ⟨3 * a * b * (a + b), by ring⟩
      have h3 : p ≠ 3 := by rintro rfl; exact hPrimeNatAbs ⟨2 * a * b * (a + b), by ring⟩
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      have := hp.two_le
      omega
    have hAddEqOne : ¬ (p : ℤ) ∣ corollariesInProof_55 q.1 q.2 * corollariesInProof_58 q.1 q.2 * corollariesInProof_70 q.1 q.2 := by
      intro h
      apply hPrimeNatAbs
      have hprodImpl : corollariesInProof_55 q.1 q.2 * corollariesInProof_58 q.1 q.2 * corollariesInProof_70 q.1 q.2 =
          ((a * b * (a + b) : ℕ) : ℤ) ∨
          corollariesInProof_55 q.1 q.2 * corollariesInProof_58 q.1 q.2 * corollariesInProof_70 q.1 q.2 =
          -((a * b * (a + b) : ℕ) : ℤ) := by
        unfold corollariesInProof_70
        rcases addIdentity_1250 hA hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [h1, h2] <;> push_cast
        · left; ring
        · right; ring
        · left; ring
      have : p ∣ a * b * (a + b) := by
        rcases hprodImpl with h' | h' <;> rw [h'] at h
        · exact Int.natCast_dvd_natCast.mp h
        · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp h)
      exact this.trans ⟨6, by ring⟩
    have hMulEqBy_123 : ¬ (p : ℤ) ∣ corollariesInProof_55 q'.1 q'.2 * corollariesInProof_58 q'.1 q'.2 * corollariesInProof_70 q'.1 q'.2 := by
      simpa only [corollariesInProof_70, hu, hvImpl] using hAddEqOne
    rw [← natAbsIff_4 hA hB hp h5 hAddEqOne, ← natAbsIff_4 hA' hB' hp h5 hMulEqBy_123, hs, hs']
  calc F.card ≤ (T ×ˢ (Finset.univ ×ˢ P.powerset)).card :=
        Finset.card_le_card_of_injOn key hmaps hinj
    _ ≤ 3 * (2 * 2 ^ P.card) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          Finset.card_powerset]
        exact Nat.mul_le_mul_right _ Finset.card_le_three
    _ = 6 * 2 ^ P.card := by ring

end Corollaries.ConductorCountBounds
