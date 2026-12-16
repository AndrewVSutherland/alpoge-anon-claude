module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MinDiscrCondition
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.LeadingCoeffMulNeZero

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

namespace CastRingHomSeparableCondition_44

theorem primeFactorsLePow_2 (n k : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ k ≤ n ^ k := by
  rw [Finset.prod_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)) k

end CastRingHomSeparableCondition_44

open CastRingHomSeparableCondition_12 CastRingHomSeparableCondition_44 in
theorem leadingCoeffMulNeZero_2 (hM : CoprimeCondition_2) (hB : CastRingHomSeparableCondition_35) (hP : PrimeLeadingCoeffCondition_2)
    (hL : DerivativePrimeCondition) : CastRingHomSeparableCondition_44 := by
  classical
  intro f H k hsep hdegImpl hH hk d hd
  obtain ⟨u, w, D, hD, hDle, hrootsInProof_8⟩ := hB f hsep hdegImpl H hH
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hdegImpl
  set E : ℤ := D * f.leadingCoeff with polynomialAeval_29
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with lmulCharpoly_5
  have hEle : E.natAbs ≤ minDiscr f.natDegree H * H := by
    have h1 : (D.natAbs : ℤ) ≤ minDiscr f.natDegree H := by rwa [Int.natCast_natAbs]
    have h2 : (f.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [Int.natCast_natAbs]
      exact hH _
    rw [polynomialAeval_29, Int.natAbs_mul]
    exact Nat.mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hPle : ∏ p ∈ P, p ^ k ≤ minDiscr_2 f.natDegree H k :=
    (primeFactorsLePow_2 _ k (Int.natAbs_ne_zero.mpr hE)).trans (Nat.pow_le_pow_left hEle k)
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdk : d ^ k = ∏ p ∈ d.primeFactors, p ^ k := by
    rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hd]
  have hloc : ∀ p ∈ d.primeFactors,
      rootCountMod f (p ^ k) ≤ (if p ∈ P then p ^ k else 1) * f.natDegree := by
    intro p hp
    have hpp := hprime p hp
    split_ifs with hFinrankEqBy
    · exact (nBound_27 f _).trans (Nat.le_mul_of_pos_right _ hdegImpl)
    · have hNLtE : ¬ (p : ℤ) ∣ E := by
        intro h
        exact hFinrankEqBy (Nat.mem_primeFactors.mpr ⟨hpp, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hE⟩)
      have hnDImpl : ¬ (p : ℤ) ∣ D := fun h => hNLtE (h.mul_right _)
      have hnl : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => hNLtE (h.mul_left _)
      rw [one_mul]
      exact (hL f u w D hrootsInProof_8 p hpp hnDImpl k hk).trans (hP f p hpp hnl)
  have hsub : (d.primeFactors.filter (· ∈ P)) ⊆ P := fun _ hx => (Finset.mem_filter.mp hx).2
  have hC : ∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k ≤ ∏ p ∈ P, p ^ k := by
    refine Nat.le_of_dvd ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos k
  calc rootCountMod f (d ^ k) = ∏ p ∈ d.primeFactors, rootCountMod f (p ^ k) := by
        rw [hdk, prodIdentity_93 hM f k _ hprime]
    _ ≤ ∏ p ∈ d.primeFactors, (if p ∈ P then p ^ k else 1) * f.natDegree :=
        Finset.prod_le_prod hloc
    _ = (∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k) * f.natDegree ^ d.primeFactors.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_filter]
    _ ≤ minDiscr_2 f.natDegree H k * f.natDegree ^ d.primeFactors.card :=
        Nat.mul_le_mul_right _ (hC.trans hPle)

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
