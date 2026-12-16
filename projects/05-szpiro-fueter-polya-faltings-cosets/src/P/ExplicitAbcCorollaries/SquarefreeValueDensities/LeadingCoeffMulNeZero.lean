module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.IccCardCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

namespace CastRingHomSeparableCondition_12

theorem corollariesEqOne (f : ℤ[X]) : rootCountMod f 1 = 1 := by
  simp [rootCountMod]

theorem nBound_27 (f : ℤ[X]) (n : ℕ) : rootCountMod f n ≤ n := by
  unfold rootCountMod
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem prodIdentity_93 (hM : CoprimeCondition_2) (f : ℤ[X]) (k : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    rootCountMod f (∏ p ∈ S, p ^ k) = ∏ p ∈ S, rootCountMod f (p ^ k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [corollariesEqOne]
  | insert a S ha ih =>
    have hpa : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ k) (∏ p ∈ S, p ^ k) := by
      refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow k k ?_
      exact (Nat.coprime_primes hpa (hS' p hp)).mpr fun h => ha (h ▸ hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hM f _ _ hcop, ih hS']

end CastRingHomSeparableCondition_12

open CastRingHomSeparableCondition_12 in
theorem leadingCoeffMulNeZero (hM : CoprimeCondition_2) (hB : CastRingHomSeparableCondition_34) (hP : PrimeLeadingCoeffCondition_2)
    (hL : DerivativePrimeCondition) : CastRingHomSeparableCondition_12 := by
  classical
  intro f k hsep hdegImpl hk
  obtain ⟨u, w, D, hD, hrootsInProof_8⟩ := hB f hsep
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hdegImpl
  set E : ℤ := D * f.leadingCoeff with polynomialAeval_29
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with lmulCharpoly_5
  refine ⟨∏ p ∈ P, p ^ k, fun d hd => ?_⟩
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
    _ ≤ (∏ p ∈ P, p ^ k) * f.natDegree ^ d.primeFactors.card := Nat.mul_le_mul_right _ hC

end Arithmetic.PolynomialAbcCorollaries
