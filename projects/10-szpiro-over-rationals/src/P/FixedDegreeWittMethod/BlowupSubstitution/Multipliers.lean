module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution

def primesInProof_20 {n : ℕ} (p : n.primeFactors) : Nat.Primes :=
  ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩

def primesInProof_19 (v : ℤ) : Finset Nat.Primes :=
  v.natAbs.primeFactors.attach.map
    ⟨primesInProof_20, fun _ _ h => Subtype.ext (congrArg Subtype.val h :)⟩

theorem primesIff_3 {v : ℤ} (hvImpl : v ≠ 0) (q : Nat.Primes) :
    q ∈ primesInProof_19 v ↔ ((q : ℕ) : ℤ) ∣ v := by
  rw [primesInProof_19, Finset.mem_map, Int.natCast_dvd]
  constructor
  · rintro ⟨p, -, rfl⟩
    exact Nat.dvd_of_mem_primeFactors p.2
  · intro h
    exact ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, h, Int.natAbs_ne_zero.2 hvImpl⟩⟩,
      Finset.mem_attach _ _, rfl⟩

theorem primesEqNatAbs (v : ℤ) (g : ℕ → ℝ) :
    ∑ q ∈ primesInProof_19 v, g q = ∑ n ∈ v.natAbs.primeFactors, g n := by
  rw [primesInProof_19, Finset.sum_map]
  exact Finset.sum_attach _ _

theorem primesIdentity_6 {v : ℤ} (hvImpl : v ≠ 0) :
    ∑ q ∈ primesInProof_19 v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = intLogHeight v := by
  have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs hvImpl
  have h2 : ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h3 : intLogHeight v = ∑ n ∈ v.natAbs.primeFactors, (v.natAbs.factorization n : ℝ) * Real.log n := by
    rw [intLogHeight, max_eq_right h1, ← h2, Real.log_nat_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
  rw [h3, primesEqNatAbs v fun n => (padicValInt n v : ℝ) * Real.log n]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hn), padicValInt]

def filterCls {φ : Type} [DecidableEq φ] (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (matrixInProof_58 : Nat.Primes → ℕ) (f : φ) : ℕ :=
  ∏ q ∈ Ps.filter (fun q => cls q = f), (q : ℕ) ^ matrixInProof_58 q

variable {φ : Type} [DecidableEq φ]

theorem filterClsPos (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (matrixInProof_58 : Nat.Primes → ℕ)
    (f : φ) : 0 < filterCls Ps cls matrixInProof_58 f :=
  Finset.prod_pos fun q _ => pow_pos q.2.pos _

theorem logEqFilter_3 (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (matrixInProof_58 : Nat.Primes → ℕ)
    (f : φ) : Real.log (filterCls Ps cls matrixInProof_58 f) =
      ∑ q ∈ Ps.filter (fun q => cls q = f), (matrixInProof_58 q : ℝ) * Real.log (q : ℕ) := by
  rw [filterCls, Nat.cast_prod,
    Real.log_prod fun q _ => by exact_mod_cast (pow_pos q.2.pos (matrixInProof_58 q)).ne']
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

theorem logLeMul_28 {v : ℤ} (hvImpl : v ≠ 0) (cls : Nat.Primes → φ) {matrixInProof_58 : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → matrixInProof_58 q ≤ 2 * padicValInt q v) (f : φ) :
    Real.log (filterCls (primesInProof_19 v) cls matrixInProof_58 f) ≤ 2 * intLogHeight v := by
  have differentiableOnEqExp : ∀ q : Nat.Primes, 0 ≤ Real.log (q : ℕ) := fun q =>
    Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  rw [logEqFilter_3, ← primesIdentity_6 hvImpl, Finset.mul_sum]
  calc ∑ q ∈ (primesInProof_19 v).filter (fun q => cls q = f), (matrixInProof_58 q : ℝ) * Real.log (q : ℕ)
      ≤ ∑ q ∈ (primesInProof_19 v).filter (fun q => cls q = f),
          2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h := hk q ((primesIff_3 hvImpl q).1 (Finset.mem_filter.1 hq).1)
        have h' : (matrixInProof_58 q : ℝ) ≤ 2 * padicValInt q v := by exact_mod_cast h
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h' (differentiableOnEqExp q)
    _ ≤ ∑ q ∈ primesInProof_19 v, 2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (differentiableOnEqExp q))

theorem padicValNatEqMatrix (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (matrixInProof_58 : Nat.Primes → ℕ) {q : Nat.Primes} (hq : q ∈ Ps) :
    padicValNat q (filterCls Ps cls matrixInProof_58 (cls q)) = matrixInProof_58 q := by
  rw [← Nat.factorization_def _ q.2, filterCls,
    Nat.factorization_prod fun q' _ => (pow_pos q'.2.pos (matrixInProof_58 q')).ne', Finsupp.finsetSum_apply,
    Finset.sum_eq_single q]
  · simp [Nat.factorization_pow, q.2.factorization]
  · intro q' _ hNeInProof
    have h : (q' : ℕ) ≠ q := fun h => hNeInProof (Subtype.ext h)
    simp [Nat.factorization_pow, q'.2.factorization, h]
  · exact fun h => (h (Finset.mem_filter.2 ⟨hq, rfl⟩)).elim

theorem primesEqFilterCls {v : ℤ} (hvImpl : v ≠ 0) (cls : Nat.Primes → φ) {matrixInProof_58 : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → matrixInProof_58 q ≤ 2 * padicValInt q v) :
    (∀ q, q ∈ primesInProof_19 v ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ primesInProof_19 v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = intLogHeight v ∧
    (∀ f, 0 < filterCls (primesInProof_19 v) cls matrixInProof_58 f ∧
      Real.log (filterCls (primesInProof_19 v) cls matrixInProof_58 f) ≤ 2 * intLogHeight v) ∧
    ∀ q ∈ primesInProof_19 v,
      padicValNat q (filterCls (primesInProof_19 v) cls matrixInProof_58 (cls q)) = matrixInProof_58 q :=
  ⟨primesIff_3 hvImpl, primesIdentity_6 hvImpl,
    fun f => ⟨filterClsPos _ cls matrixInProof_58 f, logLeMul_28 hvImpl cls hk f⟩,
    fun _ hq => padicValNatEqMatrix _ cls matrixInProof_58 hq⟩

theorem multipliersInProof : ClsPrimesCondition_2 := fun _ _ _ cls _ hvImpl hk =>
  ⟨_, _, primesEqFilterCls hvImpl cls hk⟩

end Arithmetic.WittVectorMethod.BlowupSubstitution
