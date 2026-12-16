import P.NumberFieldHouses.IdealNormBounds.BoundedDegree
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding

noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularFormCard
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

section DvdNotUnitWellFoundedDvdNotUnitTheory
variable {F : Type} [Field F] [NumberField F]

theorem normFinrankEqLog (x : 𝓞 F) : normFinrank x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold normFinrank
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem idealIdentity_60 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]

theorem normFinrankIdentity {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    normFinrank (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * normFinrank (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [normFinrankEqLog, idealIdentity_60]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, normFinrankEqLog]

theorem rangeEqAdd_9 (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem sumLePow_8 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := rangeEqAdd_9 (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have h6Impl : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem valueNonpos_20 (hL : MaxDerivationCondition) : varLocalHeight (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [intLogHeight]

theorem powLeMul_21 (hL : MaxDerivationCondition) (x : 𝓞 F) (k : ℕ) : varLocalHeight (x ^ k) ≤ k * varLocalHeight x := by
  induction k with
  | zero => simpa using valueNonpos_20 hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]

theorem prodLeSum_4 (hL : MaxDerivationCondition) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    varLocalHeight (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * varLocalHeight (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valueNonpos_20 hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, powLeMul_21 hL (u a) (k a)]

end DvdNotUnitWellFoundedDvdNotUnitTheory

end Arithmetic.F
