module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ValuationSubring
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_21
open NumberField MvPolynomial Arithmetic.V

section Point
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

theorem pointEq {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  simp [PointImpl.val, ha]

theorem addNePadicValRat {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [pointEq z (z.A.add_mem ha hb), pointEq z ha, pointEq z hb, ← map_add]
  rfl

theorem algebraMapInProof_2 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [pointEq z (z.A.mul_mem ha hb), pointEq z ha, pointEq z hb, ← map_mul]
  rfl

theorem valuationBound_11 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [pointEq z (z.A.sub_mem ha hb), pointEq z ha, pointEq z hb, ← map_sub]
  rfl

theorem valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem, ← map_one z.φ]
  rfl

theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem, ← map_zero z.φ]
  rfl

variable {k : Type} [Field k] [Algebra k K] {r : ℕ}

def integerInProof_4 (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

variable {z} (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A)
include hk hy

theorem aevalMemAdjoin (p : MvPolynomial (Fin (r + 1)) k) : aeval y p ∈ z.A := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact z.A.add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact z.A.mul_mem hp (hy l)

theorem mvPolynomialIdentity_3 (p : MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y p) = eval₂ (integerInProof_4 z hk) (fun l => z.val (y l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eval₂_C, pointEq z (hk a)]
    rfl
  | add p q hp hq =>
    rw [map_add, addNePadicValRat z (aevalMemAdjoin hk hy p) (aevalMemAdjoin hk hy q), hp, hq, eval₂_add]
  | mul_X p l hp =>
    rw [map_mul, aeval_X, algebraMapInProof_2 z (aevalMemAdjoin hk hy p) (hy l), hp, eval₂_mul, eval₂_X]

theorem aevalLeOne_5 [NumberField F] (w : FinitePlace F) (R : ℕ) (p : MvPolynomial (Fin (r + 1)) k)
    (hp : ∀ m, w ((R : F) * integerInProof_4 z hk (p.coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (z.val (aeval y p)) ≤ 1 := by
  letI : Algebra k F := (integerInProof_4 z hk).toAlgebra
  have h := CorollariesLogCotangentCondition.aevalLeOne_3 w (R : F) p (fun l => z.val (y l)) hp hw
  rw [mvPolynomialIdentity_3 hk hy, ← map_mul]
  exact h

theorem aevalIdentity_283 {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y (∑ i, a i * τ i)) = ∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i)) := by
  rw [mvPolynomialIdentity_3 hk hy, eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, mvPolynomialIdentity_3 hk hy, mvPolynomialIdentity_3 hk hy]

end Point

theorem mvPolynomialEqAeval_19 {k K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ} {y : Fin (r + 1) → K}
    {ι' : Type} [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {p : MvPolynomial (Fin (r + 1)) k}
    (hp : p ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval y : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) :
    ∃ a : ι' → MvPolynomial (Fin (r + 1)) k, aeval y p = aeval y (∑ i, a i * τ i) := by
  obtain ⟨q, hq, κ, hκ, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hq
  exact ⟨a, by rw [map_add, RingHom.mem_ker.1 hκ, add_zero]⟩


end Corollaries.LogCotangent.CorollariesLogCotangentCondition_21
