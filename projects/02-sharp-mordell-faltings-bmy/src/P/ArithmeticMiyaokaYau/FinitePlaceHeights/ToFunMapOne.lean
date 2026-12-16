import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting
open scoped Classical

def arithmeticInProof_276 {F E : Type} [Field F] [Field E] [Algebra F AlgebraicClosureCarrier] [Algebra E AlgebraicClosureCarrier]
    (h : subalgebraInProof F ≤ subalgebraInProof E) (a : F) : E :=
  Classical.choose (h (up a) ⟨a, rfl⟩)

theorem algebraMapIdentity_517 {F E : Type} [Field F] [Field E] [Algebra F AlgebraicClosureCarrier] [Algebra E AlgebraicClosureCarrier]
    (h : subalgebraInProof F ≤ subalgebraInProof E) (a : F) : algebraMap E AlgebraicClosureCarrier (arithmeticInProof_276 h a) = algebraMap F AlgebraicClosureCarrier a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def toFunMapOne_21 {F E : Type} [Field F] [Field E] [Algebra F AlgebraicClosureCarrier] [Algebra E AlgebraicClosureCarrier]
    (h : subalgebraInProof F ≤ subalgebraInProof E) : F →+* E where
  toFun := arithmeticInProof_276 h
  map_one' := (algebraMap E AlgebraicClosureCarrier).injective (by rw [algebraMapIdentity_517, map_one, map_one])
  map_mul' a b := (algebraMap E AlgebraicClosureCarrier).injective (by
    rw [algebraMapIdentity_517, map_mul, map_mul, algebraMapIdentity_517, algebraMapIdentity_517])
  map_zero' := (algebraMap E AlgebraicClosureCarrier).injective (by rw [algebraMapIdentity_517, map_zero, map_zero])
  map_add' a b := (algebraMap E AlgebraicClosureCarrier).injective (by
    rw [algebraMapIdentity_517, map_add, map_add, algebraMapIdentity_517, algebraMapIdentity_517])

theorem toAlgebraOfAlgebraMapEq_4 : ArithmeticCondition_309 := by
  intro haveILimUnder onePointData F _ _ _ E _ _ _ T h
  let : Algebra F E := (toFunMapOne_21 h).toAlgebra
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have hupImpl : ∀ a : F, algebraMap E AlgebraicClosureCarrier (algebraMap F E a) = algebraMap F AlgebraicClosureCarrier a :=
    algebraMapIdentity_517 h
  have hrank : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  obtain ⟨f, t, ht, hft, hS⟩ := onePointData F E
  choose S hS hLogIdentity_10 using hS
  refine ⟨fun v => v.comap (algebraMap F E), f, fun v => (t v : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact_mod_cast ht v
  · intro v a
    show T.inf v (algebraMap F AlgebraicClosureCarrier a) = _
    rw [← hupImpl, T.inf_eq]
    rfl
  · intro v a
    show T.fin v (algebraMap F AlgebraicClosureCarrier a) = _
    rw [← hupImpl, T.evalEqZero_10, hft, Real.rpow_natCast]
  · intro l
    exact (S l).finite_toSet.subset (fun v hvImpl => (hS l v).2 hvImpl)
  · intro φ
    rw [haveILimUnder F E φ, hrank]
    ring
  · intro φ hφ
    have hsupp :
        Function.support (fun v => (t v : ℝ) * φ (f v)) ⊆ ↑(hφ.toFinset.biUnion S) := by
      intro v hvImpl
      have hNeInProof : φ (f v) ≠ 0 := right_ne_zero_of_mul hvImpl
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
        Function.mem_support]
      exact ⟨f v, hNeInProof, (hS _ v).2 rfl⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp,
      finsum_eq_sum_of_support_subset φ (hφ.coe_toFinset.symm.subset), Finset.sum_biUnion]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl : ∀ v ∈ S l, (t v : ℝ) * φ (f v) = t v * φ l := fun v hvImpl => by
        rw [(hS l v).1 hvImpl]
      rw [Finset.sum_congr rfl hl, ← Finset.sum_mul, ← Nat.cast_sum, hLogIdentity_10 l, hrank]
      ring
    · intro l _ l' _ hNeInProof
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      exact hNeInProof (((hS l v).1 h1).symm.trans ((hS l' v).1 h2))

end Arithmetic.Parshin.PluricanonicalDegree
