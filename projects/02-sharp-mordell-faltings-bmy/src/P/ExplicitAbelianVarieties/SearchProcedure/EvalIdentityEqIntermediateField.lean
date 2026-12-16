import P.ExplicitAbelianVarieties.SearchProcedure.Below
import P.ExplicitAbelianVarieties.ThetaConstants.RootInfinitePlace

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset Matrix

variable {R S : Type} [CommRing R] [CommRing S] {g M : ℕ} (l u : (Fin g → ℤ) × (Fin g → ℤ))

theorem elimIdentity_4 (φ : R →+* S) (ζ : R) (y : FactorialCarrier (Fin g) M → R) :
    φ (evalIdentity_2 ζ y l u) = evalIdentity_2 (φ ζ) (φ ∘ y) l u := by
  simp only [evalIdentity_2, map_sum, map_mul, map_pow, Function.comp_apply]

theorem letIInProof_4 (ζ c : R) (y : FactorialCarrier (Fin g) M → R) :
    evalIdentity_2 ζ (c • y) l u = c * evalIdentity_2 ζ y l u := by
  simp only [evalIdentity_2, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem evalIdentityEqIntermediateField (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsSymmPosDefCondition Ω) :
    evalIdentity_2 (expInProof_3 (1 / M ^ 2)) (intermediateFieldInProof_3 M Ω) l u = expDifferentiable 1 (nNeValuation M u) (expInProof_6 Ω)
      (nNeValuation M l) := by
  have := NeZero.mk hM
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℤ) ≠ 0 := NeZero.ne _
  obtain ⟨r, hr⟩ := valuationIntegerIdentity_2 (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show valuationInteger (0 : FactorialCarrier (Fin g) M) = 0 from rfl, zero_add, zero_add] at hq
  have e : nNeValuation M l + nNeValuation M u = explicitBounds_4 r + explicitBounds_2 q := by
    rw [nNeValuation, nNeValuation, ← smul_add, ← addIdentity_14, hq, addIdentity_14,
      explicitBoundsEq, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← valuationIntegerIdentity]
  have one {a b : Fin M} {x : ℤ} (d : (M : ℤ) ∣ (a : ℕ) + M * x - (b : ℕ)) : b = a := by
    have := (Int.modEq_iff_dvd.2 d).trans (Int.modEq_add_fac_self (a := (a : ℕ)) (t := x))
    exact Fin.ext ((Int.natCast_modEq_iff.1 this).eq_of_lt_of_lt b.2 a.2)
  have quotient (a : Fin M) (x : ℤ) : ((a : ℕ) + M * x) / M = x := by
    rw [Int.add_mul_ediv_left _ _ M₂, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.2 a.2), zero_add]
  have f : (univ.filter fun r' : FactorialCarrier (Fin g) M => RealZMODCondition M (l + u) (valuationInteger r')) =
    {r} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, fun r' b => ?_⟩
    · simp [hq]
    · have c := (mem_filter.1 b).2
      rw [hq] at c
      exact Prod.ext (funext fun i => one (c i).1) (funext fun i => one (c i).2)
  have q₁ : (fun i => (l + u).1 i / M) = q.1 := hq ▸ funext fun i => quotient (r.1 i) (q.1 i)
  have q₂ : (fun i => (l + u).2 i / M) = q.2 := hq ▸ funext fun i => quotient (r.2 i) (q.2 i)
  have power (n : ℤ) : expInProof_3 (1 / M ^ 2) ^ (n % (2 * M ^ 2)).toNat = expInProof_3 (n * (1 / M ^ 2)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), ← expIdentity_17,
      Int.emod_def]
    refine expIdentity_9 (-(n / (2 * M ^ 2))) ?_
    generalize n / (2 * M ^ 2) = k
    push_cast
    field_simp
    ring
  rw [evalIdentity_2, f, sum_singleton]
  simp only [q₁, q₂, power]
  rw [expDifferentiable, e, addEqPow_2 h, ← expEqPow, ← expIdentity_4,
    ← mul_assoc, ← expIdentity_4, intermediateFieldInProof_3]
  congr 2
  rw [valuationIntegerIdentity r, nNeValuation, nNeValuation, explicitBoundsIdentity,
    explicitBoundsIdentity_2, explicitBoundsIdentity_2, subIdentity_5,
    subIdentity_5,
    dotProduct_comm q.1 (valuationInteger r).2, dotProduct_comm q.2 (valuationInteger r).1]
  push_cast
  field_simp
  ring

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
