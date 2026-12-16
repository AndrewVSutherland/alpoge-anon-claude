import P.EffectiveAbelianVarieties.LevelThetaRelations.FactorialIooCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.RootInfinitePlace

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset Matrix ThetaCharacteristics.K

variable {R S : Type} [CommRing R] [CommRing S] {g M : ℕ} (l u : (Fin g → ℤ) × (Fin g → ℤ))

theorem elimIdentity_4 (φ : R →+* S) (ζ : R) (y : toLexInProof (Fin g) M → R) : φ (evalIdentity_2 ζ y l u) = evalIdentity_2 (φ ζ) (φ ∘ y) l u := by
  simp only [evalIdentity_2, map_sum, map_mul, map_pow, Function.comp_apply]

theorem letIInProof_4 (ζ c : R) (y : toLexInProof (Fin g) M → R) : evalIdentity_2 ζ (c • y) l u = c * evalIdentity_2 ζ y l u := by
  simp only [evalIdentity_2, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem evalIdentityEqIntermediateField (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) :
    evalIdentity_2 (ex (1 / M ^ 2)) (intermediateFieldInProof_3 M Ω) l u = algebraicIndependentEqZero 1 (nNeValuation M u) (intermediateFieldInProof Ω) (nNeValuation M l) := by
  have := NeZero.mk hM
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℤ) ≠ 0 := NeZero.ne _
  obtain ⟨r, hr⟩ := SpanBoundArithmeticActionCondition.polynomialIdentity (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show SpanBoundArithmeticActionCondition.up (0 : toLexInProof (Fin g) M) = 0 from rfl, zero_add, zero_add] at hq
  have e : nNeValuation M l + nNeValuation M u = mvPolynomialEqAeval r + weierstrassPIdentity q := by
    rw [nNeValuation, nNeValuation, ← smul_add, ← SpanBoundArithmeticActionCondition.addIdentity_8, hq, SpanBoundArithmeticActionCondition.addIdentity_8, SpanBoundArithmeticActionCondition.symEq, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← SpanBoundArithmeticActionCondition.wittVectorIdentity]
  have one {a b : Fin M} {x : ℤ} (d : (M : ℤ) ∣ (a : ℕ) + M * x - (b : ℕ)) : b = a := by
    have := (Int.modEq_iff_dvd.2 d).trans (Int.modEq_add_fac_self (a := (a : ℕ)) (t := x))
    exact Fin.ext ((Int.natCast_modEq_iff.1 this).eq_of_lt_of_lt b.2 a.2)
  have quotient (a : Fin M) (x : ℤ) : ((a : ℕ) + M * x) / M = x := by
    rw [Int.add_mul_ediv_left _ _ M₂, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 a.2), zero_add]
  have f : (univ.filter fun r' : toLexInProof (Fin g) M => RealZMODCondition M (l + u) (SpanBoundArithmeticActionCondition.up r')) = {r} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, fun r' b => ?_⟩
    · simp [hq]
    · have c := (mem_filter.1 b).2
      rw [hq] at c
      exact Prod.ext (funext fun i => one (c i).1) (funext fun i => one (c i).2)
  have q₁ : (fun i => (l + u).1 i / M) = q.1 := hq ▸ funext fun i => quotient (r.1 i) (q.1 i)
  have q₂ : (fun i => (l + u).2 i / M) = q.2 := hq ▸ funext fun i => quotient (r.2 i) (q.2 i)
  have power (n : ℤ) : ex (1 / M ^ 2) ^ (n % (2 * M ^ 2)).toNat = ex (n * (1 / M ^ 2)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), ← mulEqPow_3, Int.emod_def]
    refine SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (-(n / (2 * M ^ 2))) ?_
    generalize n / (2 * M ^ 2) = k
    push_cast
    field_simp
    ring
  rw [evalIdentity_2, f, sum_singleton]
  simp only [q₁, q₂, power]
  rw [algebraicIndependentEqZero, e, addEqSym_2 h, ← SpanBoundArithmeticActionCondition.mulEqPow, ← SpanBoundArithmeticActionCondition.addEqMul, ← mul_assoc, ← SpanBoundArithmeticActionCondition.addEqMul, intermediateFieldInProof_3]
  congr 2
  rw [SpanBoundArithmeticActionCondition.wittVectorIdentity r, nNeValuation, nNeValuation, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3, SpanBoundArithmeticActionCondition.symIdentity_3, SpanBoundArithmeticActionCondition.symEqSub, SpanBoundArithmeticActionCondition.symEqSub,
    dotProduct_comm q.1 (SpanBoundArithmeticActionCondition.up r).2, dotProduct_comm q.2 (SpanBoundArithmeticActionCondition.up r).1]
  push_cast
  field_simp
  ring

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
