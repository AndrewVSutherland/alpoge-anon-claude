module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition2

@[expose] public section

namespace Corollaries.ConductorCount

open Real

private theorem disjointFactorization {m n : ℕ} (h : m.Coprime n) :
    Disjoint m.factorization.support n.factorization.support := by
  simpa [Nat.support_factorization] using h.disjoint_primeFactors

private theorem mulIdentity_1536 {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    factorizationProd (m * n) A B = factorizationProd m A B * factorizationProd n A B := by
  rw [factorizationProd, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (disjointFactorization h)]
  rfl

private theorem mulIdentity_1349 (f : ℕ → ℤ → ℤ → ℕ) {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    factorizationProd_2 f (m * n) A B = factorizationProd_2 f m A B * factorizationProd_2 f n A B := by
  rw [factorizationProd_2, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (disjointFactorization h)]
  rfl

private theorem powGt_102 (hper : ZMODCondition_3) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : ZMODCondition_2 f) (n : ℕ) :
    ZMODCondition_4 (n ^ 6) fun A B =>
      (factorizationProd n A B : ℝ) * factorizationProd_2 f n A B ^ ((5 : ℝ) / 6) := by
  intro A B A' B' hA hB
  dsimp only
  push_cast at hA hB
  obtain ⟨hs, hscImpl⟩ := hper f hf n A B A' B' hA hB
  by_cases h0 : factorizationProd n A B = 0
  · simp [h0, ← hs]
  · rw [hs, hscImpl h0]

theorem eqZeroOrPosCoprimeZeroLeft : CoprimeConditionZMODCondition := by
  intro realInProof_78 hper hbdImpl f hf
  refine ⟨by simp [rangeFactorizationProd, rangeInProof_10], by simp [rangeFactorizationProd, rangeInProof_10, factorizationProd,
    factorizationProd_2], fun m n hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [(Nat.coprime_zero_left _).mp hmn, rangeFactorizationProd, rangeInProof_10]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(Nat.coprime_zero_right _).mp hmn, rangeFactorizationProd, rangeInProof_10]
  calc rangeFactorizationProd f (m * n)
      = rangeInProof_10 (m ^ 6 * n ^ 6) fun A B =>
          ((factorizationProd m A B : ℝ) * factorizationProd_2 f m A B ^ ((5 : ℝ) / 6)) *
            ((factorizationProd n A B : ℝ) * factorizationProd_2 f n A B ^ ((5 : ℝ) / 6)) := by
        rw [rangeFactorizationProd, mul_pow]
        congr 1
        funext A B
        rw [mulIdentity_1536 hmn, mulIdentity_1349 f hmn, Int.cast_mul,
          mul_rpow ((hbdImpl f m A B).2 hm).1.le ((hbdImpl f n A B).2 hn).1.le]
        ring
    _ = rangeFactorizationProd f m * rangeFactorizationProd f n :=
        realInProof_78 _ _ _ _ (pow_pos hm 6) (pow_pos hn 6) (hmn.pow 6 6)
          (powGt_102 hper hf m) (powGt_102 hper hf n)

end Corollaries.ConductorCount
