import P.PureShimuraBounds.ZariskiClosureBounds.Lift
import P.PureShimuraBounds.ZariskiClosureBounds.IntermediateFieldValuationSubring
set_option autoImplicit false
noncomputable section

namespace BoundedComplexity.K.IntermediateFieldUncountable
open PureShimuraBounds PureShimuraBounds.primePadicAlgCl_2 PureShimuraBounds.AckLeAckLtAckRightTheory Set
attribute [local irreducible] finrankEqSubmodule
variable {k K σ : Type} [Field k] [Field K] {g : ℕ}
theorem oneEqY_2 [CharZero K] [Uncountable K] : One fun x y : K => x = y := ⟨fun _ _ => sub_eq_zero.symm, fun 𝓓 h c n => by
  have f := (ncardBound_5 h).1
  have t : ∀ c ∉ cardEqNatDegree 𝓓, ∀ f ∈ 𝓓, f.eval c = 0 ↔ f = 0 := fun c n f m => ⟨fun e => by_contra fun o => n ⟨f, m, o, e⟩, fun e => by simp [e]⟩
  refine ⟨(cardEqNatDegree 𝓓)ᶜ, fun c' n' f m => (t c n f m).trans (t c' n' f m).symm, fun a => not_countable_univ
    (union_compl_self (cardEqNatDegree 𝓓) ▸ f.countable.union a), ?_⟩
  obtain ⟨_, ⟨m, a, rfl⟩, b⟩ := exists_mem_notMem_of_ncard_lt_ncard (t := Nat.cast '' (Finset.range ((cardEqNatDegree 𝓓).ncard + 1) : Set ℕ)) (by
    rw [ncard_image_of_injective _ Nat.cast_injective, ncard_coe_finset]; simp) f
  exact ⟨m, b, .inl ⟨m, by simpa [Nat.lt_succ_iff] using a, rfl⟩⟩⟩
theorem ackInProof_11 {x y : K} (h : IsAlgebraicSubringCondition g x) (h' : IsAlgebraicSubringCondition g y) : IsAlgebraicSubringCondition (ack 4 (g + 18)) (x - y) := by
  have l := xLePow_2 4 (g + 2)
  have := subringCard_3 (subringMono h (by omega)) (subringCard_2 (subringInProof_14 (c := -1) (R := g + 2) (by simp; omega) (by omega)) (subringMono h' (by omega)) (by omega)) (by omega)
  rw [← Function.iterate_add_apply, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact subringMono this (powLeAck_4 _ _)
open MvPolynomial
theorem matrixAck {P Q : MvPolynomial σ K} (h : matrixInProof_9 g P) (h' : matrixInProof_9 g Q) : matrixInProof_9 (ack 4 (g + 18)) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le h.1 h'.1).trans (by have := lt_ack_right 4 (g + 18); omega)), fun m => by
    rw [coeff_sub]; exact ackInProof_11 (h.2 m) (h'.2 m)⟩
variable [Algebra k K]
theorem algebraMapIff_2 {c : k} : IsAlgebraicSubringCondition g (algebraMap k K c) ↔ IsAlgebraicSubringCondition g c := by
  simp only [IsAlgebraicSubringCondition, Polynomial.aeval_algebraMap_apply, map_eq_zero]
theorem matrixIff_4 {P : MvPolynomial σ k} : matrixInProof_9 g (map (algebraMap k K) P) ↔ matrixInProof_9 g P := by
  simp only [matrixInProof_9, coeff_map, algebraMapIff_2, totalDegree, support_map_of_injective _ (algebraMap k K).injective]
def co (K σ : Type) [Fintype σ] : LstSubgroupCondition.ι K (σ → K) ≃ σ := Equiv.prodPUnit σ
theorem aevalIdentity_11 [Fintype σ] (z : σ → K) (P : MvPolynomial (LstSubgroupCondition.ι K (σ → K)) k) : PureShimuraBounds.ev z (map (algebraMap k K) P) = aeval z (rename (co K σ) P) := by
  rw [PureShimuraBounds.ev, eval_map, aeval_rename]
  rfl
variable [IsAlgClosed k] [CharZero k]
theorem pNeNatDegree {c : K} (h : IsAlgebraicSubringCondition g c) : c ∈ range (algebraMap k K) := by
  obtain ⟨p, o, -, -, e⟩ := h
  exact (IsAlgClosed.splits (p.map (algebraMap ℤ k))).mem_range_of_isRoot ((Polynomial.map_ne_zero_iff (algebraMap ℤ k).injective_int).2 o)
    (by rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_map_algebraMap, e])
theorem algebraMapIdentity_4 {P : MvPolynomial σ K} (h : matrixInProof_9 g P) : P ∈ range (map (algebraMap k K)) :=
  mem_range_map_iff_coeffs_subset.2 fun _ m => let ⟨n, _, e⟩ := mem_coeffs_iff.1 m; e ▸ pNeNatDegree (h.2 n)
end BoundedComplexity.K.IntermediateFieldUncountable
