module
public import P.DiophantineApplications.CurveFunctionFields.CorollariesCurvesCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial IntermediateField Module

namespace CharZeroTranscendentalCondition_9

def singletonUnion {A : Type*} [CommRing A] {g : ℕ} (c : Fin g → A) : A[X] :=
  ∑ a : Fin g, C (c a) * X ^ (a : ℕ)

theorem evalEqSum_13 {A : Type*} [CommRing A] {g : ℕ} (c : Fin g → A) (x : A) :
    (singletonUnion c).eval x = ∑ a : Fin g, c a * x ^ (a : ℕ) := by
  simp [singletonUnion, eval_finsetSum]

theorem coeffIdentity_239 {A : Type*} [CommRing A] {g : ℕ} (c : Fin g → A) (a : Fin g) :
    (singletonUnion c).coeff a = c a := by
  simp only [singletonUnion, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Fin.val_inj, Ne.symm hb]
  · simp

theorem rootsLeG {A : Type*} [CommRing A] [IsDomain A] [DecidableEq A] {g : ℕ} (c : Fin g → A) :
    (singletonUnion c).roots.toFinset.card ≤ g :=
  (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans <|
    natDegree_le_of_degree_le (degree_sum_fin_lt c).le

theorem intermediateFieldEqTop_6 {k K : Type*} [Field k] [Field K] [Algebra k K] {t : K} {g : ℕ} {σ : Fin g → K}
    (h : adjoin k (insert t (Set.range σ)) = ⊤) : adjoin k⟮t⟯ (Set.range σ) = ⊤ := by
  apply restrictScalars_injective k
  rw [adjoin_adjoin_left, restrictScalars_top, Set.singleton_union, h]

end CharZeroTranscendentalCondition_9

open CharZeroTranscendentalCondition_9 in
theorem charZeroCharZeroOfInjectiveAlgebra_9 : CharZeroTranscendentalCondition_9 := by
  intro k K _ _ _ _ t g σ _ _ hgen
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let A := AlgebraicClosure K
  have hσ := intermediateFieldEqTop_6 hgen
  let Q : (K →ₐ[k⟮t⟯] A) × (K →ₐ[k⟮t⟯] A) → A[X] := fun p => singletonUnion fun a => p.1 (σ a) - p.2 (σ a)
  let B : Finset A := Finset.univ.biUnion fun p => (Q p).roots.toFinset
  have hB : B.card ≤ finrank k⟮t⟯ K ^ 2 * g := by
    calc B.card ≤ ∑ p, (Q p).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _p : (K →ₐ[k⟮t⟯] A) × (K →ₐ[k⟮t⟯] A), g := Finset.sum_le_sum fun p _ => rootsLeG _
      _ = finrank k⟮t⟯ K ^ 2 * g := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, AlgHom.card, smul_eq_mul, sq]
  obtain ⟨e, he, heB⟩ : ∃ e ∈ Finset.range (g * finrank k⟮t⟯ K ^ 2 + 1), (e : A) ∉ B := by
    by_contra! h
    have := Finset.card_le_card_of_injOn (fun e : ℕ => (e : A)) (fun e he => h e he)
      (Nat.cast_injective.injOn)
    rw [Finset.card_range] at this
    nlinarith [hB]
  refine ⟨e, Nat.lt_succ_iff.mp (Finset.mem_range.mp he), ?_⟩
  have hprim : k⟮t⟯⟮∑ a : Fin g, σ a * (e : K) ^ a.val⟯ = ⊤ := by
    rw [Field.primitive_element_iff_algHom_eq_of_eval' k⟮t⟯ A (fun _ => IsAlgClosed.splits _)]
    intro φ ψ hφψ
    by_contra hNeInProof
    have hQ : Q (φ, ψ) ≠ 0 := by
      intro h0
      apply hNeInProof
      have hgen' := (adjoin_eq_top_iff (F := k⟮t⟯)).mp hσ
      refine AlgHom.ext_of_adjoin_eq_top hgen' ?_
      rintro _ ⟨a, rfl⟩
      have := congrArg (fun q => q.coeff a) h0
      simpa [Q, coeffIdentity_239, sub_eq_zero] using this
    apply heB
    refine Finset.mem_biUnion.mpr ⟨(φ, ψ), Finset.mem_univ _, ?_⟩
    rw [Multiset.mem_toFinset, mem_roots hQ, IsRoot, evalEqSum_13]
    simp only [map_sum, map_mul, map_pow, map_natCast] at hφψ
    simp only [sub_mul, Finset.sum_sub_distrib, hφψ, sub_self]
  have := congrArg (restrictScalars k) hprim
  rwa [adjoin_adjoin_left, restrictScalars_top, Set.singleton_union] at this

end Arithmetic.CurveFunctionFields
