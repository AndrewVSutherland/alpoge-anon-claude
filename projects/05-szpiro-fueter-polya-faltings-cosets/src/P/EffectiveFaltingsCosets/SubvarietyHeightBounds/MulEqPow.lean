module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.EqnsIsHomogeneousX

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem dimEqEmptyIffForallNotMem {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {j : Fin (dim S r + 1)}
    (h : dimInProof_10 (S := S) Λ j = ∅) : ((oneLeValuation S r).symm j).2 = none ∧ Λ ((oneLeValuation S r).symm j).1 = ∅ := by
  constructor
  · by_contra hNeInProof
    have : j ∈ dimInProof_10 (S := S) Λ j := by simp [dimInProof_10, hNeInProof]
    simp [h] at this
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl
    have : oneLeValuation S r (l, ((oneLeValuation S r).symm j).2) ∈ dimInProof_10 (S := S) Λ j := by simp [dimInProof_10, hl]
    simp [h] at this

variable {L : Type} [Field L] [Algebra k L]

theorem valueIdentity_14 (ω : LogForms ρ) (a : Fin ω.g) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (oneLeValuation S r (o, none)) = 1) (D : L → L) :
    (eqnsInProof S ω).value (cardInProof_48 S ω.g (.inl a)) (oneLeValuation S r (o, none)) x D =
      ω.value a o (fun l => x (oneLeValuation S r (l, none))) D := by
  simp only [LogForms.value, eqnsInProof, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (oneLeValuation S r)]
  simp only [Equiv.symm_apply_apply, mvPolynomialDim_3, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single none]
  · simp [Y, hx, aeval_rename, Function.comp_def]
  · intro κ _ hκ
    simp [hκ]
  · simp

theorem valueEqDen (ω : LogForms ρ) (s : S) (j : Fin 2) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (oneLeValuation S r (o, none)) = 1) (D : Derivation k L L) :
    (eqnsInProof S ω).value (cardInProof_48 S ω.g (.inr (s, j))) (oneLeValuation S r (o, none)) x D =
      x (oneLeValuation S r (o, den s j)) * D (x (oneLeValuation S r (o, ackBound s j))) := by
  simp only [LogForms.value, eqnsInProof, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (oneLeValuation S r)]
  simp only [Equiv.symm_apply_apply]
  have hNeInProof : ((o, none) : Fin (r + 1) × CorollariesLogCotangentCarrier S) ≠ (o, ackBound s j) := by simp [ackBound]
  rw [Fintype.sum_eq_add (o, none) (o, ackBound s j) hNeInProof]
  · have h1 : (ackBound s j : CorollariesLogCotangentCarrier S) ≠ none := by simp [ackBound]
    simp [mvPolynomialDim_2, Y, hx, h1]
  · rintro p ⟨h1, h2⟩
    simp [mvPolynomialDim_2, h1, h2]

variable {x : Fin (dim S r + 1) → L} (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

theorem mulIdentity_387 {o : Fin (r + 1)} (ho : x (oneLeValuation S r (o, none)) = 1) (l : Fin (r + 1)) (κ : CorollariesLogCotangentCarrier S) :
    x (oneLeValuation S r (l, κ)) = x (oneLeValuation S r (l, none)) * x (oneLeValuation S r (o, κ)) := by
  have h := hx (.inl ((l, κ), (o, none)))
  simp only [eqns, Y, map_sub, map_mul, aeval_X, ho] at h
  linear_combination h

theorem mulEqPow_16 (l : Fin (r + 1)) (s : S) :
    x (oneLeValuation S r (l, some (s, 0))) * x (oneLeValuation S r (l, some (s, 1))) = x (oneLeValuation S r (l, none)) ^ 2 ∧
    x (oneLeValuation S r (l, some (s, 2))) + x (oneLeValuation S r (l, some (s, 0))) = x (oneLeValuation S r (l, none)) ∧
    x (oneLeValuation S r (l, some (s, 2))) * x (oneLeValuation S r (l, some (s, 3))) = x (oneLeValuation S r (l, none)) ^ 2 := by
  have h0 := hx (.inr (.inr (l, s, 0)))
  have h1 := hx (.inr (.inr (l, s, 1)))
  have h2 := hx (.inr (.inr (l, s, 2)))
  simp [eqns, hNeBoundedDegree, Y] at h0 h1 h2
  exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
